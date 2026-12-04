module

public import PaperLib.Topology.LocallyCompactGroupLie.Plancherel.FiberScale

/-!
# Plancherel Measure, Hilbert–Schmidt Identity, and Dixmier–Segal Proof

This module defines the $\sigma$-finite Plancherel measure `plancherelMeasure μ D P` on
`PlancherelSpec μ D P` weighted by `‖scaleCoef d ω‖ ^ 2`, proves the Hilbert–Schmidt Plancherel
identity on all compactly supported continuous functions `f : C_c(G, ℂ)` by `L¹ ∩ L²` density and
dominated convergence, and assembles the pure-proof under standard Lean axioms of the
Dixmier–Segal Type I abstract
Plancherel theorem (`dixmier_segal_exists_isPlancherelDual_proof`).
-/

@[expose] public section

open MeasureTheory Filter Topology ComplexConjugate
open scoped ENNReal NNReal InnerProductSpace CompactlySupported

namespace TopologicalGroup

namespace Plancherel

universe u v

/-! ### Part 4: Plancherel measure, $\sigma$-finiteness, and HS identity on $C_c(G, \mathbb{C})$ -/

section PlancherelMeasureAndIdentity

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] [μ.IsInvInvariant]
  (D : TypeIDecomp (leftRegularVNA μ)) (P : PlancherelFrame μ D)

omit [μ.IsMulRightInvariant] in
private lemma measurable_sigmaMk_total (d : Option ℕ) :
    Measurable (Sigma.mk d : CenterSpec μ D P d → TotalSpec μ D P) :=
  fun _ hU ↦ (MeasurableSpace.measurableSet_iInf.mp hU) d

/-- Weighted spectral measure on the `d`-th Type `I_d` summand `CenterSpec μ D P d`. -/
noncomputable def plancherelFiberMeasure (d : Option ℕ) : Measure (CenterSpec μ D P d) :=
  (specMeasure μ D P d).withDensity (fun ω ↦ ENNReal.ofReal (‖scaleCoef μ D P d ω‖ ^ 2))

/-- Total Plancherel measure on `TotalSpec μ D P` obtained by summing the weighted fiber measures
across all `d : Option ℕ`. -/
noncomputable def plancherelTotalMeasure : Measure (TotalSpec μ D P) :=
  Measure.sum fun d : Option ℕ ↦ Measure.map (Sigma.mk d) (plancherelFiberMeasure μ D P d)

/-- The canonical Plancherel measure on the standard Borel space `PlancherelSpec μ D P`. -/
noncomputable def plancherelMeasure : Measure (PlancherelSpec μ D P) :=
  (plancherelTotalMeasure μ D P).comap (Subtype.val : PlancherelSpec μ D P → TotalSpec μ D P)

lemma map_val_plancherelMeasure (huni : MeasureTheory.IsUnimodularGroup G) :
    Measure.map (Subtype.val : PlancherelSpec μ D P → TotalSpec μ D P)
        (plancherelMeasure μ D P) =
      plancherelTotalMeasure μ D P := by
  rw [plancherelMeasure,
    map_comap_subtype_coe (measurableSet_plancherelSpecSet μ D P)]
  refine Measure.restrict_eq_self_of_ae_mem ?_
  rw [ae_iff]
  change plancherelTotalMeasure μ D P (plancherelSpecSet μ D P)ᶜ = 0
  rw [plancherelTotalMeasure, Measure.sum_apply _ (measurableSet_plancherelSpecSet μ D P).compl]
  refine tsum_eq_zero_iff.mpr fun d ↦ ?_
  rw [Measure.map_apply (measurable_sigmaMk_total μ D P d)
    (measurableSet_plancherelSpecSet μ D P).compl]
  have hpre : Sigma.mk d ⁻¹' (plancherelSpecSet μ D P)ᶜ = (plancherelFiberSet μ D P d)ᶜ := rfl
  rw [hpre, plancherelFiberMeasure,
    withDensity_apply _ (measurableSet_plancherelFiberSet μ D P d).compl]
  exact setLIntegral_measure_zero _ _ (ae_iff.mp (ae_mem_plancherelFiberSet μ D P huni d))

lemma lintegral_plancherelMeasure (huni : MeasureTheory.IsUnimodularGroup G)
    (F : TotalSpec μ D P → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ x : PlancherelSpec μ D P, F x.1 ∂(plancherelMeasure μ D P) =
      ∑' d : Option ℕ, ∫⁻ ω : CenterSpec μ D P d,
        ENNReal.ofReal (‖scaleCoef μ D P d ω‖ ^ 2) * F ⟨d, ω⟩ ∂(specMeasure μ D P d) := by
  calc ∫⁻ x : PlancherelSpec μ D P, F x.1 ∂(plancherelMeasure μ D P)
      = ∫⁻ z : TotalSpec μ D P, F z ∂(Measure.map Subtype.val (plancherelMeasure μ D P)) :=
        (lintegral_map hF measurable_subtype_coe).symm
    _ = ∫⁻ z : TotalSpec μ D P, F z ∂(plancherelTotalMeasure μ D P) := by
        rw [map_val_plancherelMeasure μ D P huni]
    _ = ∑' d : Option ℕ, ∫⁻ z : TotalSpec μ D P, F z
          ∂(Measure.map (Sigma.mk d) (plancherelFiberMeasure μ D P d)) :=
        lintegral_sum_measure F _
    _ = ∑' d : Option ℕ, ∫⁻ ω : CenterSpec μ D P d, F ⟨d, ω⟩
          ∂(plancherelFiberMeasure μ D P d) := by
        congr 1; ext d
        exact lintegral_map hF (measurable_sigmaMk_total μ D P d)
    _ = ∑' d : Option ℕ, ∫⁻ ω : CenterSpec μ D P d,
          ENNReal.ofReal (‖scaleCoef μ D P d ω‖ ^ 2) * F ⟨d, ω⟩ ∂(specMeasure μ D P d) := by
        congr 1; ext d
        refine lintegral_withDensity_eq_lintegral_mul _ ?_
          (hF.comp (measurable_sigmaMk_total μ D P d))
        exact (ENNReal.continuous_ofReal.comp (continuous_norm.pow 2)).measurable.comp
          (measurable_scaleCoef μ D P d)

/-- Enumeration of `Option ℕ` by `ℕ` for constructing explicit $\sigma$-finite covers. -/
def optOfNat : ℕ → Option ℕ
  | 0 => none
  | k + 1 => some k

lemma sigmaFinite_plancherelMeasure (huni : MeasureTheory.IsUnimodularGroup G) :
    SigmaFinite (plancherelMeasure μ D P) := by
  let S : ℕ → Set (TotalSpec μ D P) := fun i ↦
    {z : TotalSpec μ D P |
      z.1 = optOfNat (Nat.unpair i).1 ∧ ‖scaleCoef μ D P z.1 z.2‖ ^ 2 ≤ ((Nat.unpair i).2 : ℝ)}
  have hS_meas : ∀ i : ℕ, MeasurableSet (S i) := fun i ↦ by
    rw [MeasurableSpace.measurableSet_iInf]
    intro d
    change MeasurableSet (Sigma.mk d ⁻¹' S i)
    by_cases hd : d = optOfNat (Nat.unpair i).1
    · have hpre : Sigma.mk d ⁻¹' S i =
          {ω : CenterSpec μ D P d | ‖scaleCoef μ D P d ω‖ ^ 2 ≤ ((Nat.unpair i).2 : ℝ)} := by
        ext ω; simp [S, hd]
      rw [hpre]
      exact measurableSet_le
        ((continuous_norm.pow 2).measurable.comp (measurable_scaleCoef μ D P d)) measurable_const
    · have hpre : Sigma.mk d ⁻¹' S i = ∅ := by ext ω; simp [S, hd]
      rw [hpre]; exact MeasurableSet.empty
  refine ⟨⟨{
    set := fun i ↦ (Subtype.val : PlancherelSpec μ D P → TotalSpec μ D P) ⁻¹' S i
    set_mem := fun _ ↦ Set.mem_univ _
    finite := fun i ↦ by
      rw [← Measure.map_apply measurable_subtype_coe (hS_meas i),
        map_val_plancherelMeasure μ D P huni, plancherelTotalMeasure,
        Measure.sum_apply _ (hS_meas i)]
      let d₀ := optOfNat (Nat.unpair i).1
      rw [tsum_eq_single d₀]
      · rw [Measure.map_apply (measurable_sigmaMk_total μ D P d₀) (hS_meas i),
          plancherelFiberMeasure,
          withDensity_apply _ (measurable_sigmaMk_total μ D P d₀ (hS_meas i))]
        have hle : ∫⁻ ω in Sigma.mk d₀ ⁻¹' S i, ENNReal.ofReal (‖scaleCoef μ D P d₀ ω‖ ^ 2)
            ∂(specMeasure μ D P d₀) ≤
            ENNReal.ofReal ((Nat.unpair i).2 : ℝ) * specMeasure μ D P d₀ Set.univ := by
          calc ∫⁻ ω in Sigma.mk d₀ ⁻¹' S i, ENNReal.ofReal (‖scaleCoef μ D P d₀ ω‖ ^ 2)
                ∂(specMeasure μ D P d₀)
              ≤ ∫⁻ _ in Sigma.mk d₀ ⁻¹' S i, ENNReal.ofReal ((Nat.unpair i).2 : ℝ)
                  ∂(specMeasure μ D P d₀) :=
                setLIntegral_mono' (measurable_sigmaMk_total μ D P d₀ (hS_meas i)) fun ω hω ↦
                  ENNReal.ofReal_le_ofReal hω.2
            _ = ENNReal.ofReal ((Nat.unpair i).2 : ℝ) *
                  specMeasure μ D P d₀ (Sigma.mk d₀ ⁻¹' S i) := setLIntegral_const _ _
            _ ≤ ENNReal.ofReal ((Nat.unpair i).2 : ℝ) * specMeasure μ D P d₀ Set.univ := by
                gcongr; exact Set.subset_univ _
        exact hle.trans_lt
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top (specMeasure μ D P d₀) _))
      · intro d hd
        rw [Measure.map_apply (measurable_sigmaMk_total μ D P d) (hS_meas i)]
        have hpre : Sigma.mk d ⁻¹' S i = ∅ := by ext ω; simp [S, d₀, hd]
        simp [hpre]
    spanning := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
      let a : ℕ := match x.1.1 with | none => 0 | some k => k + 1
      let b : ℕ := ⌈‖scaleCoef μ D P x.1.1 x.1.2‖ ^ 2⌉₊
      refine ⟨Nat.pair a b, ?_, ?_⟩
      · rw [Nat.unpair_pair]
        cases hx : x.1.1 <;> simp [a, optOfNat, hx]
      · rw [Nat.unpair_pair]
        exact Nat.le_ceil _ }⟩⟩

/-- Lifted irreducible fiber representation on `PlancherelSpec μ D P`. -/
noncomputable def plancherelRep (x : PlancherelSpec μ D P) :
    ContRepresentation ℂ G (LiftedFiber.{v} x.1.1) :=
  liftedFiberRep.{u, v} μ D P (toGoodSpec μ D P x)

/-- Fundamental measurable vector sequence on `PlancherelSpec μ D P`. -/
noncomputable def plancherelFundSeq (n : ℕ) (x : PlancherelSpec μ D P) :
    LiftedFiber.{v} x.1.1 :=
  fiberFundSeq.{u, v} μ D P n (toGoodSpec μ D P x)

@[simp]
lemma hilbertSchmidtEnergy_liftOp (d : Option ℕ) (S : FiberSpace d →L[ℂ] FiberSpace d) :
    (liftOp.{v} d S).hilbertSchmidtEnergy (liftedFiberBasis.{v} d) =
      S.hilbertSchmidtEnergy (fiberBasis d) := by
  rw [ContinuousLinearMap.hilbertSchmidtEnergy_eq_tsum_tsum _ (liftedFiberBasis.{v} d)
      (liftedFiberBasis.{v} d),
    ContinuousLinearMap.hilbertSchmidtEnergy_eq_tsum_tsum _ (fiberBasis d) (fiberBasis d)]
  refine tsum_congr fun i ↦ tsum_congr fun j ↦ ?_
  rw [inner_liftOp_liftedFiberBasis.{v}, fiberBasis_apply, fiberBasis_apply]

/-- Hilbert–Schmidt energy of `fiberOp (leftConvOp (P.A0 k))` on `TotalSpec μ D P`. -/
noncomputable def fiberEnergyA0 (k : ℕ) (z : TotalSpec μ D P) : ℝ≥0∞ :=
  (fiberOp μ D P z.1 (leftConvOp μ (P.A0 k)) (leftConvOp_mem_opStarAlg μ D P k) z.2
    ).hilbertSchmidtEnergy (fiberBasis z.1)

/-- Hilbert–Schmidt energy of `fiberOp (leftConvOp (P.A0 k₁)) - fiberOp (leftConvOp (P.A0 k₂))`
on `TotalSpec μ D P`. -/
noncomputable def fiberEnergyA0Sub (k₁ k₂ : ℕ) (z : TotalSpec μ D P) : ℝ≥0∞ :=
  (fiberOp μ D P z.1 (leftConvOp μ (P.A0 k₁)) (leftConvOp_mem_opStarAlg μ D P k₁) z.2 -
    fiberOp μ D P z.1 (leftConvOp μ (P.A0 k₂)) (leftConvOp_mem_opStarAlg μ D P k₂) z.2
    ).hilbertSchmidtEnergy (fiberBasis z.1)

omit [μ.IsMulRightInvariant] in
lemma measurable_fiberEnergyA0 (k : ℕ) : Measurable (fiberEnergyA0 μ D P k) := by
  intro U hU
  rw [MeasurableSpace.measurableSet_iInf]
  intro d
  change MeasurableSet ((fun ω : CenterSpec μ D P d ↦ fiberEnergyA0 μ D P k ⟨d, ω⟩) ⁻¹' U)
  have heq : (fun ω : CenterSpec μ D P d ↦ fiberEnergyA0 μ D P k ⟨d, ω⟩) =
      fun ω ↦ ∑' i : DimIdx d, ∑' j : DimIdx d,
        ‖⟪fiberVec d j, fiberOp μ D P d (leftConvOp μ (P.A0 k))
          (leftConvOp_mem_opStarAlg μ D P k) ω (fiberVec d i)⟫_ℂ‖ₑ ^ 2 := by
    funext ω
    unfold fiberEnergyA0
    rw [ContinuousLinearMap.hilbertSchmidtEnergy_eq_tsum_tsum _ (fiberBasis d) (fiberBasis d)]
    simp only [fiberBasis_apply]
  rw [heq]
  exact (Measurable.tsum fun i ↦ Measurable.tsum fun j ↦
    (measurable_fiberOp_entry μ D P d _ _ j i).eNorm.pow_const 2) hU

omit [μ.IsMulRightInvariant] in
lemma measurable_fiberEnergyA0Sub (k₁ k₂ : ℕ) : Measurable (fiberEnergyA0Sub μ D P k₁ k₂) := by
  intro U hU
  rw [MeasurableSpace.measurableSet_iInf]
  intro d
  change MeasurableSet ((fun ω : CenterSpec μ D P d ↦ fiberEnergyA0Sub μ D P k₁ k₂ ⟨d, ω⟩) ⁻¹' U)
  have heq : (fun ω : CenterSpec μ D P d ↦ fiberEnergyA0Sub μ D P k₁ k₂ ⟨d, ω⟩) =
      fun ω ↦ ∑' i : DimIdx d, ∑' j : DimIdx d,
        ‖⟪fiberVec d j, fiberOp μ D P d (leftConvOp μ (P.A0 k₁))
            (leftConvOp_mem_opStarAlg μ D P k₁) ω (fiberVec d i)⟫_ℂ -
          ⟪fiberVec d j, fiberOp μ D P d (leftConvOp μ (P.A0 k₂))
            (leftConvOp_mem_opStarAlg μ D P k₂) ω (fiberVec d i)⟫_ℂ‖ₑ ^ 2 := by
    funext ω
    unfold fiberEnergyA0Sub
    rw [ContinuousLinearMap.hilbertSchmidtEnergy_eq_tsum_tsum _ (fiberBasis d) (fiberBasis d)]
    refine tsum_congr fun i ↦ tsum_congr fun j ↦ ?_
    rw [fiberBasis_apply, fiberBasis_apply, sub_apply, inner_sub_right]
  rw [heq]
  exact (Measurable.tsum fun i ↦ Measurable.tsum fun j ↦
    ((measurable_fiberOp_entry μ D P d _ _ j i).sub
      (measurable_fiberOp_entry μ D P d _ _ j i)).eNorm.pow_const 2) hU

lemma lintegral_fiberEnergyA0 (huni : MeasureTheory.IsUnimodularGroup G) (k : ℕ) :
    ∫⁻ x : PlancherelSpec μ D P, fiberEnergyA0 μ D P k x.1 ∂(plancherelMeasure μ D P) =
      ENNReal.ofReal (∫ g : G, ‖P.A0 k g‖ ^ 2 ∂μ) := by
  rw [lintegral_plancherelMeasure μ D P huni _ (measurable_fiberEnergyA0 μ D P k)]
  have hfiber : ∀ d : Option ℕ,
      ∫⁻ ω : CenterSpec μ D P d,
          ENNReal.ofReal (‖scaleCoef μ D P d ω‖ ^ 2) * fiberEnergyA0 μ D P k ⟨d, ω⟩
          ∂(specMeasure μ D P d) =
        ENNReal.ofReal (‖D.z d (ccToL2 μ (P.A0 k))‖ ^ 2) := by
    intro d
    rw [← lintegral_tsum_fEntry_sq μ D P huni d k]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_mem_plancherelFiberSet μ D P huni d] with ω hω
    have hhs : ω ∈ hsSummableSet μ D P d k := Set.mem_iInter.mp hω.1.2 k
    rw [← hilbertSchmidtEnergy_hsOp μ D P d k hhs,
      hsOp_eq_scaleCoef_smul_fiberOp μ D P d hω k,
      ContinuousLinearMap.hilbertSchmidtEnergy_smul,
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rfl
  simp_rw [hfiber]
  have hhas := hasSum_norm_sq_z μ D (ccToL2 μ (P.A0 k))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hhas.summable, hhas.tsum_eq,
    norm_ccToL2_sq]

lemma lintegral_fiberEnergyA0Sub (huni : MeasureTheory.IsUnimodularGroup G) (k₁ k₂ : ℕ) :
    ∫⁻ x : PlancherelSpec μ D P, fiberEnergyA0Sub μ D P k₁ k₂ x.1 ∂(plancherelMeasure μ D P) =
      ENNReal.ofReal (∫ g : G, ‖P.A0 k₁ g - P.A0 k₂ g‖ ^ 2 ∂μ) := by
  rw [lintegral_plancherelMeasure μ D P huni _ (measurable_fiberEnergyA0Sub μ D P k₁ k₂)]
  have hfiber : ∀ d : Option ℕ,
      ∫⁻ ω : CenterSpec μ D P d,
          ENNReal.ofReal (‖scaleCoef μ D P d ω‖ ^ 2) * fiberEnergyA0Sub μ D P k₁ k₂ ⟨d, ω⟩
          ∂(specMeasure μ D P d) =
        ENNReal.ofReal (‖D.z d (ccToL2 μ (P.A0 k₁ - P.A0 k₂))‖ ^ 2) := by
    intro d
    rw [← lintegral_tsum_fEntry_sub_sq μ D P huni d k₁ k₂]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_mem_plancherelFiberSet μ D P huni d] with ω hω
    have hhs₁ : ω ∈ hsSummableSet μ D P d k₁ := Set.mem_iInter.mp hω.1.2 k₁
    have hhs₂ : ω ∈ hsSummableSet μ D P d k₂ := Set.mem_iInter.mp hω.1.2 k₂
    rw [← hilbertSchmidtEnergy_hsOp_sub μ D P d k₁ k₂ hhs₁ hhs₂,
      hsOp_eq_scaleCoef_smul_fiberOp μ D P d hω k₁,
      hsOp_eq_scaleCoef_smul_fiberOp μ D P d hω k₂,
      ← smul_sub, ContinuousLinearMap.hilbertSchmidtEnergy_smul,
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rfl
  simp_rw [hfiber]
  have hhas := hasSum_norm_sq_z μ D (ccToL2 μ (P.A0 k₁ - P.A0 k₂))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hhas.summable, hhas.tsum_eq,
    norm_ccToL2_sq]
  rfl

lemma energy_integratedOp_A0 (x : PlancherelSpec μ D P) (k : ℕ) :
    (ContRepresentation.integratedOp
      (isUnitary_liftedFiberRep.{u, v} μ D P (toGoodSpec μ D P x))
      (isStronglyContinuous_liftedFiberRep.{u, v} μ D P (toGoodSpec μ D P x)) μ (P.A0 k)
    ).hilbertSchmidtEnergy (liftedFiberBasis.{v} x.1.1) = fiberEnergyA0 μ D P k x.1 := by
  rw [integratedOp_liftedFiberRep_A0.{u, v} μ D P (toGoodSpec μ D P x) k]
  exact hilbertSchmidtEnergy_liftOp.{v} x.1.1 _

lemma energy_integratedOp_A0Sub (x : PlancherelSpec μ D P) (k₁ k₂ : ℕ) :
    (ContRepresentation.integratedOp
      (isUnitary_liftedFiberRep.{u, v} μ D P (toGoodSpec μ D P x))
      (isStronglyContinuous_liftedFiberRep.{u, v} μ D P (toGoodSpec μ D P x)) μ
        (P.A0 k₁ - P.A0 k₂)
    ).hilbertSchmidtEnergy (liftedFiberBasis.{v} x.1.1) = fiberEnergyA0Sub μ D P k₁ k₂ x.1 := by
  rw [map_sub,
    integratedOp_liftedFiberRep_A0.{u, v} μ D P (toGoodSpec μ D P x) k₁,
    integratedOp_liftedFiberRep_A0.{u, v} μ D P (toGoodSpec μ D P x) k₂,
    ← liftOp_sub.{v} (toGoodSpec μ D P x).1.1]
  exact hilbertSchmidtEnergy_liftOp.{v} x.1.1 _

end PlancherelMeasureAndIdentity

section PointwiseHSConvergence

private lemma hs_tendsto_of_weighted_sum
    {G : Type u} [TopologicalSpace G] [MeasurableSpace G] (μ : Measure G)
    {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {ι : Type*} (b : HilbertBasis ι ℂ K)
    (T : C_c(G, ℂ) →ₗ[ℂ] (K →L[ℂ] K))
    (hT_le : ∀ φ : C_c(G, ℂ), ‖T φ‖ ≤ ∫ g : G, ‖φ g‖ ∂μ)
    (f : C_c(G, ℂ)) (gseq : ℕ → C_c(G, ℂ))
    (hgL1 : ∀ n : ℕ, (∫ g : G, ‖gseq n g - f g‖ ∂μ) < (1 / 4 : ℝ) ^ n)
    (hE0 : (T (gseq 0)).hilbertSchmidtEnergy b < ⊤)
    (hW : (∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ n) *
        (T (gseq (n + 1) - gseq n)).hilbertSchmidtEnergy b) < ⊤) :
    (T f).IsHilbertSchmidt ∧
    Tendsto (fun m ↦ (T (gseq m)).hilbertSchmidtNorm ^ 2) atTop
      (𝓝 ((T f).hilbertSchmidtNorm ^ 2)) ∧
    (∀ m : ℕ, (T (gseq m)).hilbertSchmidtNorm ^ 2 ≤
      2 * ((T (gseq 0)).hilbertSchmidtEnergy b).toReal +
      4 * (∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ n) *
        (T (gseq (n + 1) - gseq n)).hilbertSchmidtEnergy b).toReal) := by
  let Wval : ℝ≥0∞ := ∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ n) *
    (T (gseq (n + 1) - gseq n)).hilbertSchmidtEnergy b
  have hΔ_fin : ∀ n : ℕ, (T (gseq (n + 1) - gseq n)).hilbertSchmidtEnergy b ≠ ⊤ := by
    intro n
    have hterm_le : ENNReal.ofReal ((2 : ℝ) ^ n) *
        (T (gseq (n + 1) - gseq n)).hilbertSchmidtEnergy b ≤ Wval :=
      le_tsum (f := fun n ↦ ENNReal.ofReal ((2 : ℝ) ^ n) *
        (T (gseq (n + 1) - gseq n)).hilbertSchmidtEnergy b) n
    have hterm_lt : ENNReal.ofReal ((2 : ℝ) ^ n) *
        (T (gseq (n + 1) - gseq n)).hilbertSchmidtEnergy b < ⊤ := hterm_le.trans_lt hW
    intro htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne'] at hterm_lt
    exact lt_irrefl ⊤ hterm_lt
  have hΔ_sum_sq : Summable (fun n : ℕ ↦
      (2 : ℝ) ^ n * (T (gseq (n + 1) - gseq n)).hilbertSchmidtNorm ^ 2) := by
    have hs := ENNReal.summable_toReal hW.ne
    have heq : (fun n : ℕ ↦
        (ENNReal.ofReal ((2 : ℝ) ^ n) *
          (T (gseq (n + 1) - gseq n)).hilbertSchmidtEnergy b).toReal) =
        fun n ↦ (2 : ℝ) ^ n * (T (gseq (n + 1) - gseq n)).hilbertSchmidtNorm ^ 2 := by
      funext n
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
        ContinuousLinearMap.sq_hilbertSchmidtNorm _ b]
    rwa [heq] at hs
  have hΔ_tsum_sq : (∑' n : ℕ,
      (2 : ℝ) ^ n * (T (gseq (n + 1) - gseq n)).hilbertSchmidtNorm ^ 2) = Wval.toReal := by
    have hof : Wval = ENNReal.ofReal (∑' n : ℕ,
        (2 : ℝ) ^ n * (T (gseq (n + 1) - gseq n)).hilbertSchmidtNorm ^ 2) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hΔ_sum_sq]
      refine tsum_congr fun n ↦ ?_
      rw [ENNReal.ofReal_mul (by positivity),
        ContinuousLinearMap.ofReal_sq_hilbertSchmidtNorm _ b (hΔ_fin n)]
    rw [hof, ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ by positivity)]
  have hΔ_sum : Summable (fun n : ℕ ↦ (T (gseq (n + 1) - gseq n)).hilbertSchmidtNorm) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
      (fun n ↦ ?_) ((summable_geometric_two.add hΔ_sum_sq).mul_left (1 / 2 : ℝ))
    set a := (T (gseq (n + 1) - gseq n)).hilbertSchmidtNorm
    have h1 : (2 : ℝ) ^ n * (a - (1 / 2 : ℝ) ^ n) ^ 2 ≥ 0 := by positivity
    have h2 : (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
    have h3 : (2 : ℝ) ^ n * ((1 / 2 : ℝ) ^ n) ^ 2 = (1 / 2 : ℝ) ^ n := by
      rw [sq, ← mul_assoc, h2, one_mul]
    nlinarith
  have htail_sq_le : ∀ m N : ℕ,
      (∑ r ∈ Finset.Ico m N, (T (gseq (r + 1) - gseq r)).hilbertSchmidtNorm) ^ 2 ≤
        2 * Wval.toReal := by
    intro m N
    let a : ℕ → ℝ := fun r ↦ √((1 / 2 : ℝ) ^ r)
    let c : ℕ → ℝ := fun r ↦ √((2 : ℝ) ^ r) * (T (gseq (r + 1) - gseq r)).hilbertSchmidtNorm
    have hprod : ∀ r, a r * c r = (T (gseq (r + 1) - gseq r)).hilbertSchmidtNorm := fun r ↦ by
      simp only [a, c, ← mul_assoc, ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ r)]
      have h1 : (1 / 2 : ℝ) ^ r * (2 : ℝ) ^ r = 1 := by rw [← mul_pow]; norm_num
      rw [h1, Real.sqrt_one, one_mul]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico m N) a c
    simp_rw [hprod] at hcs
    have ha_le : ∑ r ∈ Finset.Ico m N, a r ^ 2 ≤ 2 := by
      have hsq : ∀ r, a r ^ 2 = (1 / 2 : ℝ) ^ r := fun r ↦ Real.sq_sqrt (by positivity)
      simp_rw [hsq]
      calc ∑ r ∈ Finset.Ico m N, (1 / 2 : ℝ) ^ r
          ≤ ∑' r : ℕ, (1 / 2 : ℝ) ^ r :=
            summable_geometric_two.sum_le_tsum (Finset.Ico m N) (fun _ _ ↦ by positivity)
        _ = 2 := tsum_geometric_two
    have hc_le : ∑ r ∈ Finset.Ico m N, c r ^ 2 ≤ Wval.toReal := by
      have hsq : ∀ r, c r ^ 2 =
          (2 : ℝ) ^ r * (T (gseq (r + 1) - gseq r)).hilbertSchmidtNorm ^ 2 := fun r ↦ by
        simp only [c, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ r)]
      simp_rw [hsq]
      rw [← hΔ_tsum_sq]
      exact hΔ_sum_sq.sum_le_tsum (Finset.Ico m N) (fun _ _ ↦ by positivity)
    exact hcs.trans (mul_le_mul ha_le hc_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (by positivity))
  have htele : ∀ {m n : ℕ}, m ≤ n →
      (T (gseq n - gseq m)).hilbertSchmidtEnergy b ≠ ⊤ ∧
      (T (gseq n - gseq m)).hilbertSchmidtNorm ≤
        ∑ r ∈ Finset.Ico m n, (T (gseq (r + 1) - gseq r)).hilbertSchmidtNorm := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base =>
      simp only [sub_self, map_zero, ContinuousLinearMap.hilbertSchmidtEnergy_zero,
        ContinuousLinearMap.hilbertSchmidtNorm_zero, Finset.Ico_self, Finset.sum_empty]
      exact ⟨ENNReal.zero_ne_top, le_rfl⟩
    | succ n hmn ih =>
      have hsplit : T (gseq (n + 1) - gseq m) =
          T (gseq (n + 1) - gseq n) + T (gseq n - gseq m) := by
        rw [← map_add]; congr 1; abel
      have hfin_add : (T (gseq (n + 1) - gseq m)).hilbertSchmidtEnergy b ≠ ⊤ := by
        rw [hsplit, ← ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ b]
        exact ((ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ b).mpr
          (hΔ_fin n)).add
          ((ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ b).mpr ih.1)
      refine ⟨hfin_add, ?_⟩
      rw [hsplit, Finset.sum_Ico_succ_top hmn]
      have htri := ContinuousLinearMap.hilbertSchmidtNorm_add_le _ (T (gseq n - gseq m)) b
        (hΔ_fin n)
      linarith [ih.2]
  have hA0_fin : ∀ m : ℕ, (T (gseq m)).hilbertSchmidtEnergy b ≠ ⊤ := fun m ↦ by
    have hsplit : T (gseq m) = T (gseq m - gseq 0) + T (gseq 0) := by
      rw [← map_add]; congr 1; abel
    rw [hsplit, ← ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ b]
    exact ((ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ b).mpr
      (htele (Nat.zero_le m)).1).add
      ((ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ b).mpr hE0.ne)
  let tailSum : ℕ → ℝ := fun m ↦
    ∑' r : ℕ, (T (gseq (m + r + 1) - gseq (m + r))).hilbertSchmidtNorm
  have htail_sum : ∀ m : ℕ,
      Summable (fun r : ℕ ↦ (T (gseq (m + r + 1) - gseq (m + r))).hilbertSchmidtNorm) := fun m ↦ by
    have h := hΔ_sum.comp_injective (add_right_injective m)
    simpa only [Function.comp_def, add_comm] using h
  have htail_nonneg : ∀ m : ℕ, 0 ≤ tailSum m := fun m ↦
    tsum_nonneg fun _ ↦ ContinuousLinearMap.hilbertSchmidtNorm_nonneg _
  have hdiff_le : ∀ m : ℕ,
      (T (f - gseq m)).hilbertSchmidtEnergy b ≤ ENNReal.ofReal (tailSum m ^ 2) := by
    intro m
    rw [ContinuousLinearMap.hilbertSchmidtEnergy_def, tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    have hconv_i : ∀ i : ι,
        Tendsto (fun n ↦ ‖T (gseq n - gseq m) (b i)‖ ^ 2) atTop
          (𝓝 (‖T (f - gseq m) (b i)‖ ^ 2)) := by
      intro i
      have hvec : Tendsto (fun n ↦ T (gseq n - gseq m) (b i)) atTop (𝓝 (T (f - gseq m) (b i))) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num : (1 / 4 : ℝ) < 1))
        have hsub : T (gseq n - gseq m) (b i) - T (f - gseq m) (b i) = T (gseq n - f) (b i) := by
          rw [← sub_apply, ← map_sub]; congr 2; abel
        rw [hsub]
        have hnorm_b : ‖b i‖ = 1 := b.orthonormal.1 i
        calc ‖T (gseq n - f) (b i)‖
            ≤ ‖T (gseq n - f)‖ * ‖b i‖ := ContinuousLinearMap.le_opNorm _ _
          _ = ‖T (gseq n - f)‖ := by rw [hnorm_b, mul_one]
          _ ≤ ∫ g : G, ‖(gseq n - f) g‖ ∂μ := hT_le _
          _ ≤ (1 / 4 : ℝ) ^ n := (hgL1 n).le
      exact (hvec.norm).pow 2
    have hconv_s : Tendsto (fun n ↦ ∑ i ∈ s, ‖T (gseq n - gseq m) (b i)‖ ^ 2)
        atTop (𝓝 (∑ i ∈ s, ‖T (f - gseq m) (b i)‖ ^ 2)) := by
      induction s using Finset.cons_induction_on with
      | empty => simp
      | cons a s ha ih =>
        simp only [Finset.sum_cons]
        exact (hconv_i a).add ih
    have hev_le : ∀ᶠ n in atTop,
        ∑ i ∈ s, ‖T (gseq n - gseq m) (b i)‖ ^ 2 ≤ tailSum m ^ 2 := by
      filter_upwards [eventually_ge_atTop m] with n hmn
      have hfin_s : ENNReal.ofReal (∑ i ∈ s, ‖T (gseq n - gseq m) (b i)‖ ^ 2) ≤
          ENNReal.ofReal ((T (gseq n - gseq m)).hilbertSchmidtNorm ^ 2) := by
        rw [ContinuousLinearMap.ofReal_sq_hilbertSchmidtNorm _ b (htele hmn).1,
          ContinuousLinearMap.hilbertSchmidtEnergy_def,
          ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
        have hterm : ∀ i ∈ s, ENNReal.ofReal (‖T (gseq n - gseq m) (b i)‖ ^ 2) =
            ‖T (gseq n - gseq m) (b i)‖ₑ ^ 2 := fun i _ ↦ by
          rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
        rw [Finset.sum_congr rfl hterm]
        exact sum_le_tsum s
      have hle_hs : ∑ i ∈ s, ‖T (gseq n - gseq m) (b i)‖ ^ 2 ≤
          (T (gseq n - gseq m)).hilbertSchmidtNorm ^ 2 :=
        (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hfin_s
      have hsum_le_tail : ∑ r ∈ Finset.Ico m n,
          (T (gseq (r + 1) - gseq r)).hilbertSchmidtNorm ≤ tailSum m := by
        have hreindex : ∑ r ∈ Finset.Ico m n,
            (T (gseq (r + 1) - gseq r)).hilbertSchmidtNorm =
            ∑ r ∈ Finset.range (n - m),
              (T (gseq (m + r + 1) - gseq (m + r))).hilbertSchmidtNorm := by
          rw [Finset.sum_Ico_eq_sum_range]
        rw [hreindex]
        exact (htail_sum m).sum_le_tsum (Finset.range (n - m))
          (fun _ _ ↦ ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
      exact hle_hs.trans (pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
        ((htele hmn).2.trans hsum_le_tail) 2)
    have hreal_le : ∑ i ∈ s, ‖T (f - gseq m) (b i)‖ ^ 2 ≤ tailSum m ^ 2 :=
      le_of_tendsto hconv_s hev_le
    calc ∑ i ∈ s, ‖T (f - gseq m) (b i)‖ₑ ^ 2
        = ENNReal.ofReal (∑ i ∈ s, ‖T (f - gseq m) (b i)‖ ^ 2) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      _ ≤ ENNReal.ofReal (tailSum m ^ 2) := ENNReal.ofReal_le_ofReal hreal_le
  have hdiff_fin : ∀ m : ℕ, (T (f - gseq m)).hilbertSchmidtEnergy b ≠ ⊤ := fun m ↦
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hdiff_le m)
  have hf_hs : (T f).IsHilbertSchmidt := by
    have hsplit : T f = T (f - gseq 0) + T (gseq 0) := by rw [← map_add]; congr 1; abel
    rw [hsplit]
    exact ((ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ b).mpr
      (hdiff_fin 0)).add
      ((ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ b).mpr (hA0_fin 0))
  have htail_lim : Tendsto tailSum atTop (𝓝 0) := by
    have h0 := tendsto_sum_nat_add (fun r ↦ (T (gseq (r + 1) - gseq r)).hilbertSchmidtNorm)
    have heq : (fun m ↦ ∑' r : ℕ,
        (T (gseq (r + m + 1) - gseq (r + m))).hilbertSchmidtNorm) = tailSum := by
      funext m; refine tsum_congr fun r ↦ by rw [add_comm r m]
    rwa [heq] at h0
  have hnorm_lim : Tendsto (fun m ↦ (T (gseq m)).hilbertSchmidtNorm) atTop
      (𝓝 (T f).hilbertSchmidtNorm) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) htail_lim
    rw [Real.norm_eq_abs]
    have hdiff_norm : (T (f - gseq m)).hilbertSchmidtNorm ≤ tailSum m := by
      have hsq : (T (f - gseq m)).hilbertSchmidtNorm ^ 2 ≤ tailSum m ^ 2 := by
        rw [ContinuousLinearMap.sq_hilbertSchmidtNorm _ b]
        have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hdiff_le m)
        rwa [ENNReal.toReal_ofReal (sq_nonneg _)] at hle
      exact (sq_le_sq₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) (htail_nonneg m)).mp hsq
    have h1 : (T f).hilbertSchmidtNorm ≤
        (T (f - gseq m)).hilbertSchmidtNorm + (T (gseq m)).hilbertSchmidtNorm := by
      have hsplit : T f = T (f - gseq m) + T (gseq m) := by rw [← map_add]; congr 1; abel
      rw [hsplit]
      exact ContinuousLinearMap.hilbertSchmidtNorm_add_le _ _ b (hdiff_fin m)
    have h2 : (T (gseq m)).hilbertSchmidtNorm ≤
        (T (f - gseq m)).hilbertSchmidtNorm + (T f).hilbertSchmidtNorm := by
      have hsplit : T (gseq m) = (-1 : ℂ) • T (f - gseq m) + T f := by
        rw [neg_one_smul, ← map_neg, ← map_add]; congr 1; abel
      have hneg_fin : ((-1 : ℂ) • T (f - gseq m)).hilbertSchmidtEnergy b ≠ ⊤ := by
        rw [ContinuousLinearMap.hilbertSchmidtEnergy_smul]
        exact ENNReal.mul_ne_top (ENNReal.pow_ne_top eNorm_ne_top) (hdiff_fin m)
      rw [hsplit]
      have htri := ContinuousLinearMap.hilbertSchmidtNorm_add_le _ (T f) b hneg_fin
      simpa only [ContinuousLinearMap.hilbertSchmidtNorm_smul, norm_neg, norm_one, one_mul]
        using htri
    rw [abs_le]
    constructor <;> linarith
  refine ⟨hf_hs, hnorm_lim.pow 2, fun m ↦ ?_⟩
  have hsplit : T (gseq m) = T (gseq m - gseq 0) + T (gseq 0) := by rw [← map_add]; congr 1; abel
  have htri := ContinuousLinearMap.hilbertSchmidtNorm_add_le
    (T (gseq m - gseq 0)) (T (gseq 0)) b (htele (Nat.zero_le m)).1
  rw [← hsplit] at htri
  have hsq1 : (T (gseq m)).hilbertSchmidtNorm ^ 2 ≤
      2 * (T (gseq 0)).hilbertSchmidtNorm ^ 2 +
        2 * (T (gseq m - gseq 0)).hilbertSchmidtNorm ^ 2 := by
    have hsq := pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) htri 2
    nlinarith [sq_nonneg
      ((T (gseq m - gseq 0)).hilbertSchmidtNorm - (T (gseq 0)).hilbertSchmidtNorm)]
  have h0eq : (T (gseq 0)).hilbertSchmidtNorm ^ 2 = ((T (gseq 0)).hilbertSchmidtEnergy b).toReal :=
    ContinuousLinearMap.sq_hilbertSchmidtNorm _ b
  have hΔsq : (T (gseq m - gseq 0)).hilbertSchmidtNorm ^ 2 ≤ 2 * Wval.toReal :=
    (pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
      (htele (Nat.zero_le m)).2 2).trans (htail_sq_le 0 m)
  linarith

end PointwiseHSConvergence

section PlancherelIdentity

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] [μ.IsInvInvariant]
  (D : TypeIDecomp (leftRegularVNA μ)) (P : PlancherelFrame μ D)

/-- Full Plancherel Hilbert–Schmidt identity for every compactly supported continuous function
`f : C_c(G, ℂ)` obtained by `L¹ ∩ L²` approximation from `P.A0` and dominated convergence. -/
theorem plancherel_identity_cc (huni : MeasureTheory.IsUnimodularGroup G) (f : C_c(G, ℂ)) :
    (∀ᵐ x ∂(plancherelMeasure μ D P),
      (ContRepresentation.integratedOp
        (isUnitary_liftedFiberRep.{u, v} μ D P (toGoodSpec μ D P x))
        (isStronglyContinuous_liftedFiberRep.{u, v} μ D P (toGoodSpec μ D P x)) μ f
      ).IsHilbertSchmidt) ∧
    Integrable (fun x : PlancherelSpec μ D P ↦
      (ContRepresentation.integratedOp
        (isUnitary_liftedFiberRep.{u, v} μ D P (toGoodSpec μ D P x))
        (isStronglyContinuous_liftedFiberRep.{u, v} μ D P (toGoodSpec μ D P x)) μ f
      ).hilbertSchmidtNorm ^ 2) (plancherelMeasure μ D P) ∧
    (∫ g : G, ‖f g‖ ^ 2 ∂μ) =
      ∫ x : PlancherelSpec μ D P,
        (ContRepresentation.integratedOp
          (isUnitary_liftedFiberRep.{u, v} μ D P (toGoodSpec μ D P x))
          (isStronglyContinuous_liftedFiberRep.{u, v} μ D P (toGoodSpec μ D P x)) μ f
        ).hilbertSchmidtNorm ^ 2 ∂(plancherelMeasure μ D P) := by
  let μPl := plancherelMeasure μ D P
  let intOp : ∀ (x : PlancherelSpec μ D P), C_c(G, ℂ) →ₗ[ℂ]
      (LiftedFiber.{v} x.1.1 →L[ℂ] LiftedFiber.{v} x.1.1) := fun x ↦
    ContRepresentation.integratedOp
      (isUnitary_liftedFiberRep.{u, v} μ D P (toGoodSpec μ D P x))
      (isStronglyContinuous_liftedFiberRep.{u, v} μ D P (toGoodSpec μ D P x)) μ
  have hex_k : ∀ n : ℕ, ∃ k : ℕ,
      (∫ g : G, ‖P.A0 k g - f g‖ ∂μ) < (1 / 4 : ℝ) ^ n ∧
      (∫ g : G, ‖P.A0 k g - f g‖ ^ 2 ∂μ) < (1 / 4 : ℝ) ^ n := fun n ↦
    P.A0_dense f ((1 / 4 : ℝ) ^ n) (by positivity)
  choose k hkL1 hkL2 using hex_k
  have hint_sq : ∀ φ : C_c(G, ℂ), Integrable (fun g : G ↦ ‖φ g‖ ^ 2) μ := fun φ ↦
    ((continuous_pow 2).comp φ.continuous.norm).integrable_of_hasCompactSupport
      (φ.hasCompactSupport.norm.comp_left (g := fun r : ℝ ↦ r ^ 2) (by norm_num))
  have hΔ_L2 : ∀ n : ℕ,
      (∫ g : G, ‖P.A0 (k (n + 1)) g - P.A0 (k n) g‖ ^ 2 ∂μ) ≤ 4 * (1 / 4 : ℝ) ^ n := by
    intro n
    have hint1 : Integrable (fun g : G ↦ ‖P.A0 (k (n + 1)) g - f g‖ ^ 2) μ :=
      hint_sq (P.A0 (k (n + 1)) - f)
    have hint2 : Integrable (fun g : G ↦ ‖P.A0 (k n) g - f g‖ ^ 2) μ :=
      hint_sq (P.A0 (k n) - f)
    have hintΔ : Integrable (fun g : G ↦ ‖P.A0 (k (n + 1)) g - P.A0 (k n) g‖ ^ 2) μ :=
      hint_sq (P.A0 (k (n + 1)) - P.A0 (k n))
    have hpt : ∀ g : G,
        ‖P.A0 (k (n + 1)) g - P.A0 (k n) g‖ ^ 2 ≤
          2 * ‖P.A0 (k (n + 1)) g - f g‖ ^ 2 + 2 * ‖P.A0 (k n) g - f g‖ ^ 2 := fun g ↦ by
      have htri : ‖P.A0 (k (n + 1)) g - P.A0 (k n) g‖ ≤
          ‖P.A0 (k (n + 1)) g - f g‖ + ‖P.A0 (k n) g - f g‖ := by
        simpa only [sub_sub_sub_cancel_right] using
          norm_sub_le (P.A0 (k (n + 1)) g - f g) (P.A0 (k n) g - f g)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖P.A0 (k (n + 1)) g - f g‖ - ‖P.A0 (k n) g - f g‖)]
    have hmono := integral_mono hintΔ ((hint1.const_mul 2).add (hint2.const_mul 2)) hpt
    dsimp only [Pi.add_apply] at hmono
    rw [integral_add (hint1.const_mul 2) (hint2.const_mul 2),
      integral_const_mul, integral_const_mul] at hmono
    have hpow : (1 / 4 : ℝ) ^ (n + 1) ≤ (1 / 4 : ℝ) ^ n := by
      rw [pow_succ]; nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / 4) n]
    linarith [hkL2 (n + 1), hkL2 n]
  let W : PlancherelSpec μ D P → ℝ≥0∞ := fun x ↦
    ∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ n) * fiberEnergyA0Sub μ D P (k (n + 1)) (k n) x.1
  have hW_term : ∀ n : ℕ, Measurable (fun x : PlancherelSpec μ D P ↦
      ENNReal.ofReal ((2 : ℝ) ^ n) * fiberEnergyA0Sub μ D P (k (n + 1)) (k n) x.1) := fun n ↦
    measurable_const.mul ((measurable_fiberEnergyA0Sub μ D P (k (n + 1)) (k n)).comp
      measurable_subtype_coe)
  have hW_meas : Measurable W := Measurable.tsum hW_term
  have hW_lt_top : ∫⁻ x, W x ∂μPl ≠ ⊤ := by
    change ∫⁻ x, ∑' n : ℕ,
      ENNReal.ofReal ((2 : ℝ) ^ n) * fiberEnergyA0Sub μ D P (k (n + 1)) (k n) x.1 ∂μPl ≠ ⊤
    rw [lintegral_tsum fun n ↦ (hW_term n).aemeasurable]
    refine ne_of_lt <| calc
      ∑' n : ℕ, ∫⁻ x, ENNReal.ofReal ((2 : ℝ) ^ n) *
            fiberEnergyA0Sub μ D P (k (n + 1)) (k n) x.1 ∂μPl
        = ∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ n) *
            ENNReal.ofReal (∫ g : G, ‖P.A0 (k (n + 1)) g - P.A0 (k n) g‖ ^ 2 ∂μ) := by
          congr 1; ext n
          have hmf : Measurable (fun x : PlancherelSpec μ D P ↦
              fiberEnergyA0Sub μ D P (k (n + 1)) (k n) x.1) :=
            (measurable_fiberEnergyA0Sub μ D P _ _).comp measurable_subtype_coe
          rw [lintegral_const_mul _ hmf, lintegral_fiberEnergyA0Sub μ D P huni]
      _ ≤ ∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ n) * ENNReal.ofReal (4 * (1 / 4 : ℝ) ^ n) :=
          tsum_le_tsum fun n ↦ by gcongr; exact hΔ_L2 n
      _ = ∑' n : ℕ, ENNReal.ofReal (4 * (1 / 2 : ℝ) ^ n) := by
          congr 1; ext n
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have h2 : (2 : ℝ) ^ n * (1 / 4 : ℝ) ^ n = (1 / 2 : ℝ) ^ n := by
            rw [← mul_pow]; norm_num
          linarith
      _ = ENNReal.ofReal (∑' n : ℕ, 4 * (1 / 2 : ℝ) ^ n) := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
            (summable_geometric_two.mul_left 4)]
      _ < ⊤ := ENNReal.ofReal_lt_top
  let E0 : PlancherelSpec μ D P → ℝ≥0∞ := fun x ↦ fiberEnergyA0 μ D P (k 0) x.1
  have hE0_meas : Measurable E0 :=
    (measurable_fiberEnergyA0 μ D P (k 0)).comp measurable_subtype_coe
  have hE0_lt_top : ∫⁻ x, E0 x ∂μPl ≠ ⊤ := by
    rw [lintegral_fiberEnergyA0 μ D P huni (k 0)]
    exact ENNReal.ofReal_ne_top
  have hW_int : Integrable (fun x ↦ (W x).toReal) μPl :=
    integrable_toReal_of_lintegral_ne_top hW_meas.aemeasurable hW_lt_top
  have hE0_int : Integrable (fun x ↦ (E0 x).toReal) μPl :=
    integrable_toReal_of_lintegral_ne_top hE0_meas.aemeasurable hE0_lt_top
  let dom : PlancherelSpec μ D P → ℝ := fun x ↦ 2 * (E0 x).toReal + 4 * (W x).toReal
  have hdom_int : Integrable dom μPl := (hE0_int.const_mul 2).add (hW_int.const_mul 4)
  have hgood_ae : ∀ᵐ x ∂μPl, E0 x < ⊤ ∧ W x < ⊤ :=
    (ae_lt_top hE0_meas hE0_lt_top).and (ae_lt_top hW_meas hW_lt_top)
  have hEn_A0 : ∀ (x : PlancherelSpec μ D P) (j : ℕ),
      (intOp x (P.A0 j)).hilbertSchmidtEnergy (liftedFiberBasis.{v} x.1.1) =
        fiberEnergyA0 μ D P j x.1 := fun x j ↦ energy_integratedOp_A0.{u, v} μ D P x j
  have hEn_Sub : ∀ (x : PlancherelSpec μ D P) (j₁ j₂ : ℕ),
      (intOp x (P.A0 j₁ - P.A0 j₂)).hilbertSchmidtEnergy (liftedFiberBasis.{v} x.1.1) =
        fiberEnergyA0Sub μ D P j₁ j₂ x.1 := fun x j₁ j₂ ↦
    energy_integratedOp_A0Sub.{u, v} μ D P x j₁ j₂
  have hpt_conv : ∀ x : PlancherelSpec μ D P, E0 x < ⊤ → W x < ⊤ →
      (intOp x f).IsHilbertSchmidt ∧
      Tendsto (fun m ↦ (intOp x (P.A0 (k m))).hilbertSchmidtNorm ^ 2) atTop
        (𝓝 ((intOp x f).hilbertSchmidtNorm ^ 2)) ∧
      (∀ m : ℕ, (intOp x (P.A0 (k m))).hilbertSchmidtNorm ^ 2 ≤ dom x) := by
    intro x hE0x hWx
    have hE0' : (intOp x (P.A0 (k 0))).hilbertSchmidtEnergy (liftedFiberBasis.{v} x.1.1) < ⊤ := by
      rwa [hEn_A0 x (k 0)]
    have hW_eq : (∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ n) *
        (intOp x (P.A0 (k (n + 1)) - P.A0 (k n))).hilbertSchmidtEnergy
          (liftedFiberBasis.{v} x.1.1)) = W x := by
      refine tsum_congr fun n ↦ ?_
      rw [hEn_Sub x (k (n + 1)) (k n)]
    have hW' : (∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ n) *
        (intOp x (P.A0 (k (n + 1)) - P.A0 (k n))).hilbertSchmidtEnergy
          (liftedFiberBasis.{v} x.1.1)) < ⊤ := by
      rwa [hW_eq]
    have hres := hs_tendsto_of_weighted_sum μ (liftedFiberBasis.{v} x.1.1) (intOp x)
      (fun φ ↦ ContRepresentation.norm_integratedOp_le _ _ μ φ) f (fun n ↦ P.A0 (k n))
      hkL1 hE0' hW'
    refine ⟨hres.1, hres.2.1, fun m ↦ ?_⟩
    have hm := hres.2.2 m
    rwa [hEn_A0 x (k 0), hW_eq] at hm
  have hmeas_km : ∀ m : ℕ, AEStronglyMeasurable
      (fun x : PlancherelSpec μ D P ↦ (intOp x (P.A0 (k m))).hilbertSchmidtNorm ^ 2) μPl := by
    intro m
    have heq : (fun x : PlancherelSpec μ D P ↦ (intOp x (P.A0 (k m))).hilbertSchmidtNorm ^ 2) =
        fun x ↦ (fiberEnergyA0 μ D P (k m) x.1).toReal := by
      funext x
      rw [ContinuousLinearMap.sq_hilbertSchmidtNorm _ (liftedFiberBasis.{v} x.1.1),
        hEn_A0 x (k m)]
    rw [heq]
    exact ((measurable_fiberEnergyA0 μ D P (k m)).comp measurable_subtype_coe).ennreal_toReal
      |>.aestronglyMeasurable
  have hae_hs : ∀ᵐ x ∂μPl, (intOp x f).IsHilbertSchmidt := by
    filter_upwards [hgood_ae] with x hx
    exact (hpt_conv x hx.1 hx.2).1
  have hae_lim : ∀ᵐ x ∂μPl, Tendsto
      (fun m ↦ (intOp x (P.A0 (k m))).hilbertSchmidtNorm ^ 2) atTop
      (𝓝 ((intOp x f).hilbertSchmidtNorm ^ 2)) := by
    filter_upwards [hgood_ae] with x hx
    exact (hpt_conv x hx.1 hx.2).2.1
  have hae_bound : ∀ m : ℕ, ∀ᵐ x ∂μPl,
      ‖(intOp x (P.A0 (k m))).hilbertSchmidtNorm ^ 2‖ ≤ dom x := by
    intro m
    filter_upwards [hgood_ae] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (hpt_conv x hx.1 hx.2).2.2 m
  have hf_meas : AEStronglyMeasurable
      (fun x : PlancherelSpec μ D P ↦ (intOp x f).hilbertSchmidtNorm ^ 2) μPl :=
    aestronglyMeasurable_of_tendsto_ae atTop hmeas_km hae_lim
  have hf_bound : ∀ᵐ x ∂μPl, ‖(intOp x f).hilbertSchmidtNorm ^ 2‖ ≤ dom x := by
    filter_upwards [hgood_ae] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact le_of_tendsto (hpt_conv x hx.1 hx.2).2.1 (.of_forall (hpt_conv x hx.1 hx.2).2.2)
  have hf_int : Integrable
      (fun x : PlancherelSpec μ D P ↦ (intOp x f).hilbertSchmidtNorm ^ 2) μPl :=
    hdom_int.mono' hf_meas hf_bound
  have hdct := tendsto_integral_of_dominated_convergence dom hmeas_km hdom_int hae_bound hae_lim
  have hkm_eq : ∀ m : ℕ,
      (∫ x : PlancherelSpec μ D P, (intOp x (P.A0 (k m))).hilbertSchmidtNorm ^ 2 ∂μPl) =
        ∫ g : G, ‖P.A0 (k m) g‖ ^ 2 ∂μ := by
    intro m
    have hlint : ∫⁻ x : PlancherelSpec μ D P, fiberEnergyA0 μ D P (k m) x.1 ∂μPl =
        ENNReal.ofReal (∫ g : G, ‖P.A0 (k m) g‖ ^ 2 ∂μ) :=
      lintegral_fiberEnergyA0 μ D P huni (k m)
    have hreal : (∫ x : PlancherelSpec μ D P, (fiberEnergyA0 μ D P (k m) x.1).toReal ∂μPl) =
        (∫⁻ x : PlancherelSpec μ D P, fiberEnergyA0 μ D P (k m) x.1 ∂μPl).toReal :=
      integral_toReal ((measurable_fiberEnergyA0 μ D P (k m)).comp
        measurable_subtype_coe).aemeasurable
        (ae_lt_top ((measurable_fiberEnergyA0 μ D P (k m)).comp measurable_subtype_coe)
          (by rw [hlint]; exact ENNReal.ofReal_ne_top))
    have hfun : (fun x : PlancherelSpec μ D P ↦ (intOp x (P.A0 (k m))).hilbertSchmidtNorm ^ 2) =
        fun x ↦ (fiberEnergyA0 μ D P (k m) x.1).toReal := by
      funext x
      rw [ContinuousLinearMap.sq_hilbertSchmidtNorm _ (liftedFiberBasis.{v} x.1.1),
        hEn_A0 x (k m)]
    rw [hfun, hreal, hlint, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]
  have hlhs_lim : Tendsto (fun m ↦ ∫ g : G, ‖P.A0 (k m) g‖ ^ 2 ∂μ) atTop
      (𝓝 (∫ g : G, ‖f g‖ ^ 2 ∂μ)) := by
    have hvec : Tendsto (fun m ↦ ccToL2 μ (P.A0 (k m))) atTop (𝓝 (ccToL2 μ f)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hsq : Tendsto (fun m ↦ ‖ccToL2 μ (P.A0 (k m)) - ccToL2 μ f‖ ^ 2) atTop (𝓝 0) := by
        refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun m ↦ ?_)
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num : (1 / 4 : ℝ) < 1))
        rw [← map_sub, norm_ccToL2_sq]
        exact (hkL2 m).le
      simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt
    have hnorm2 := (hvec.norm).pow 2
    simpa only [norm_ccToL2_sq] using hnorm2
  simp_rw [hkm_eq] at hdct
  exact ⟨hae_hs, hf_int, tendsto_nhds_unique hlhs_lim hdct⟩

/-- The constructed Plancherel dual realization `(PlancherelSpec, plancherelMeasure,
plancherelFundSeq, plancherelRep)` satisfies `IsPlancherelDual`. -/
theorem isPlancherelDual_plancherel (huni : MeasureTheory.IsUnimodularGroup G) :
    IsPlancherelDual μ (plancherelMeasure μ D P)
      (plancherelFundSeq.{u, v} μ D P) (plancherelRep.{u, v} μ D P) := by
  refine ⟨huni, sigmaFinite_plancherelMeasure μ D P huni,
    isFundamentalMeasurableSeq_fiberFundSeq_comp.{u, v} μ D P (toGoodSpec μ D P)
      (measurable_toGoodSpec μ D P),
    fun g ↦ isBoundedMeasurableOpField_liftedFiberRep_comp.{u, v} μ D P (toGoodSpec μ D P)
      (measurable_toGoodSpec μ D P) (plancherelMeasure μ D P) g, ?_⟩
  refine ⟨fun x ↦ ⟨isStronglyContinuous_liftedFiberRep.{u, v} μ D P (toGoodSpec μ D P x),
      isIrreducibleUnitary_liftedFiberRep.{u, v} μ D P (toGoodSpec μ D P x)⟩,
    fun x₁ x₂ hne ↦ not_isUnitarilyEquiv_liftedFiberRep.{u, v} μ D P
      (fun h ↦ hne (toGoodSpec_injective μ D P h)),
    fun f _ ↦ plancherel_identity_cc.{u, v} μ D P huni f⟩

end PlancherelIdentity

/-! ### Part 5: Assembly of the Dixmier–Segal Type I Plancherel theorem -/

section MainTheorem

/-- Pure-proof under standard Lean axioms of the Dixmier–Segal Type I abstract Plancherel theorem.
-/
theorem dixmier_segal_exists_isPlancherelDual_proof
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure]
    (huni : MeasureTheory.IsUnimodularGroup G) (htypeI : IsTypeIGroup G) :
    ∃ (X : Type u) (_ : MeasurableSpace X) (_ : StandardBorelSpace X) (μPl : Measure X)
      (H : X → Type v) (_ : ∀ x, NormedAddCommGroup (H x)) (_ : ∀ x, InnerProductSpace ℂ (H x))
      (_ : ∀ x, CompleteSpace (H x)) (e : ℕ → ∀ x : X, H x)
      (π : ∀ x : X, ContRepresentation ℂ G (H x)),
      IsPlancherelDual μ μPl e π := by
  have _ : μ.IsMulRightInvariant := isMulRightInvariant_of_unimodular μ huni
  have _ : μ.IsInvInvariant := isInvInvariant_of_unimodular μ huni
  have _ : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have _ : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  have _ : SecondCountableTopology (Lp ℂ 2 μ) := secondCountableTopology_Lp μ 2
  have hTypeI_L : (leftRegularVNA μ).IsTypeI :=
    htypeI (Lp ℂ 2 μ) (leftRegularRep μ) (isUnitary_leftRegularRep μ)
      (isStronglyContinuous_leftRegularRep μ)
  obtain ⟨D⟩ := exists_typeIDecomp (leftRegularVNA μ) hTypeI_L
  obtain ⟨P⟩ := exists_plancherelFrame μ huni D
  exact ⟨PlancherelSpec μ D P, inferInstance, inferInstance, plancherelMeasure μ D P,
    fun x ↦ LiftedFiber.{v} x.1.1, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    fun _ ↦ inferInstance, plancherelFundSeq.{u, v} μ D P, plancherelRep.{u, v} μ D P,
    isPlancherelDual_plancherel.{u, v} μ D P huni⟩

end MainTheorem

end Plancherel

end TopologicalGroup
