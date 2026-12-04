module

public import PaperLib.Topology.LocallyCompactGroupLie.Plancherel.FiberRep
public import PaperLib.Topology.LocallyCompactGroupLie.Plancherel.Basic

/-!
# Hilbert–Schmidt Fiber Field and Plancherel Scale Factor

This module constructs the measurable Hilbert–Schmidt operator field `hsOp μ D P d k ω`
disintegrating the compactly supported test functions `P.A0 k` on the center spectrum, establishes
the almost-everywhere bimodule intertwining relation with `fiberOp`, and proves exact
proportionality `hsOp d k ω = scaleCoef d ω • fiberOp (leftConvOp (P.A0 k)) ω` on the full-measure
standard Borel space `PlancherelSpec μ D P`.
-/

@[expose] public section

open MeasureTheory Filter Topology ComplexConjugate
open scoped ENNReal NNReal InnerProductSpace CompactlySupported

namespace TopologicalGroup

namespace Plancherel

universe u v

/-! ### Part 1: Hilbert–Schmidt operator field on the center spectrum -/

section HilbertSchmidtField

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] [μ.IsInvInvariant]
  (D : TypeIDecomp (leftRegularVNA μ)) (P : PlancherelFrame μ D)

private lemma lintegral_ofReal_norm_sq_Lp {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (φ : Lp ℂ 2 ν) :
    ∫⁻ x, ENNReal.ofReal (‖φ x‖ ^ 2) ∂ν = ENNReal.ofReal (‖φ‖ ^ 2) := by
  have hlt : eLpNorm (φ : α → ℂ) 2 ν ≠ ⊤ := (Lp.eLpNorm_lt_top φ).ne
  rw [Lp.norm_def, ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hlt,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable φ)]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- Measurable matrix-entry representative of `specIso μ D P d (star (biIso d i j) (ccToL2 (A0 k)))`
on `CenterSpec μ D P d`. -/
noncomputable def fEntry (d : Option ℕ) (k : ℕ) (i j : DimIdx d) :
    CenterSpec μ D P d → ℂ :=
  let φ := specIso μ D P d
    ⟨star (biIso μ D d i j) (ccToL2 μ (P.A0 k)),
      star_biIso_apply_mem_cornerSpace μ D d i j (ccToL2 μ (P.A0 k))⟩
  (Lp.aestronglyMeasurable φ).mk φ

lemma measurable_fEntry (d : Option ℕ) (k : ℕ) (i j : DimIdx d) :
    Measurable (fEntry μ D P d k i j) :=
  (Lp.aestronglyMeasurable _).stronglyMeasurable_mk.measurable

lemma ae_eq_fEntry (d : Option ℕ) (k : ℕ) (i j : DimIdx d) :
    (specIso μ D P d ⟨star (biIso μ D d i j) (ccToL2 μ (P.A0 k)),
      star_biIso_apply_mem_cornerSpace μ D d i j (ccToL2 μ (P.A0 k))⟩ :
      CenterSpec μ D P d → ℂ) =ᵐ[specMeasure μ D P d] fEntry μ D P d k i j :=
  (Lp.aestronglyMeasurable _).ae_eq_mk

lemma lintegral_fEntry_sq (d : Option ℕ) (k : ℕ) (i j : DimIdx d) :
    ∫⁻ ω, ENNReal.ofReal (‖fEntry μ D P d k i j ω‖ ^ 2) ∂(specMeasure μ D P d) =
      ENNReal.ofReal (‖star (biIso μ D d i j) (ccToL2 μ (P.A0 k))‖ ^ 2) := by
  let ξ : cornerSpace μ D d := ⟨star (biIso μ D d i j) (ccToL2 μ (P.A0 k)),
    star_biIso_apply_mem_cornerSpace μ D d i j (ccToL2 μ (P.A0 k))⟩
  have hcongr : (fun ω ↦ ENNReal.ofReal (‖fEntry μ D P d k i j ω‖ ^ 2)) =ᵐ[specMeasure μ D P d]
      fun ω ↦ ENNReal.ofReal (‖(specIso μ D P d ξ : CenterSpec μ D P d → ℂ) ω‖ ^ 2) := by
    filter_upwards [ae_eq_fEntry μ D P d k i j] with ω hω
    rw [hω]
  rw [lintegral_congr_ae hcongr, lintegral_ofReal_norm_sq_Lp, (specIso μ D P d).norm_map]
  rfl

lemma lintegral_fEntry_sub_sq (d : Option ℕ) (k₁ k₂ : ℕ) (i j : DimIdx d) :
    ∫⁻ ω, ENNReal.ofReal (‖fEntry μ D P d k₁ i j ω - fEntry μ D P d k₂ i j ω‖ ^ 2)
        ∂(specMeasure μ D P d) =
      ENNReal.ofReal (‖star (biIso μ D d i j) (ccToL2 μ (P.A0 k₁ - P.A0 k₂))‖ ^ 2) := by
  let ξ₁ : cornerSpace μ D d := ⟨star (biIso μ D d i j) (ccToL2 μ (P.A0 k₁)),
    star_biIso_apply_mem_cornerSpace μ D d i j (ccToL2 μ (P.A0 k₁))⟩
  let ξ₂ : cornerSpace μ D d := ⟨star (biIso μ D d i j) (ccToL2 μ (P.A0 k₂)),
    star_biIso_apply_mem_cornerSpace μ D d i j (ccToL2 μ (P.A0 k₂))⟩
  have hsub_vec : (ξ₁ - ξ₂ : cornerSpace μ D d).1 =
      star (biIso μ D d i j) (ccToL2 μ (P.A0 k₁ - P.A0 k₂)) := by
    change star (biIso μ D d i j) (ccToL2 μ (P.A0 k₁)) -
      star (biIso μ D d i j) (ccToL2 μ (P.A0 k₂)) = _
    rw [map_sub, map_sub]
  have hcongr : (fun ω ↦ ENNReal.ofReal (‖fEntry μ D P d k₁ i j ω - fEntry μ D P d k₂ i j ω‖ ^ 2))
      =ᵐ[specMeasure μ D P d]
      fun ω ↦ ENNReal.ofReal (‖(specIso μ D P d (ξ₁ - ξ₂) : CenterSpec μ D P d → ℂ) ω‖ ^ 2) := by
    have hmap : specIso μ D P d (ξ₁ - ξ₂) = specIso μ D P d ξ₁ - specIso μ D P d ξ₂ :=
      map_sub (specIso μ D P d) ξ₁ ξ₂
    rw [hmap]
    filter_upwards [Lp.coeFn_sub (specIso μ D P d ξ₁) (specIso μ D P d ξ₂),
      ae_eq_fEntry μ D P d k₁ i j, ae_eq_fEntry μ D P d k₂ i j] with ω hsub h₁ h₂
    simp only [Pi.sub_apply] at hsub
    rw [hsub, h₁, h₂]
  rw [lintegral_congr_ae hcongr, lintegral_ofReal_norm_sq_Lp, (specIso μ D P d).norm_map]
  exact congrArg (fun v : Lp ℂ 2 μ ↦ ENNReal.ofReal (‖v‖ ^ 2)) hsub_vec

/-- Borel set of spectral points `ω` where the matrix `(fEntry d k i j ω)` is square-summable. -/
def hsSummableSet (d : Option ℕ) (k : ℕ) : Set (CenterSpec μ D P d) :=
  {ω | (∑' p : DimIdx d × DimIdx d, ENNReal.ofReal (‖fEntry μ D P d k p.1 p.2 ω‖ ^ 2)) < ⊤}

lemma measurableSet_hsSummableSet (d : Option ℕ) (k : ℕ) :
    MeasurableSet (hsSummableSet μ D P d k) := by
  have hmeas : Measurable (fun ω : CenterSpec μ D P d ↦
      ∑' p : DimIdx d × DimIdx d, ENNReal.ofReal (‖fEntry μ D P d k p.1 p.2 ω‖ ^ 2)) :=
    Measurable.tsum fun p ↦
      (ENNReal.continuous_ofReal.comp
        ((continuous_norm.pow 2).comp continuous_id)).measurable.comp
        (measurable_fEntry μ D P d k p.1 p.2)
  exact measurableSet_lt hmeas measurable_const

lemma lintegral_tsum_fEntry_sq (huni : MeasureTheory.IsUnimodularGroup G) (d : Option ℕ) (k : ℕ) :
    ∫⁻ ω, (∑' p : DimIdx d × DimIdx d, ENNReal.ofReal (‖fEntry μ D P d k p.1 p.2 ω‖ ^ 2))
        ∂(specMeasure μ D P d) =
      ENNReal.ofReal (‖D.z d (ccToL2 μ (P.A0 k))‖ ^ 2) := by
  have hmeas : ∀ p : DimIdx d × DimIdx d,
      Measurable (fun ω ↦ ENNReal.ofReal (‖fEntry μ D P d k p.1 p.2 ω‖ ^ 2)) := fun p ↦
    (ENNReal.continuous_ofReal.comp (continuous_norm.pow 2)).measurable.comp
      (measurable_fEntry μ D P d k p.1 p.2)
  rw [lintegral_tsum fun p ↦ (hmeas p).aemeasurable]
  simp_rw [lintegral_fEntry_sq μ D P d k]
  have hhas := hasSum_norm_sq_star_biIso μ D huni d (ccToL2 μ (P.A0 k))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hhas.summable, hhas.tsum_eq]

lemma lintegral_tsum_fEntry_sub_sq (huni : MeasureTheory.IsUnimodularGroup G) (d : Option ℕ)
    (k₁ k₂ : ℕ) :
    ∫⁻ ω, (∑' p : DimIdx d × DimIdx d,
        ENNReal.ofReal (‖fEntry μ D P d k₁ p.1 p.2 ω - fEntry μ D P d k₂ p.1 p.2 ω‖ ^ 2))
        ∂(specMeasure μ D P d) =
      ENNReal.ofReal (‖D.z d (ccToL2 μ (P.A0 k₁ - P.A0 k₂))‖ ^ 2) := by
  have hmeas : ∀ p : DimIdx d × DimIdx d,
      Measurable (fun ω ↦
        ENNReal.ofReal (‖fEntry μ D P d k₁ p.1 p.2 ω - fEntry μ D P d k₂ p.1 p.2 ω‖ ^ 2)) :=
    fun p ↦ (ENNReal.continuous_ofReal.comp (continuous_norm.pow 2)).measurable.comp
      ((measurable_fEntry μ D P d k₁ p.1 p.2).sub (measurable_fEntry μ D P d k₂ p.1 p.2))
  rw [lintegral_tsum fun p ↦ (hmeas p).aemeasurable]
  simp_rw [lintegral_fEntry_sub_sq μ D P d k₁ k₂]
  have hhas := hasSum_norm_sq_star_biIso μ D huni d (ccToL2 μ (P.A0 k₁ - P.A0 k₂))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hhas.summable, hhas.tsum_eq]

lemma ae_mem_hsSummableSet (huni : MeasureTheory.IsUnimodularGroup G) (d : Option ℕ) (k : ℕ) :
    ∀ᵐ ω ∂(specMeasure μ D P d), ω ∈ hsSummableSet μ D P d k := by
  have hmeas : Measurable (fun ω : CenterSpec μ D P d ↦
      ∑' p : DimIdx d × DimIdx d, ENNReal.ofReal (‖fEntry μ D P d k p.1 p.2 ω‖ ^ 2)) :=
    Measurable.tsum fun p ↦
      (ENNReal.continuous_ofReal.comp (continuous_norm.pow 2)).measurable.comp
        (measurable_fEntry μ D P d k p.1 p.2)
  have hne : ∫⁻ ω, (∑' p : DimIdx d × DimIdx d, ENNReal.ofReal (‖fEntry μ D P d k p.1 p.2 ω‖ ^ 2))
      ∂(specMeasure μ D P d) ≠ ⊤ := by
    rw [lintegral_tsum_fEntry_sq μ D P huni d k]
    exact ENNReal.ofReal_ne_top
  exact ae_lt_top hmeas hne

lemma isMatrixBounded_fEntry (d : Option ℕ) (k : ℕ) {ω : CenterSpec μ D P d}
    (hω : ω ∈ hsSummableSet μ D P d k) :
    IsMatrixBounded d (fun i j ↦ fEntry μ D P d k i j ω)
      √((∑' p : DimIdx d × DimIdx d,
        ENNReal.ofReal (‖fEntry μ D P d k p.1 p.2 ω‖ ^ 2)).toReal) := by
  have hsum : Summable (fun p : DimIdx d × DimIdx d ↦ ‖fEntry μ D P d k p.1 p.2 ω‖ ^ 2) := by
    have hs := ENNReal.summable_toReal hω.ne
    simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using hs
  have htsum_eq : ∑' p : DimIdx d × DimIdx d, ‖fEntry μ D P d k p.1 p.2 ω‖ ^ 2 =
      (∑' p : DimIdx d × DimIdx d, ENNReal.ofReal (‖fEntry μ D P d k p.1 p.2 ω‖ ^ 2)).toReal := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum,
      ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ sq_nonneg _)]
  intro s c
  rw [Real.sq_sqrt ENNReal.toReal_nonneg, ← htsum_eq]
  have hrow : ∀ i ∈ s,
      ‖∑ j ∈ s, fEntry μ D P d k i j ω * c j‖ ^ 2 ≤
        (∑ j ∈ s, ‖fEntry μ D P d k i j ω‖ ^ 2) * (∑ j ∈ s, ‖c j‖ ^ 2) := by
    intro i _
    have htri : ‖∑ j ∈ s, fEntry μ D P d k i j ω * c j‖ ≤
        ∑ j ∈ s, ‖fEntry μ D P d k i j ω‖ * ‖c j‖ := by
      refine (norm_sum_le s _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [norm_mul]
    have hsq : ‖∑ j ∈ s, fEntry μ D P d k i j ω * c j‖ ^ 2 ≤
        (∑ j ∈ s, ‖fEntry μ D P d k i j ω‖ * ‖c j‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    exact hsq.trans (Finset.sum_mul_sq_le_sq_mul_sq s
      (fun j ↦ ‖fEntry μ D P d k i j ω‖) (fun j ↦ ‖c j‖))
  calc ∑ i ∈ s, ‖∑ j ∈ s, fEntry μ D P d k i j ω * c j‖ ^ 2
      ≤ ∑ i ∈ s, (∑ j ∈ s, ‖fEntry μ D P d k i j ω‖ ^ 2) * (∑ j ∈ s, ‖c j‖ ^ 2) :=
        Finset.sum_le_sum hrow
    _ = (∑ i ∈ s, ∑ j ∈ s, ‖fEntry μ D P d k i j ω‖ ^ 2) * (∑ j ∈ s, ‖c j‖ ^ 2) := by
        rw [← Finset.sum_mul]
    _ = (∑ p ∈ s ×ˢ s, ‖fEntry μ D P d k p.1 p.2 ω‖ ^ 2) * (∑ j ∈ s, ‖c j‖ ^ 2) := by
        rw [Finset.sum_product]
    _ ≤ (∑' p : DimIdx d × DimIdx d, ‖fEntry μ D P d k p.1 p.2 ω‖ ^ 2) * (∑ j ∈ s, ‖c j‖ ^ 2) := by
        gcongr
        exact hsum.sum_le_tsum (s ×ˢ s) (fun _ _ ↦ sq_nonneg _)

/-- Hilbert–Schmidt operator on `FiberSpace d` reconstructed from the matrix entries `fEntry`
on `hsSummableSet μ D P d k`, and `0` outside. -/
noncomputable def hsOp (d : Option ℕ) (k : ℕ) (ω : CenterSpec μ D P d) :
    FiberSpace d →L[ℂ] FiberSpace d := by
  classical
  exact if h : ω ∈ hsSummableSet μ D P d k then
    matrixOp d (fun i j ↦ fEntry μ D P d k i j ω)
      √((∑' p : DimIdx d × DimIdx d, ENNReal.ofReal (‖fEntry μ D P d k p.1 p.2 ω‖ ^ 2)).toReal)
      (Real.sqrt_nonneg _) (isMatrixBounded_fEntry μ D P d k h)
  else 0

lemma hsOp_entry_of_mem (d : Option ℕ) (k : ℕ) {ω : CenterSpec μ D P d}
    (hω : ω ∈ hsSummableSet μ D P d k) (i j : DimIdx d) :
    ⟪fiberVec d i, hsOp μ D P d k ω (fiberVec d j)⟫_ℂ = fEntry μ D P d k i j ω := by
  unfold hsOp
  simp only [hω, ↓reduceDIte]
  exact matrixOp_entry d _ _ (Real.sqrt_nonneg _) (isMatrixBounded_fEntry μ D P d k hω) i j

lemma hilbertSchmidtEnergy_hsOp (d : Option ℕ) (k : ℕ) {ω : CenterSpec μ D P d}
    (hω : ω ∈ hsSummableSet μ D P d k) :
    (hsOp μ D P d k ω).hilbertSchmidtEnergy (fiberBasis d) =
      ∑' p : DimIdx d × DimIdx d, ENNReal.ofReal (‖fEntry μ D P d k p.1 p.2 ω‖ ^ 2) := by
  rw [ContinuousLinearMap.hilbertSchmidtEnergy_eq_tsum_tsum _ (fiberBasis d) (fiberBasis d),
    tsum_prod', _root_.tsum_comm]
  refine tsum_congr fun j ↦ tsum_congr fun i ↦ ?_
  rw [fiberBasis_apply, fiberBasis_apply, hsOp_entry_of_mem μ D P d k hω j i,
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

lemma hilbertSchmidtEnergy_hsOp_sub (d : Option ℕ) (k₁ k₂ : ℕ) {ω : CenterSpec μ D P d}
    (hω₁ : ω ∈ hsSummableSet μ D P d k₁) (hω₂ : ω ∈ hsSummableSet μ D P d k₂) :
    (hsOp μ D P d k₁ ω - hsOp μ D P d k₂ ω).hilbertSchmidtEnergy (fiberBasis d) =
      ∑' p : DimIdx d × DimIdx d,
        ENNReal.ofReal (‖fEntry μ D P d k₁ p.1 p.2 ω - fEntry μ D P d k₂ p.1 p.2 ω‖ ^ 2) := by
  rw [ContinuousLinearMap.hilbertSchmidtEnergy_eq_tsum_tsum _ (fiberBasis d) (fiberBasis d),
    tsum_prod', _root_.tsum_comm]
  refine tsum_congr fun j ↦ tsum_congr fun i ↦ ?_
  rw [fiberBasis_apply, fiberBasis_apply, sub_apply, inner_sub_right,
    hsOp_entry_of_mem μ D P d k₁ hω₁ j i, hsOp_entry_of_mem μ D P d k₂ hω₂ j i,
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

end HilbertSchmidtField

/-! ### Part 2: Almost-everywhere bimodule intertwining on `CenterSpec` -/

section BimoduleIntertwining

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] [μ.IsInvInvariant]
  (D : TypeIDecomp (leftRegularVNA μ)) (P : PlancherelFrame μ D)

/-- Almost-everywhere bimodule intertwining between `fiberOp` and `hsOp` for all `k₁, k₂ : ℕ`
and `g : P.G0`. -/
lemma ae_hsOp_bimodule_intertwine (huni : MeasureTheory.IsUnimodularGroup G) (d : Option ℕ)
    (k₁ k₂ : ℕ) (g : P.G0) :
    ∀ᵐ ω ∂(specMeasure μ D P d),
      fiberOp μ D P d (leftConvOp μ (P.A0 k₁)) (leftConvOp_mem_opStarAlg μ D P k₁) ω *
        fiberOp μ D P d (leftRegularRep μ (g : G)) (leftRegularRep_mem_opStarAlg μ D P g) ω *
        hsOp μ D P d k₂ ω =
      hsOp μ D P d k₁ ω *
        fiberOp μ D P d (leftRegularRep μ (g : G)) (leftRegularRep_mem_opStarAlg μ D P g) ω *
        fiberOp μ D P d (leftConvOp μ (P.A0 k₂)) (leftConvOp_mem_opStarAlg μ D P k₂) ω := by
  let T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
    leftConvOp μ (P.A0 k₁) * (leftRegularRep μ (g : G) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
  have hT_alg : T ∈ opStarAlg μ D P :=
    (opStarAlg μ D P).mul_mem (leftConvOp_mem_opStarAlg μ D P k₁)
      (leftRegularRep_mem_opStarAlg μ D P g)
  have hT_vna : T ∈ leftRegularVNA μ := opStarAlg_le_leftRegularVNA μ D P hT_alg
  let A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
    leftConvOp μ (MeasureTheory.haarStar (P.A0 k₂)) *
      (leftRegularRep μ (g : G)⁻¹ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
  have hA_vna : A ∈ leftRegularVNA μ :=
    (leftRegularVNA μ).mul_mem (leftConvOp_mem_leftRegularVNA μ _)
      (opStarAlg_le_leftRegularVNA μ D P (leftRegularRep_mem_opStarAlg μ D P g⁻¹))
  have hstarA : star A =
      (leftRegularRep μ (g : G) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) * leftConvOp μ (P.A0 k₂) := by
    simp only [A, star_mul, ContinuousLinearMap.star_eq_adjoint,
      (isUnitary_leftRegularRep μ).adjoint_eq_inv, inv_inv]
    rw [← ContinuousLinearMap.star_eq_adjoint, leftConvOp_haarStar μ (P.A0 k₂), star_star]
  have hstarA_alg : star A ∈ opStarAlg μ D P := by
    rw [hstarA]
    exact (opStarAlg μ D P).mul_mem (leftRegularRep_mem_opStarAlg μ D P g)
      (leftConvOp_mem_opStarAlg μ D P k₂)
  have hconjA : conjJ μ A =
      rightConvOp μ (P.A0 k₂) * (rightRegularRep μ (g : G)⁻¹ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) := by
    simp only [A, conjJ_mul, conjJ_leftRegularRep]
    rfl
  have hvec_eq : T (ccToL2 μ (P.A0 k₂)) = conjJ μ A (ccToL2 μ (P.A0 k₁)) := by
    rw [hconjA]
    exact leftConvOp_leftRegularRep_ccToL2_eq μ huni (P.A0 k₁) (P.A0 k₂) (g : G)
  have hentry : ∀ i j : DimIdx d, ∀ᵐ ω ∂(specMeasure μ D P d),
      ⟪fiberVec d i, (fiberOp μ D P d T hT_alg ω * hsOp μ D P d k₂ ω) (fiberVec d j)⟫_ℂ =
      ⟪fiberVec d i, (hsOp μ D P d k₁ ω * fiberOp μ D P d (star A) hstarA_alg ω) (fiberVec d j)⟫_ℂ
      := by
    intro i j
    let lhsTerm : DimIdx d → cornerSpace μ D d := fun r ↦
      ⟨D.matrixCoord d i r T (star (biIso μ D d r j) (ccToL2 μ (P.A0 k₂))),
        cornerSpace_apply_mem_of_centerAlg μ D P d
          ⟨D.matrixCoord d i r T, matrixCoord_mem_centerAlg μ D P d i r hT_alg⟩
          (star_biIso_apply_mem_cornerSpace μ D d r j _)⟩
    let rhsTerm : DimIdx d → cornerSpace μ D d := fun r ↦
      ⟨D.matrixCoord d r j (star A) (star (biIso μ D d i r) (ccToL2 μ (P.A0 k₁))),
        cornerSpace_apply_mem_of_centerAlg μ D P d
          ⟨D.matrixCoord d r j (star A), matrixCoord_mem_centerAlg μ D P d r j hstarA_alg⟩
          (star_biIso_apply_mem_cornerSpace μ D d i r _)⟩
    let commonLim : cornerSpace μ D d :=
      ⟨star (biIso μ D d i j) (T (ccToL2 μ (P.A0 k₂))),
        star_biIso_apply_mem_cornerSpace μ D d i j _⟩
    have hL_has : HasSum lhsTerm commonLim := by
      have h1 := hasSum_star_biIso_left_mul μ D huni d i j hT_vna (ccToL2 μ (P.A0 k₂))
      rw [HasSum] at h1 ⊢
      refine tendsto_subtype_rng.mpr ?_
      simpa only [Function.comp_def, Submodule.coe_sum] using h1
    have hR_has : HasSum rhsTerm commonLim := by
      have h1 := hasSum_star_biIso_right_mul μ D huni d i j hA_vna (ccToL2 μ (P.A0 k₁))
      rw [← hvec_eq] at h1
      rw [HasSum] at h1 ⊢
      refine tendsto_subtype_rng.mpr ?_
      simpa only [Function.comp_def, Submodule.coe_sum] using h1
    let diffPart : ℕ → Lp ℂ 2 (specMeasure μ D P d) := fun n ↦
      specIso μ D P d (∑ r ∈ dimIdxFinset d n, lhsTerm r - ∑ r ∈ dimIdxFinset d n, rhsTerm r)
    have hdiff0 : Tendsto (fun n ↦ ‖diffPart n‖ ^ 2) atTop (𝓝 0) := by
      have hL_lim : Tendsto (fun n ↦ ∑ r ∈ dimIdxFinset d n, lhsTerm r) atTop (𝓝 commonLim) :=
        hL_has.comp (tendsto_dimIdxFinset d)
      have hR_lim : Tendsto (fun n ↦ ∑ r ∈ dimIdxFinset d n, rhsTerm r) atTop (𝓝 commonLim) :=
        hR_has.comp (tendsto_dimIdxFinset d)
      have hsub : Tendsto (fun n ↦ ∑ r ∈ dimIdxFinset d n, lhsTerm r -
          ∑ r ∈ dimIdxFinset d n, rhsTerm r) atTop (𝓝 0) := by
        simpa only [sub_self] using hL_lim.sub hR_lim
      have hspec : Tendsto diffPart atTop (𝓝 0) := by
        have h0 := ((specIso μ D P d).continuous.tendsto 0).comp hsub
        simpa only [Function.comp_def, map_zero] using h0
      simpa only [norm_zero, zero_pow two_ne_zero] using (hspec.norm).pow 2
    have hex : ∀ m : ℕ, ∃ n : ℕ, m ≤ n ∧ ‖diffPart n‖ ^ 2 < (1 / 2 : ℝ) ^ m := by
      intro m
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hdiff0) ((1 / 2 : ℝ) ^ m) (by positivity)
      refine ⟨max N m, le_max_right N m, ?_⟩
      have h1 := hN (max N m) (le_max_left N m)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h1
      exact h1
    choose ψ hψ_ge hψ using hex
    have hψ_top : Tendsto ψ atTop atTop := tendsto_atTop_mono hψ_ge tendsto_id
    let errFn : ℕ → CenterSpec μ D P d → ℂ := fun m ω ↦
      (∑ r ∈ dimIdxFinset d (ψ m),
        fiberMatrix μ D P d T hT_alg ω i r * fEntry μ D P d k₂ r j ω) -
      (∑ r ∈ dimIdxFinset d (ψ m),
        fEntry μ D P d k₁ i r ω * fiberMatrix μ D P d (star A) hstarA_alg ω r j)
    have herr_meas : ∀ m, Measurable (errFn m) := fun m ↦
      (Finset.measurable_sum _ fun r _ ↦
        (CenterSpec.measurable_apply μ D P _).mul (measurable_fEntry μ D P d k₂ r j)).sub
      (Finset.measurable_sum _ fun r _ ↦
        (measurable_fEntry μ D P d k₁ i r).mul (CenterSpec.measurable_apply μ D P _))
    have hae_diff : ∀ m, (diffPart (ψ m) : CenterSpec μ D P d → ℂ) =ᵐ[specMeasure μ D P d]
        errFn m := by
      intro m
      have hL_term : ∀ r : DimIdx d,
          (specIso μ D P d (lhsTerm r) : CenterSpec μ D P d → ℂ) =ᵐ[specMeasure μ D P d]
            fun ω ↦ fiberMatrix μ D P d T hT_alg ω i r * fEntry μ D P d k₂ r j ω := by
        intro r
        have h1 := specIso_apply_centerAlg μ D P d
          ⟨D.matrixCoord d i r T, matrixCoord_mem_centerAlg μ D P d i r hT_alg⟩
          ⟨star (biIso μ D d r j) (ccToL2 μ (P.A0 k₂)),
            star_biIso_apply_mem_cornerSpace μ D d r j _⟩
        filter_upwards [h1, ae_eq_fEntry μ D P d k₂ r j] with ω hω1 hω2
        rw [hω1, hω2]
        rfl
      have hR_term : ∀ r : DimIdx d,
          (specIso μ D P d (rhsTerm r) : CenterSpec μ D P d → ℂ) =ᵐ[specMeasure μ D P d]
            fun ω ↦ fEntry μ D P d k₁ i r ω *
              fiberMatrix μ D P d (star A) hstarA_alg ω r j := by
        intro r
        have h1 := specIso_apply_centerAlg μ D P d
          ⟨D.matrixCoord d r j (star A), matrixCoord_mem_centerAlg μ D P d r j hstarA_alg⟩
          ⟨star (biIso μ D d i r) (ccToL2 μ (P.A0 k₁)),
            star_biIso_apply_mem_cornerSpace μ D d i r _⟩
        filter_upwards [h1, ae_eq_fEntry μ D P d k₁ i r] with ω hω1 hω2
        rw [hω1, hω2, mul_comm]
        rfl
      have hL_sum : (specIso μ D P d (∑ r ∈ dimIdxFinset d (ψ m), lhsTerm r) :
          CenterSpec μ D P d → ℂ) =ᵐ[specMeasure μ D P d]
          fun ω ↦ ∑ r ∈ dimIdxFinset d (ψ m),
            fiberMatrix μ D P d T hT_alg ω i r * fEntry μ D P d k₂ r j ω := by
        rw [map_sum]
        have hall : ∀ᵐ ω ∂(specMeasure μ D P d), ∀ r ∈ dimIdxFinset d (ψ m),
            (specIso μ D P d (lhsTerm r) : CenterSpec μ D P d → ℂ) ω =
              fiberMatrix μ D P d T hT_alg ω i r * fEntry μ D P d k₂ r j ω :=
          (ae_ball_iff (dimIdxFinset d (ψ m)).countable_toSet).mpr fun r _ ↦ hL_term r
        filter_upwards [Lp.coeFn_finsetSum (dimIdxFinset d (ψ m))
          (fun r ↦ specIso μ D P d (lhsTerm r)), hall] with ω hsum hterm
        rw [hsum, Finset.sum_apply]
        exact Finset.sum_congr rfl fun r hr ↦ hterm r hr
      have hR_sum : (specIso μ D P d (∑ r ∈ dimIdxFinset d (ψ m), rhsTerm r) :
          CenterSpec μ D P d → ℂ) =ᵐ[specMeasure μ D P d]
          fun ω ↦ ∑ r ∈ dimIdxFinset d (ψ m),
            fEntry μ D P d k₁ i r ω * fiberMatrix μ D P d (star A) hstarA_alg ω r j := by
        rw [map_sum]
        have hall : ∀ᵐ ω ∂(specMeasure μ D P d), ∀ r ∈ dimIdxFinset d (ψ m),
            (specIso μ D P d (rhsTerm r) : CenterSpec μ D P d → ℂ) ω =
              fEntry μ D P d k₁ i r ω * fiberMatrix μ D P d (star A) hstarA_alg ω r j :=
          (ae_ball_iff (dimIdxFinset d (ψ m)).countable_toSet).mpr fun r _ ↦ hR_term r
        filter_upwards [Lp.coeFn_finsetSum (dimIdxFinset d (ψ m))
          (fun r ↦ specIso μ D P d (rhsTerm r)), hall] with ω hsum hterm
        rw [hsum, Finset.sum_apply]
        exact Finset.sum_congr rfl fun r hr ↦ hterm r hr
      have hmap : diffPart (ψ m) =
          specIso μ D P d (∑ r ∈ dimIdxFinset d (ψ m), lhsTerm r) -
            specIso μ D P d (∑ r ∈ dimIdxFinset d (ψ m), rhsTerm r) :=
        map_sub (specIso μ D P d) _ _
      rw [hmap]
      filter_upwards [Lp.coeFn_sub (specIso μ D P d (∑ r ∈ dimIdxFinset d (ψ m), lhsTerm r))
        (specIso μ D P d (∑ r ∈ dimIdxFinset d (ψ m), rhsTerm r)), hL_sum, hR_sum]
        with ω hsub hL hR
      simp only [Pi.sub_apply] at hsub
      rw [hsub, hL, hR]
    have hfin_int : ∫⁻ ω, (∑' m : ℕ, ENNReal.ofReal (‖errFn m ω‖ ^ 2))
        ∂(specMeasure μ D P d) ≠ ⊤ := by
      have herr_sq_meas : ∀ m, Measurable (fun ω ↦ ENNReal.ofReal (‖errFn m ω‖ ^ 2)) := fun m ↦
        (ENNReal.continuous_ofReal.comp (continuous_norm.pow 2)).measurable.comp (herr_meas m)
      rw [lintegral_tsum fun m ↦ (herr_sq_meas m).aemeasurable]
      refine ne_of_lt <| calc
        ∑' m : ℕ, ∫⁻ ω, ENNReal.ofReal (‖errFn m ω‖ ^ 2) ∂(specMeasure μ D P d)
          = ∑' m : ℕ, ENNReal.ofReal (‖diffPart (ψ m)‖ ^ 2) := by
            congr 1; ext m
            rw [← lintegral_ofReal_norm_sq_Lp]
            refine lintegral_congr_ae ?_
            filter_upwards [hae_diff m] with ω hω; rw [hω]
        _ ≤ ∑' m : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ m) :=
            tsum_le_tsum fun m ↦ ENNReal.ofReal_le_ofReal (hψ m).le
        _ = ENNReal.ofReal (∑' m : ℕ, (1 / 2 : ℝ) ^ m) := by
            rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) summable_geometric_two]
        _ < ⊤ := ENNReal.ofReal_lt_top
    have hae_fin : ∀ᵐ ω ∂(specMeasure μ D P d),
        ∑' m : ℕ, ENNReal.ofReal (‖errFn m ω‖ ^ 2) < ⊤ :=
      ae_lt_top (Measurable.tsum fun m ↦
        (ENNReal.continuous_ofReal.comp (continuous_norm.pow 2)).measurable.comp (herr_meas m))
        hfin_int
    filter_upwards [ae_mem_boundSet μ D P d T hT_alg,
      ae_mem_boundSet μ D P d (star A) hstarA_alg,
      ae_mem_hsSummableSet μ D P huni d k₁, ae_mem_hsSummableSet μ D P huni d k₂,
      hae_fin] with ω hωT hωA hω1 hω2 hfin
    have hL_parseval : HasSum (fun r : DimIdx d ↦
        fiberMatrix μ D P d T hT_alg ω i r * fEntry μ D P d k₂ r j ω)
        ⟪fiberVec d i, (fiberOp μ D P d T hT_alg ω * hsOp μ D P d k₂ ω) (fiberVec d j)⟫_ℂ := by
      have hp := (fiberBasis d).hasSum_inner_mul_inner
        (star (fiberOp μ D P d T hT_alg ω) (fiberVec d i))
        (hsOp μ D P d k₂ ω (fiberVec d j))
      have hterm : ∀ r : DimIdx d,
          ⟪star (fiberOp μ D P d T hT_alg ω) (fiberVec d i), fiberBasis d r⟫_ℂ *
            ⟪fiberBasis d r, hsOp μ D P d k₂ ω (fiberVec d j)⟫_ℂ =
          fiberMatrix μ D P d T hT_alg ω i r * fEntry μ D P d k₂ r j ω := fun r ↦ by
        rw [fiberBasis_apply, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_left,
          fiberOp_entry_of_mem μ D P d T hT_alg hωT i r,
          hsOp_entry_of_mem μ D P d k₂ hω2 r j]
      have hlim : ⟪star (fiberOp μ D P d T hT_alg ω) (fiberVec d i),
          hsOp μ D P d k₂ ω (fiberVec d j)⟫_ℂ =
          ⟪fiberVec d i, (fiberOp μ D P d T hT_alg ω * hsOp μ D P d k₂ ω) (fiberVec d j)⟫_ℂ := by
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]; rfl
      simpa only [hterm, hlim] using hp
    have hR_parseval : HasSum (fun r : DimIdx d ↦
        fEntry μ D P d k₁ i r ω * fiberMatrix μ D P d (star A) hstarA_alg ω r j)
        ⟪fiberVec d i,
          (hsOp μ D P d k₁ ω * fiberOp μ D P d (star A) hstarA_alg ω) (fiberVec d j)⟫_ℂ := by
      have hp := (fiberBasis d).hasSum_inner_mul_inner
        (star (hsOp μ D P d k₁ ω) (fiberVec d i))
        (fiberOp μ D P d (star A) hstarA_alg ω (fiberVec d j))
      have hterm : ∀ r : DimIdx d,
          ⟪star (hsOp μ D P d k₁ ω) (fiberVec d i), fiberBasis d r⟫_ℂ *
            ⟪fiberBasis d r, fiberOp μ D P d (star A) hstarA_alg ω (fiberVec d j)⟫_ℂ =
          fEntry μ D P d k₁ i r ω * fiberMatrix μ D P d (star A) hstarA_alg ω r j := fun r ↦ by
        rw [fiberBasis_apply, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_left,
          hsOp_entry_of_mem μ D P d k₁ hω1 i r,
          fiberOp_entry_of_mem μ D P d (star A) hstarA_alg hωA r j]
      have hlim : ⟪star (hsOp μ D P d k₁ ω) (fiberVec d i),
          fiberOp μ D P d (star A) hstarA_alg ω (fiberVec d j)⟫_ℂ =
          ⟪fiberVec d i,
            (hsOp μ D P d k₁ ω * fiberOp μ D P d (star A) hstarA_alg ω) (fiberVec d j)⟫_ℂ := by
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]; rfl
      simpa only [hterm, hlim] using hp
    have herr_lim1 : Tendsto (fun m ↦ errFn m ω) atTop
        (𝓝 (⟪fiberVec d i, (fiberOp μ D P d T hT_alg ω * hsOp μ D P d k₂ ω) (fiberVec d j)⟫_ℂ -
          ⟪fiberVec d i,
            (hsOp μ D P d k₁ ω * fiberOp μ D P d (star A) hstarA_alg ω) (fiberVec d j)⟫_ℂ)) :=
      ((hL_parseval.comp (tendsto_dimIdxFinset d)).comp hψ_top).sub
        ((hR_parseval.comp (tendsto_dimIdxFinset d)).comp hψ_top)
    have herr_lim2 : Tendsto (fun m ↦ errFn m ω) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hs : Summable (fun m : ℕ ↦ ‖errFn m ω‖ ^ 2) := by
        simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.summable_toReal hfin.ne
      have hsqrt := hs.tendsto_atTop_zero.sqrt
      simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
    exact sub_eq_zero.mp (tendsto_nhds_unique herr_lim1 herr_lim2)
  have hall : ∀ᵐ ω ∂(specMeasure μ D P d), ∀ i j : DimIdx d,
      ⟪fiberVec d i, (fiberOp μ D P d T hT_alg ω * hsOp μ D P d k₂ ω) (fiberVec d j)⟫_ℂ =
      ⟪fiberVec d i, (hsOp μ D P d k₁ ω * fiberOp μ D P d (star A) hstarA_alg ω) (fiberVec d j)⟫_ℂ
      := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j; exact hentry i j
  have hmulT := ae_fiberOp_mul μ D P d (leftConvOp_mem_opStarAlg μ D P k₁)
    (leftRegularRep_mem_opStarAlg μ D P g)
  have hmulA := ae_fiberOp_mul μ D P d (leftRegularRep_mem_opStarAlg μ D P g)
    (leftConvOp_mem_opStarAlg μ D P k₂)
  filter_upwards [hall, hmulT, hmulA] with ω hω hTω hAω
  have hEq : fiberOp μ D P d T hT_alg ω * hsOp μ D P d k₂ ω =
      hsOp μ D P d k₁ ω * fiberOp μ D P d (star A) hstarA_alg ω :=
    fiberOp_ext_entries d hω
  have hstarA_op : fiberOp μ D P d (star A) hstarA_alg ω =
      fiberOp μ D P d (leftRegularRep μ (g : G)) (leftRegularRep_mem_opStarAlg μ D P g) ω *
        fiberOp μ D P d (leftConvOp μ (P.A0 k₂)) (leftConvOp_mem_opStarAlg μ D P k₂) ω := by
    refine Eq.trans ?_ hAω
    have hcongr : ∀ {X Y : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hX : X ∈ opStarAlg μ D P)
        (hY : Y ∈ opStarAlg μ D P), X = Y →
        fiberOp μ D P d X hX ω = fiberOp μ D P d Y hY ω := fun _ _ h ↦ by subst h; rfl
    exact hcongr hstarA_alg _ hstarA
  rw [hTω, hstarA_op, ← mul_assoc] at hEq
  exact hEq

end BimoduleIntertwining

/-! ### Part 3: Full-measure Plancherel spectrum and exact proportionality `hsOp = scaleCoef • Π` -/

section PlancherelSpaceAndScale

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] [μ.IsInvInvariant]
  (D : TypeIDecomp (leftRegularVNA μ)) (P : PlancherelFrame μ D)

/-- Borel subset of `CenterSpec μ D P d` supporting the bimodule intertwining identity
for `(k₁, k₂, g)`. -/
def intertwineSet (d : Option ℕ) (k₁ k₂ : ℕ) (g : P.G0) : Set (CenterSpec μ D P d) :=
  {ω | ∀ i j : DimIdx d,
    ⟪fiberVec d i,
      (fiberOp μ D P d (leftConvOp μ (P.A0 k₁)) (leftConvOp_mem_opStarAlg μ D P k₁) ω *
        fiberOp μ D P d (leftRegularRep μ (g : G)) (leftRegularRep_mem_opStarAlg μ D P g) ω *
        hsOp μ D P d k₂ ω) (fiberVec d j)⟫_ℂ =
    ⟪fiberVec d i,
      (hsOp μ D P d k₁ ω *
        fiberOp μ D P d (leftRegularRep μ (g : G)) (leftRegularRep_mem_opStarAlg μ D P g) ω *
        fiberOp μ D P d (leftConvOp μ (P.A0 k₂)) (leftConvOp_mem_opStarAlg μ D P k₂) ω)
        (fiberVec d j)⟫_ℂ}

lemma measurable_hsOp_entry (d : Option ℕ) (k : ℕ) (i j : DimIdx d) :
    Measurable (fun ω : CenterSpec μ D P d ↦
      ⟪fiberVec d i, hsOp μ D P d k ω (fiberVec d j)⟫_ℂ) := by
  have heq : (fun ω : CenterSpec μ D P d ↦ ⟪fiberVec d i, hsOp μ D P d k ω (fiberVec d j)⟫_ℂ) =
      Set.indicator (hsSummableSet μ D P d k) (fEntry μ D P d k i j) := by
    funext ω
    by_cases h : ω ∈ hsSummableSet μ D P d k
    · rw [Set.indicator_of_mem h, hsOp_entry_of_mem μ D P d k h i j]
    · rw [Set.indicator_of_notMem h]
      unfold hsOp
      simp only [h, ↓reduceDIte, zero_apply, inner_zero_right]
  rw [heq]
  exact (measurable_fEntry μ D P d k i j).indicator (measurableSet_hsSummableSet μ D P d k)

omit [μ.IsMulRightInvariant] in
private lemma measurable_triple_entry {d : Option ℕ}
    (A B C : CenterSpec μ D P d → FiberSpace d →L[ℂ] FiberSpace d)
    (hA : ∀ i j, Measurable (fun ω ↦ ⟪fiberVec d i, A ω (fiberVec d j)⟫_ℂ))
    (hB : ∀ i j, Measurable (fun ω ↦ ⟪fiberVec d i, B ω (fiberVec d j)⟫_ℂ))
    (hC : ∀ i j, Measurable (fun ω ↦ ⟪fiberVec d i, C ω (fiberVec d j)⟫_ℂ))
    (i j : DimIdx d) :
    Measurable (fun ω ↦ ⟪fiberVec d i, (A ω * B ω * C ω) (fiberVec d j)⟫_ℂ) := by
  have hBC : ∀ r s, Measurable (fun ω ↦ ⟪fiberVec d r, (B ω * C ω) (fiberVec d s)⟫_ℂ) := by
    intro r s
    refine measurable_of_tendsto_metrizable
      (f := fun n ω ↦ ∑ t ∈ dimIdxFinset d n,
        ⟪fiberVec d r, B ω (fiberVec d t)⟫_ℂ * ⟪fiberVec d t, C ω (fiberVec d s)⟫_ℂ)
      (fun n ↦ Finset.measurable_sum _ fun t _ ↦ (hB r t).mul (hC t s)) ?_
    refine tendsto_pi_nhds.mpr fun ω ↦ ?_
    have hp := (fiberBasis d).hasSum_inner_mul_inner
      (star (B ω) (fiberVec d r)) (C ω (fiberVec d s))
    have hterm : ∀ t : DimIdx d,
        ⟪star (B ω) (fiberVec d r), fiberBasis d t⟫_ℂ *
          ⟪fiberBasis d t, C ω (fiberVec d s)⟫_ℂ =
        ⟪fiberVec d r, B ω (fiberVec d t)⟫_ℂ * ⟪fiberVec d t, C ω (fiberVec d s)⟫_ℂ := fun t ↦ by
      rw [fiberBasis_apply, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_left]
    have hlim : ⟪star (B ω) (fiberVec d r), C ω (fiberVec d s)⟫_ℂ =
        ⟪fiberVec d r, (B ω * C ω) (fiberVec d s)⟫_ℂ := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]; rfl
    simpa only [Function.comp_def, hterm, hlim] using hp.comp (tendsto_dimIdxFinset d)
  refine measurable_of_tendsto_metrizable
    (f := fun n ω ↦ ∑ r ∈ dimIdxFinset d n,
      ⟪fiberVec d i, A ω (fiberVec d r)⟫_ℂ * ⟪fiberVec d r, (B ω * C ω) (fiberVec d j)⟫_ℂ)
    (fun n ↦ Finset.measurable_sum _ fun r _ ↦ (hA i r).mul (hBC r j)) ?_
  refine tendsto_pi_nhds.mpr fun ω ↦ ?_
  have hp := (fiberBasis d).hasSum_inner_mul_inner
    (star (A ω) (fiberVec d i)) ((B ω * C ω) (fiberVec d j))
  have hterm : ∀ r : DimIdx d,
      ⟪star (A ω) (fiberVec d i), fiberBasis d r⟫_ℂ *
        ⟪fiberBasis d r, (B ω * C ω) (fiberVec d j)⟫_ℂ =
      ⟪fiberVec d i, A ω (fiberVec d r)⟫_ℂ * ⟪fiberVec d r, (B ω * C ω) (fiberVec d j)⟫_ℂ :=
    fun r ↦ by
      rw [fiberBasis_apply, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_left]
  have hlim : ⟪star (A ω) (fiberVec d i), (B ω * C ω) (fiberVec d j)⟫_ℂ =
      ⟪fiberVec d i, (A ω * B ω * C ω) (fiberVec d j)⟫_ℂ := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left, mul_assoc]
    rfl
  simpa only [Function.comp_def, hterm, hlim] using hp.comp (tendsto_dimIdxFinset d)

lemma measurableSet_intertwineSet (d : Option ℕ) (k₁ k₂ : ℕ) (g : P.G0) :
    MeasurableSet (intertwineSet μ D P d k₁ k₂ g) := by
  have heq : intertwineSet μ D P d k₁ k₂ g =
      ⋂ i : DimIdx d, ⋂ j : DimIdx d,
        {ω | ⟪fiberVec d i,
          (fiberOp μ D P d (leftConvOp μ (P.A0 k₁)) (leftConvOp_mem_opStarAlg μ D P k₁) ω *
            fiberOp μ D P d (leftRegularRep μ (g : G)) (leftRegularRep_mem_opStarAlg μ D P g) ω *
            hsOp μ D P d k₂ ω) (fiberVec d j)⟫_ℂ =
        ⟪fiberVec d i,
          (hsOp μ D P d k₁ ω *
            fiberOp μ D P d (leftRegularRep μ (g : G)) (leftRegularRep_mem_opStarAlg μ D P g) ω *
            fiberOp μ D P d (leftConvOp μ (P.A0 k₂)) (leftConvOp_mem_opStarAlg μ D P k₂) ω)
            (fiberVec d j)⟫_ℂ} := by
    ext ω; simp [intertwineSet]
  rw [heq]
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ measurableSet_eq_fun ?_ ?_
  · exact measurable_triple_entry μ D P
      (fiberOp μ D P d (leftConvOp μ (P.A0 k₁)) (leftConvOp_mem_opStarAlg μ D P k₁))
      (fiberOp μ D P d (leftRegularRep μ (g : G)) (leftRegularRep_mem_opStarAlg μ D P g))
      (hsOp μ D P d k₂)
      (measurable_fiberOp_entry μ D P d _ _) (measurable_fiberOp_entry μ D P d _ _)
      (measurable_hsOp_entry μ D P d k₂) i j
  · exact measurable_triple_entry μ D P
      (hsOp μ D P d k₁)
      (fiberOp μ D P d (leftRegularRep μ (g : G)) (leftRegularRep_mem_opStarAlg μ D P g))
      (fiberOp μ D P d (leftConvOp μ (P.A0 k₂)) (leftConvOp_mem_opStarAlg μ D P k₂))
      (measurable_hsOp_entry μ D P d k₁) (measurable_fiberOp_entry μ D P d _ _)
      (measurable_fiberOp_entry μ D P d _ _) i j

/-- Full-measure Borel fiber subset supporting both irreducible fiber representations and the
Plancherel Hilbert–Schmidt intertwining identities. -/
noncomputable def plancherelFiberSet (d : Option ℕ) : Set (CenterSpec μ D P d) :=
  goodFiberSet μ D P d ∩
    (⋂ k : ℕ, hsSummableSet μ D P d k) ∩
    (⋂ k₁ : ℕ, ⋂ k₂ : ℕ, ⋂ g : P.G0, intertwineSet μ D P d k₁ k₂ g)

lemma measurableSet_plancherelFiberSet (d : Option ℕ) :
    MeasurableSet (plancherelFiberSet μ D P d) := by
  have _ : Countable P.G0 := P.G0_countable
  exact ((measurableSet_goodFiberSet μ D P d).inter
    (MeasurableSet.iInter fun k ↦ measurableSet_hsSummableSet μ D P d k)).inter
    (MeasurableSet.iInter fun k₁ ↦ MeasurableSet.iInter fun k₂ ↦
      MeasurableSet.iInter fun g ↦ measurableSet_intertwineSet μ D P d k₁ k₂ g)

lemma ae_mem_plancherelFiberSet (huni : MeasureTheory.IsUnimodularGroup G) (d : Option ℕ) :
    ∀ᵐ ω ∂(specMeasure μ D P d), ω ∈ plancherelFiberSet μ D P d := by
  have h1 := ae_mem_goodFiberSet μ D P d
  have h2 : ∀ᵐ ω ∂(specMeasure μ D P d), ∀ k : ℕ, ω ∈ hsSummableSet μ D P d k :=
    ae_all_iff.mpr fun k ↦ ae_mem_hsSummableSet μ D P huni d k
  have _ : Countable P.G0 := P.G0_countable
  have h3 : ∀ᵐ ω ∂(specMeasure μ D P d),
      ∀ k₁ k₂ : ℕ, ∀ g : P.G0, ω ∈ intertwineSet μ D P d k₁ k₂ g := by
    rw [ae_all_iff]; intro k₁; rw [ae_all_iff]; intro k₂; rw [ae_all_iff]; intro g
    filter_upwards [ae_hsOp_bimodule_intertwine μ D P huni d k₁ k₂ g] with ω hω
    intro i j; rw [hω]
  filter_upwards [h1, h2, h3] with ω hg hs hi
  refine ⟨⟨hg, Set.mem_iInter.mpr hs⟩, ?_⟩
  exact Set.mem_iInter.mpr fun k₁ ↦ Set.mem_iInter.mpr fun k₂ ↦ Set.mem_iInter.mpr (hi k₁ k₂)

/-- Full-measure Borel Plancherel spectrum inside `TotalSpec μ D P`. -/
def plancherelSpecSet : Set (TotalSpec μ D P) :=
  {x | x.2 ∈ plancherelFiberSet μ D P x.1}

lemma measurableSet_plancherelSpecSet : MeasurableSet (plancherelSpecSet μ D P) := by
  rw [MeasurableSpace.measurableSet_iInf]
  intro d
  exact measurableSet_plancherelFiberSet μ D P d

/-- Standard Borel Plancherel dual space of the Type I locally compact group `G`. -/
abbrev PlancherelSpec : Type u := {x : TotalSpec μ D P // x ∈ plancherelSpecSet μ D P}

instance instStandardBorelSpacePlancherelSpec : StandardBorelSpace (PlancherelSpec μ D P) :=
  (measurableSet_plancherelSpecSet μ D P).standardBorel

/-- Canonical injective measurable embedding `PlancherelSpec μ D P → GoodSpec μ D P`. -/
def toGoodSpec (x : PlancherelSpec μ D P) : GoodSpec μ D P :=
  ⟨x.1, x.2.1.1⟩

@[simp]
lemma toGoodSpec_val (x : PlancherelSpec μ D P) : (toGoodSpec μ D P x).1 = x.1 := rfl

lemma measurable_toGoodSpec : Measurable (toGoodSpec μ D P) :=
  measurable_subtype_coe.subtype_mk

lemma toGoodSpec_injective : Function.Injective (toGoodSpec μ D P) := fun _ _ h ↦
  Subtype.ext (congrArg (fun z : GoodSpec μ D P ↦ z.1) h)

/-- Diagonal matrix entry `⟪e₀, Π(2 * uSub d m, ω) e₀⟫` used to select a nonvanishing pivot. -/
noncomputable def pivotDiag (d : Option ℕ) (m : ℕ) (ω : CenterSpec μ D P d) : ℂ :=
  ⟪fiberVec d (dimIdxZero d),
    fiberOp μ D P d (leftConvOp μ (P.A0 (2 * uSub μ D P d m)))
      (leftConvOp_mem_opStarAlg μ D P (2 * uSub μ D P d m)) ω
      (fiberVec d (dimIdxZero d))⟫_ℂ

omit [μ.IsMulRightInvariant] in
lemma measurable_pivotDiag (d : Option ℕ) (m : ℕ) :
    Measurable (pivotDiag μ D P d m) :=
  measurable_fiberOp_entry μ D P d _ _ (dimIdxZero d) (dimIdxZero d)

/-- Measurable proportionality scalar `c_d(ω) ∈ ℂ` satisfying `hsOp d k ω = c_d(ω) • Π(A0 k, ω)`
for all `k : ℕ` on `plancherelFiberSet μ D P d`. -/
noncomputable def scaleCoef (d : Option ℕ) (ω : CenterSpec μ D P d) : ℂ := by
  classical
  exact if h : ∃ m : ℕ, (1 / 2 : ℝ) < ‖pivotDiag μ D P d m ω‖ then
    fEntry μ D P d (2 * uSub μ D P d (Nat.find h)) (dimIdxZero d) (dimIdxZero d) ω /
      pivotDiag μ D P d (Nat.find h) ω
  else 0

lemma measurable_scaleCoef (d : Option ℕ) :
    Measurable (scaleCoef μ D P d) := by
  classical
  let A : ℕ → Set (CenterSpec μ D P d) := fun m ↦ {ω | (1 / 2 : ℝ) < ‖pivotDiag μ D P d m ω‖}
  have hA : ∀ m, MeasurableSet (A m) := fun m ↦
    measurableSet_lt measurable_const
      (continuous_norm.measurable.comp (measurable_pivotDiag μ D P d m))
  let B : ℕ → Set (CenterSpec μ D P d) := fun m ↦ A m \ ⋃ r < m, A r
  have hB : ∀ m, MeasurableSet (B m) := fun m ↦
    (hA m).diff (MeasurableSet.iUnion fun r ↦ MeasurableSet.iUnion fun _ ↦ hA r)
  let q : ℕ → CenterSpec μ D P d → ℂ := fun m ω ↦
    fEntry μ D P d (2 * uSub μ D P d m) (dimIdxZero d) (dimIdxZero d) ω / pivotDiag μ D P d m ω
  have hq : ∀ m, Measurable (q m) := fun m ↦
    (measurable_fEntry μ D P d _ _ _).div (measurable_pivotDiag μ D P d m)
  intro U hU
  have hpre : scaleCoef μ D P d ⁻¹' U =
      (⋃ m : ℕ, B m ∩ (q m ⁻¹' U)) ∪ (if (0 : ℂ) ∈ U then (⋃ m : ℕ, A m)ᶜ else ∅) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff]
    by_cases hex : ∃ m : ℕ, (1 / 2 : ℝ) < ‖pivotDiag μ D P d m ω‖
    · have hnotC : ω ∉ (⋃ m : ℕ, A m)ᶜ := by
        rw [Set.mem_compl_iff, not_not, Set.mem_iUnion]
        exact hex
      have hright : ¬ ω ∈ (if (0 : ℂ) ∈ U then (⋃ m : ℕ, A m)ᶜ else ∅) := by
        split_ifs
        · exact hnotC
        · exact Set.notMem_empty ω
      have hsc : scaleCoef μ D P d ω = q (Nat.find hex) ω := by
        unfold scaleCoef; simp only [hex, ↓reduceDIte, q]
      rw [hsc]
      constructor
      · intro hmem
        refine Or.inl ⟨Nat.find hex, ⟨Nat.find_spec hex, ?_⟩, hmem⟩
        simp only [Set.mem_iUnion, not_exists]
        intro r hr hAr
        exact Nat.find_min hex hr hAr
      · rintro (⟨m, ⟨hAm, hmin⟩, hqm⟩ | hR)
        · have hmeq : m = Nat.find hex := by
            refine le_antisymm ?_ (Nat.find_min' hex hAm)
            by_contra hlt
            push Not at hlt
            exact hmin (Set.mem_iUnion.mpr ⟨Nat.find hex,
              Set.mem_iUnion.mpr ⟨hlt, Nat.find_spec hex⟩⟩)
          rwa [← hmeq]
        · exact False.elim (hright hR)
    · have hsc : scaleCoef μ D P d ω = 0 := by
        unfold scaleCoef; simp only [hex, ↓reduceDIte]
      have hnoB : ¬ ∃ m : ℕ, ω ∈ B m ∧ q m ω ∈ U := by
        rintro ⟨m, ⟨hAm, _⟩, _⟩
        exact hex ⟨m, hAm⟩
      have hmemC : ω ∈ (⋃ m : ℕ, A m)ᶜ := by
        rw [Set.mem_compl_iff, Set.mem_iUnion]
        exact hex
      rw [hsc]
      by_cases h0 : (0 : ℂ) ∈ U
      · simp only [h0, ↓reduceIte, hnoB, false_or, true_iff]; exact hmemC
      · simp only [h0, ↓reduceIte, hnoB, false_or, Set.mem_empty_iff_false]
  rw [hpre]
  refine (MeasurableSet.iUnion fun m ↦ (hB m).inter (hq m hU)).union ?_
  split_ifs
  · exact (MeasurableSet.iUnion hA).compl
  · exact MeasurableSet.empty

/-- Exact proportionality on `plancherelFiberSet μ D P d`:
`hsOp d k ω = scaleCoef d ω • fiberOp (leftConvOp (P.A0 k)) ω` for every `k : ℕ`. -/
lemma hsOp_eq_scaleCoef_smul_fiberOp (d : Option ℕ) {ω : CenterSpec μ D P d}
    (hω : ω ∈ plancherelFiberSet μ D P d) (k : ℕ) :
    hsOp μ D P d k ω =
      scaleCoef μ D P d ω •
        fiberOp μ D P d (leftConvOp μ (P.A0 k)) (leftConvOp_mem_opStarAlg μ D P k) ω := by
  classical
  have hgood : ω ∈ goodFiberSet μ D P d := hω.1.1
  have hhs : ∀ r : ℕ, ω ∈ hsSummableSet μ D P d r := Set.mem_iInter.mp hω.1.2
  have hint_g : ∀ k₁ k₂ : ℕ, ∀ g : P.G0,
      fiberOp μ D P d (leftConvOp μ (P.A0 k₁)) (leftConvOp_mem_opStarAlg μ D P k₁) ω *
        fiberOp μ D P d (leftRegularRep μ (g : G)) (leftRegularRep_mem_opStarAlg μ D P g) ω *
        hsOp μ D P d k₂ ω =
      hsOp μ D P d k₁ ω *
        fiberOp μ D P d (leftRegularRep μ (g : G)) (leftRegularRep_mem_opStarAlg μ D P g) ω *
        fiberOp μ D P d (leftConvOp μ (P.A0 k₂)) (leftConvOp_mem_opStarAlg μ D P k₂) ω := by
    intro k₁ k₂ g
    exact fiberOp_ext_entries d
      (Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hω.2 k₁) k₂) g)
  have hint_rank : ∀ (k₁ k₂ : ℕ) (i j : DimIdx d),
      fiberOp μ D P d (leftConvOp μ (P.A0 k₁)) (leftConvOp_mem_opStarAlg μ D P k₁) ω *
        rankOneOp d i j * hsOp μ D P d k₂ ω =
      hsOp μ D P d k₁ ω * rankOneOp d i j *
        fiberOp μ D P d (leftConvOp μ (P.A0 k₂)) (leftConvOp_mem_opStarAlg μ D P k₂) ω := by
    intro k₁ k₂ i j
    let L₁ := fiberOp μ D P d (leftConvOp μ (P.A0 k₁)) (leftConvOp_mem_opStarAlg μ D P k₁) ω
    let L₂ := fiberOp μ D P d (leftConvOp μ (P.A0 k₂)) (leftConvOp_mem_opStarAlg μ D P k₂) ω
    have hunit : ∀ m : ℕ,
        L₁ * fiberOp μ D P d (unitSeq μ D P d i j m)
          (unitSeq_mem_opStarAlg μ D P d i j m) ω * hsOp μ D P d k₂ ω =
        hsOp μ D P d k₁ ω * fiberOp μ D P d (unitSeq μ D P d i j m)
          (unitSeq_mem_opStarAlg μ D P d i j m) ω * L₂ := by
      intro m
      obtain ⟨s, c, heq⟩ := exists_finset_sum_of_mem_groupStarAlg μ D P
        (unitSeq_mem_groupStarAlg μ D P d i j m)
      have hsum := fiberOp_eq_sum_of_eq_sum μ D P d s c
        (fun g : P.G0 ↦ (leftRegularRep μ (g : G) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ))
        (fun g ↦ leftRegularRep_mem_opStarAlg μ D P g)
        (unitSeq_mem_opStarAlg μ D P d i j m) heq
        (good_bound_unitSeq hgood i j m)
        (fun g _ ↦ good_bound_leftRegularRep hgood g)
      rw [hsum]
      refine ContinuousLinearMap.ext fun v ↦ ?_
      change L₁ ((∑ g ∈ s, c g • fiberOp μ D P d (leftRegularRep μ (g : G))
          (leftRegularRep_mem_opStarAlg μ D P g) ω) (hsOp μ D P d k₂ ω v)) =
        hsOp μ D P d k₁ ω ((∑ g ∈ s, c g • fiberOp μ D P d (leftRegularRep μ (g : G))
          (leftRegularRep_mem_opStarAlg μ D P g) ω) (L₂ v))
      simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
        map_sum, map_smul]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      congr 1
      exact congrArg (fun S : FiberSpace d →L[ℂ] FiberSpace d ↦ S v) (hint_g k₁ k₂ g)
    have hstrong : ∀ v : FiberSpace d,
        Tendsto (fun m ↦ fiberOp μ D P d (unitSeq μ D P d i j m)
          (unitSeq_mem_opStarAlg μ D P d i j m) ω v)
          atTop (𝓝 (rankOneOp d i j v)) := fun v ↦
      tendsto_of_tendsto_fiberVec_of_norm_le d
        (fun m ↦ fiberOp μ D P d (unitSeq μ D P d i j m)
          (unitSeq_mem_opStarAlg μ D P d i j m) ω)
        (rankOneOp d i j) 1
        (fun m ↦ (norm_fiberOp_le μ D P d _ _ _).trans (norm_unitSeq_le μ D P d i j m))
        (fun r ↦ good_tendsto_unitSeq hgood i j r) v
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hlhs : Tendsto (fun m ↦ L₁ (fiberOp μ D P d (unitSeq μ D P d i j m)
        (unitSeq_mem_opStarAlg μ D P d i j m) ω (hsOp μ D P d k₂ ω v))) atTop
        (𝓝 (L₁ (rankOneOp d i j (hsOp μ D P d k₂ ω v)))) :=
      (L₁.continuous.tendsto _).comp (hstrong (hsOp μ D P d k₂ ω v))
    have hrhs : Tendsto (fun m ↦ hsOp μ D P d k₁ ω (fiberOp μ D P d (unitSeq μ D P d i j m)
        (unitSeq_mem_opStarAlg μ D P d i j m) ω (L₂ v))) atTop
        (𝓝 (hsOp μ D P d k₁ ω (rankOneOp d i j (L₂ v)))) :=
      ((hsOp μ D P d k₁ ω).continuous.tendsto _).comp (hstrong (L₂ v))
    have hfun : (fun m ↦ L₁ (fiberOp μ D P d (unitSeq μ D P d i j m)
        (unitSeq_mem_opStarAlg μ D P d i j m) ω (hsOp μ D P d k₂ ω v))) =
        fun m ↦ hsOp μ D P d k₁ ω (fiberOp μ D P d (unitSeq μ D P d i j m)
          (unitSeq_mem_opStarAlg μ D P d i j m) ω (L₂ v)) := funext fun m ↦
      congrArg (fun S : FiberSpace d →L[ℂ] FiberSpace d ↦ S v) (hunit m)
    rw [hfun] at hlhs
    exact tendsto_nhds_unique hlhs hrhs
  have hex : ∃ m : ℕ, (1 / 2 : ℝ) < ‖pivotDiag μ D P d m ω‖ := by
    have hlim : Tendsto (fun m ↦ pivotDiag μ D P d m ω) atTop (𝓝 (1 : ℂ)) := by
      have h0 := (tendsto_const_nhds (x := fiberVec d (dimIdxZero d))).inner (𝕜 := ℂ)
        (good_tendsto_uSub hgood (dimIdxZero d))
      have h1 : ⟪fiberVec d (dimIdxZero d), fiberVec d (dimIdxZero d)⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), norm_fiberVec]; simp
      simpa only [pivotDiag, h1] using h0
    have hnorm : Tendsto (fun m ↦ ‖pivotDiag μ D P d m ω‖) atTop (𝓝 (1 : ℝ)) := by
      simpa only [norm_one] using hlim.norm
    obtain ⟨m, hm⟩ := (hnorm.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).exists
    exact ⟨m, hm⟩
  let m₀ := Nat.find hex
  let k₀ := 2 * uSub μ D P d m₀
  have hpiv_ne : pivotDiag μ D P d m₀ ω ≠ 0 := by
    have hgt : (1 / 2 : ℝ) < ‖pivotDiag μ D P d m₀ ω‖ := Nat.find_spec hex
    intro h0; rw [h0, norm_zero] at hgt; linarith
  have hsc : scaleCoef μ D P d ω =
      fEntry μ D P d k₀ (dimIdxZero d) (dimIdxZero d) ω / pivotDiag μ D P d m₀ ω := by
    unfold scaleCoef; simp only [hex, ↓reduceDIte, m₀, k₀]
  refine fiberOp_ext_entries d fun j b ↦ ?_
  have hrel := congrArg (fun S : FiberSpace d →L[ℂ] FiberSpace d ↦
      ⟪fiberVec d (dimIdxZero d), S (fiberVec d b)⟫_ℂ)
    (hint_rank k₀ k (dimIdxZero d) j)
  have hlhs_eval : ⟪fiberVec d (dimIdxZero d),
      (fiberOp μ D P d (leftConvOp μ (P.A0 k₀)) (leftConvOp_mem_opStarAlg μ D P k₀) ω *
        rankOneOp d (dimIdxZero d) j * hsOp μ D P d k ω) (fiberVec d b)⟫_ℂ =
      pivotDiag μ D P d m₀ ω * ⟪fiberVec d j, hsOp μ D P d k ω (fiberVec d b)⟫_ℂ := by
    change ⟪fiberVec d (dimIdxZero d),
      fiberOp μ D P d (leftConvOp μ (P.A0 k₀)) (leftConvOp_mem_opStarAlg μ D P k₀) ω
        (rankOneOp d (dimIdxZero d) j (hsOp μ D P d k ω (fiberVec d b)))⟫_ℂ = _
    rw [rankOneOp_apply, map_smul, inner_smul_right, mul_comm, ← inner_fiberVec_left]
    rfl
  have hrhs_eval : ⟪fiberVec d (dimIdxZero d),
      (hsOp μ D P d k₀ ω * rankOneOp d (dimIdxZero d) j *
        fiberOp μ D P d (leftConvOp μ (P.A0 k)) (leftConvOp_mem_opStarAlg μ D P k) ω)
        (fiberVec d b)⟫_ℂ =
      fEntry μ D P d k₀ (dimIdxZero d) (dimIdxZero d) ω *
        ⟪fiberVec d j, fiberOp μ D P d (leftConvOp μ (P.A0 k))
          (leftConvOp_mem_opStarAlg μ D P k) ω (fiberVec d b)⟫_ℂ := by
    change ⟪fiberVec d (dimIdxZero d),
      hsOp μ D P d k₀ ω (rankOneOp d (dimIdxZero d) j
        (fiberOp μ D P d (leftConvOp μ (P.A0 k)) (leftConvOp_mem_opStarAlg μ D P k) ω
          (fiberVec d b)))⟫_ℂ = _
    rw [rankOneOp_apply, map_smul, inner_smul_right,
      hsOp_entry_of_mem μ D P d k₀ (hhs k₀) (dimIdxZero d) (dimIdxZero d), mul_comm,
      ← inner_fiberVec_left]
  rw [hlhs_eval, hrhs_eval] at hrel
  rw [smul_apply, inner_smul_right, hsc]
  rw [div_mul_eq_mul_div, eq_div_iff hpiv_ne, mul_comm, hrel]

end PlancherelSpaceAndScale

end Plancherel

end TopologicalGroup
