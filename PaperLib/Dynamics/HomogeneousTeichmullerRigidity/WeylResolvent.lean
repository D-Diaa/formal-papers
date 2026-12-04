module

public import PaperLib.Analysis.Spectral.JacobiPurity
public import PaperLib.Analysis.Spectral.LebesgueDecomposition.Decomposition
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.QuasiperiodicSchrodinger
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Weyl $m$-Functions, Resolvents, and Spectral Density Matrices

This module develops spectral-measure, Poisson-differentiation, resolvent, and Weyl $m$-function
machinery for bounded whole-line and half-line discrete Schrödinger operators on
$\ell^2(\mathbb{Z}; \mathbb{C})$ and $\ell^2(\mathbb{N}; \mathbb{C})$, supporting the pure-proof in
standard Lean axioms of `Dynamics.ishiiPasturKotani_acSpectrum`.

## Main declarations

- `Dynamics.diag_acProjection_eq_withDensity_rnDeriv`,
  `Dynamics.support_withDensity_eq_support_restrict`,
  `Dynamics.acSpectrum_discreteSchrodinger_eq`: reduction of `acSpectrum` for any discrete
  Schrödinger operator to `(volume.restrict {E | 0 < (μ₀ + μ₁).rnDeriv volume E}).support`.
- `Dynamics.ae_tendsto_poissonIntegral_rnDeriv`: Poisson boundary differentiation for any finite
  Borel measure on $\mathbb{R}$.
- `Dynamics.tendsto_integral_sqrt_rnDeriv_eq_zero_of_weak`: vanishing of
  $\int_B \sqrt{d\mu_n/dE}\, dE$ under weak convergence to a measure singular on $B$.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Real Complex PaperLib.Dynamics
open scoped ENNReal InnerProductSpace

namespace Dynamics

local notation "ℓ²ℤ" => lp (fun _ : ℤ ↦ ℂ) 2
local notation "ℓ²ℕ" => lp (fun _ : ℕ ↦ ℂ) 2
local notation "ℓ∞ℤ" => lp (fun _ : ℤ ↦ ℝ) ⊤

/-! ### 1. Absolutely Continuous Spectrum via the Cyclic Pair $\{\delta_0, \delta_1\}$ -/

section ACSpectrumReduction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Self-adjointness of `JacobiOperator.discreteSchrodinger V`. -/
theorem isSelfAdjoint_discreteSchrodinger (V : ℓ∞ℤ) :
    IsSelfAdjoint (JacobiOperator.discreteSchrodinger V) := by
  rw [JacobiOperator.discreteSchrodinger_def]
  exact JacobiOperator.isSelfAdjoint_jacobiOperator 1 V

/-- For any Borel PVM `P` on `ℝ` and vector `ψ`, the diagonal measure of `P.acProjection ψ` equals
the Lebesgue absolutely continuous part `volume.withDensity ((P.diag ψ).rnDeriv volume)`. -/
theorem diag_acProjection_eq_withDensity_rnDeriv (P : TauCeti.ProjValMeasure ℝ H) (ψ : H) :
    P.diag (P.acProjection ψ) = volume.withDensity ((P.diag ψ).rnDeriv volume) := by
  let μ := P.diag ψ
  let μ_ac := P.diag (P.acProjection ψ)
  let μ_s := P.diag (P.scProjection ψ) + P.diag (P.ppProjection ψ)
  have hsing : μ_s ⟂ₘ volume := by
    refine (P.mutuallySingular_diag_scProjection ψ).add_left ?_
    refine ⟨(Measure.positiveSingletons (P.diag (P.ppProjection ψ)))ᶜ,
      (Measure.countable_positiveSingletons _).measurableSet.compl,
      P.diag_ppProjection_compl_positiveSingletons ψ, ?_⟩
    rw [compl_compl]
    exact (Measure.countable_positiveSingletons _).measure_zero volume
  have hsum : μ_s + μ_ac = μ := by
    have h := P.diag_eq_add_diag_projections ψ
    calc μ_s + μ_ac = μ_ac + μ_s := add_comm _ _
      _ = μ := by simpa [μ, μ_ac, μ_s, add_assoc] using h.symm
  have hac : μ_ac ≪ volume := P.diag_acProjection_absolutelyContinuous ψ
  have hwd : volume.withDensity (μ_ac.rnDeriv volume) = μ_ac :=
    Measure.withDensity_rnDeriv_eq μ_ac volume hac
  have heq_rn : μ_ac.rnDeriv volume =ᵐ[volume] μ.rnDeriv volume := by
    have h1 := Measure.rnDeriv_add' μ_s μ_ac volume
    have h2 : μ_s.rnDeriv volume =ᵐ[volume] 0 :=
      Measure.rnDeriv_eq_zero_of_mutuallySingular hsing Measure.AbsolutelyContinuous.rfl
    rw [hsum] at h1
    filter_upwards [h1, h2] with E hE1 hE2
    simp only [Pi.add_apply, Pi.zero_apply] at hE1 hE2
    rw [hE1, hE2, zero_add]
  change μ_ac = volume.withDensity (μ.rnDeriv volume)
  rw [← hwd]
  exact withDensity_congr_ae heq_rn

private lemma mem_support_iff_forall_open {μ : Measure ℝ} {x : ℝ} :
    x ∈ μ.support ↔ ∀ U : Set ℝ, IsOpen U → x ∈ U → 0 < μ U := by
  rw [Measure.mem_support_iff]
  constructor
  · intro h U hU hxU
    obtain ⟨u, hu, hpos⟩ := Filter.frequently_smallSets.mp h U (hU.mem_nhds hxU)
    exact hpos.trans_le (measure_mono hu)
  · intro h
    rw [Filter.frequently_smallSets]
    intro s hs
    obtain ⟨U, hUs, hU, hxU⟩ := mem_nhds_iff.mp hs
    exact ⟨U, hUs, h U hU hxU⟩

/-- For any measurable density `f : ℝ → ℝ≥0∞`, the topological support of `volume.withDensity f`
equals the topological support of `volume.restrict {E | 0 < f E}`. -/
theorem support_withDensity_eq_support_restrict {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (volume.withDensity f).support = (volume.restrict {E : ℝ | 0 < f E}).support := by
  ext x
  rw [mem_support_iff_forall_open, mem_support_iff_forall_open]
  refine forall_congr' fun U ↦ imp_congr_right fun hU ↦ imp_congr_right fun _ ↦ ?_
  have hUm : MeasurableSet U := hU.measurableSet
  rw [withDensity_apply f hUm, Measure.restrict_apply hUm, pos_iff_ne_zero, pos_iff_ne_zero]
  refine not_congr ?_
  rw [lintegral_eq_zero_iff hf]
  change (∀ᵐ E ∂volume.restrict U, f E = 0) ↔ _
  rw [ae_restrict_iff' hUm]
  constructor
  · intro h
    have hsub : U ∩ {E : ℝ | 0 < f E} ⊆ {E : ℝ | ¬ (E ∈ U → f E = 0)} := by
      intro E ⟨hEU, hpos⟩ hfn
      exact hpos.ne' (hfn hEU)
    exact measure_mono_null hsub (ae_iff.mp h)
  · intro h
    rw [ae_iff]
    have hsub : {E : ℝ | ¬ (E ∈ U → f E = 0)} ⊆ U ∩ {E : ℝ | 0 < f E} := by
      intro E hE
      push Not at hE
      exact ⟨hE.1, pos_iff_ne_zero.mpr hE.2⟩
    exact measure_mono_null hsub h

private lemma rnDeriv_pos_ae_mono {μ ν : Measure ℝ} [IsFiniteMeasure ν]
    (h : μ ≪ ν) :
    ∀ᵐ E ∂volume, 0 < μ.rnDeriv volume E → 0 < ν.rnDeriv volume E := by
  let S : Set ℝ := {E | ν.rnDeriv volume E = 0}
  have hSm : MeasurableSet S := measurableSet_eq_fun (ν.measurable_rnDeriv volume) measurable_const
  have hν_ac_S : (volume.withDensity (ν.rnDeriv volume)) S = 0 := by
    rw [withDensity_apply _ hSm]
    exact setLIntegral_eq_zero hSm fun E hE ↦ hE
  obtain ⟨N, hNm, hνsN, hvolNc⟩ := ν.mutuallySingular_singularPart volume
  have hν_SN : ν (S ∩ N) = 0 := by
    have hdec := ν.haveLebesgueDecomposition_add volume
    conv_lhs => rw [hdec]
    rw [add_apply, measure_mono_null inter_subset_right hνsN,
      measure_mono_null inter_subset_left hν_ac_S, add_zero]
  have hμ_SN : μ (S ∩ N) = 0 := h hν_SN
  have hμ_ac_SN : (volume.withDensity (μ.rnDeriv volume)) (S ∩ N) = 0 :=
    le_antisymm ((Measure.withDensity_rnDeriv_le μ volume (S ∩ N)).trans hμ_SN.le) (by simp)
  have hμ_zero_SN : ∀ᵐ E ∂volume.restrict (S ∩ N), μ.rnDeriv volume E = 0 :=
    (lintegral_eq_zero_iff (μ.measurable_rnDeriv volume)).mp
      (by rwa [← withDensity_apply _ (hSm.inter hNm)])
  rw [ae_restrict_iff' (hSm.inter hNm)] at hμ_zero_SN
  have hN_ae : ∀ᵐ E ∂volume, E ∈ N := ae_iff.mpr hvolNc
  filter_upwards [hμ_zero_SN, hN_ae] with E hE hEN hpos
  by_contra hnot
  have hzero : ν.rnDeriv volume E = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hnot)
  exact hpos.ne' (hE ⟨hzero, hEN⟩)

private lemma support_restrict_rnDeriv_add_subset (μ₀ μ₁ : Measure ℝ)
    [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁] :
    (volume.restrict {E : ℝ | 0 < (μ₀ + μ₁).rnDeriv volume E}).support ⊆
      (volume.restrict {E : ℝ | 0 < μ₀.rnDeriv volume E}).support ∪
        (volume.restrict {E : ℝ | 0 < μ₁.rnDeriv volume E}).support := by
  have hrn_add : (μ₀ + μ₁).rnDeriv volume =ᵐ[volume] μ₀.rnDeriv volume + μ₁.rnDeriv volume :=
    Measure.rnDeriv_add' μ₀ μ₁ volume
  intro E hE
  by_contra hnot
  simp only [mem_union, not_or, mem_support_iff_forall_open] at hnot
  push Not at hnot
  obtain ⟨⟨U₀, hU₀, hEU₀, h0⟩, ⟨U₁, hU₁, hEU₁, h1⟩⟩ := hnot
  let U := U₀ ∩ U₁
  have hU : IsOpen U := hU₀.inter hU₁
  have hEU : E ∈ U := ⟨hEU₀, hEU₁⟩
  have hpos : 0 < volume.restrict {E : ℝ | 0 < (μ₀ + μ₁).rnDeriv volume E} U :=
    mem_support_iff_forall_open.mp hE U hU hEU
  rw [Measure.restrict_apply hU.measurableSet] at hpos
  have hm0 : volume (U ∩ {t | 0 < μ₀.rnDeriv volume t}) = 0 :=
    measure_mono_null (inter_subset_inter_left _ inter_subset_left)
      (by rw [← Measure.restrict_apply hU₀.measurableSet]; exact nonpos_iff_eq_zero.mp h0)
  have hm1 : volume (U ∩ {t | 0 < μ₁.rnDeriv volume t}) = 0 :=
    measure_mono_null (inter_subset_inter_left _ inter_subset_right)
      (by rw [← Measure.restrict_apply hU₁.measurableSet]; exact nonpos_iff_eq_zero.mp h1)
  have hnull_eq :
      volume {t | (μ₀ + μ₁).rnDeriv volume t ≠ μ₀.rnDeriv volume t + μ₁.rnDeriv volume t} = 0 :=
    ae_iff.mp hrn_add
  have hsub : U ∩ {E : ℝ | 0 < (μ₀ + μ₁).rnDeriv volume E} ⊆
      (U ∩ {t | 0 < μ₀.rnDeriv volume t}) ∪ (U ∩ {t | 0 < μ₁.rnDeriv volume t}) ∪
      {t | (μ₀ + μ₁).rnDeriv volume t ≠ μ₀.rnDeriv volume t + μ₁.rnDeriv volume t} := by
    intro t ⟨htU, hts⟩
    by_cases heq : (μ₀ + μ₁).rnDeriv volume t = μ₀.rnDeriv volume t + μ₁.rnDeriv volume t
    · have hadd : 0 < μ₀.rnDeriv volume t + μ₁.rnDeriv volume t := heq ▸ hts
      have hne := pos_iff_ne_zero.mp hadd
      by_cases h0' : μ₀.rnDeriv volume t = 0
      · rw [h0', zero_add] at hne
        exact Or.inl (Or.inr ⟨htU, pos_iff_ne_zero.mpr hne⟩)
      · exact Or.inl (Or.inl ⟨htU, pos_iff_ne_zero.mpr h0'⟩)
    · exact Or.inr heq
  have hzero : volume (U ∩ {E : ℝ | 0 < (μ₀ + μ₁).rnDeriv volume E}) = 0 :=
    measure_mono_null hsub (measure_union_null (measure_union_null hm0 hm1) hnull_eq)
  exact hpos.ne' hzero

/-- For any bounded real potential `V`, the AC spectrum of `discreteSchrodinger V` equals the
support of `volume.restrict {E | 0 < (μ₀ + μ₁).rnDeriv volume E}` where `μ₀, μ₁` are the diagonal
spectral measures at `δ₀, δ₁`. -/
theorem acSpectrum_discreteSchrodinger_eq (V : ℓ∞ℤ) :
    acSpectrum (JacobiOperator.discreteSchrodinger V)
      (isSelfAdjoint_discreteSchrodinger V) =
      (volume.restrict {E : ℝ | 0 <
        (PaperLib.JacobiOperator.schrodingerScalarMeasure V (lp.single 2 (0 : ℤ) 1) +
          PaperLib.JacobiOperator.schrodingerScalarMeasure V
            (lp.single 2 (1 : ℤ) 1)).rnDeriv volume E
      }).support := by
  have hP_eq : PaperLib.JacobiOperator.schrodingerSpectralPVM V =
      (JacobiOperator.discreteSchrodinger V).realSpectralPVM
        (isSelfAdjoint_discreteSchrodinger V) := by
    simp only [PaperLib.JacobiOperator.schrodingerSpectralPVM_def,
      PaperLib.JacobiOperator.jacobiSpectralPVM_def, JacobiOperator.discreteSchrodinger_def]
  simp_rw [PaperLib.JacobiOperator.schrodingerScalarMeasure_def]
  rw [acSpectrum_def]
  apply le_antisymm
  · refine closure_minimal (iUnion_subset fun ψ ↦ ?_) Measure.isClosed_support
    rw [← hP_eq, diag_acProjection_eq_withDensity_rnDeriv,
      support_withDensity_eq_support_restrict
        (((PaperLib.JacobiOperator.schrodingerSpectralPVM V).diag ψ).measurable_rnDeriv volume)]
    have hψ_ll : (PaperLib.JacobiOperator.schrodingerSpectralPVM V).diag ψ ≪
        PaperLib.JacobiOperator.jacobiScalarMeasure 1 V (lp.single 2 (0 : ℤ) 1) +
          PaperLib.JacobiOperator.jacobiScalarMeasure 1 V (lp.single 2 (1 : ℤ) 1) := by
      rw [PaperLib.JacobiOperator.schrodingerSpectralPVM_diag]
      simpa only [PaperLib.JacobiOperator.schrodingerScalarMeasure_def] using
        PaperLib.JacobiOperator.schrodingerScalarMeasure_absolutelyContinuous V ψ
    have hae := rnDeriv_pos_ae_mono hψ_ll
    intro E hE
    rw [mem_support_iff_forall_open] at hE ⊢
    intro U hU hEU
    have hpos := hE U hU hEU
    rw [Measure.restrict_apply hU.measurableSet] at hpos ⊢
    let ν := PaperLib.JacobiOperator.jacobiScalarMeasure 1 V (lp.single 2 (0 : ℤ) 1) +
      PaperLib.JacobiOperator.jacobiScalarMeasure 1 V (lp.single 2 (1 : ℤ) 1)
    let N₀ : Set ℝ :=
      {t | ¬ (0 < ((PaperLib.JacobiOperator.schrodingerSpectralPVM V).diag ψ).rnDeriv volume t →
        0 < ν.rnDeriv volume t)}
    have hnull : volume N₀ = 0 := ae_iff.mp hae
    have hsub :
        (U ∩ {t | 0 <
            ((PaperLib.JacobiOperator.schrodingerSpectralPVM V).diag ψ).rnDeriv volume t}) \ N₀ ⊆
          U ∩ {t | 0 < ν.rnDeriv volume t} := by
      intro t ⟨⟨htU, htp⟩, hok⟩
      simp only [N₀, mem_ofPred_eq, not_not] at hok
      exact ⟨htU, hok htp⟩
    have hle :
        volume (U ∩ {t | 0 <
            ((PaperLib.JacobiOperator.schrodingerSpectralPVM V).diag ψ).rnDeriv volume t}) ≤
          volume (U ∩ {t | 0 < ν.rnDeriv volume t}) := by
      calc volume (U ∩ {t | 0 <
            ((PaperLib.JacobiOperator.schrodingerSpectralPVM V).diag ψ).rnDeriv volume t})
          ≤ volume ((U ∩ {t | 0 <
              ((PaperLib.JacobiOperator.schrodingerSpectralPVM V).diag ψ).rnDeriv volume t}) \ N₀) +
              volume N₀ :=
            (measure_mono (subset_sdiff_union _ _)).trans (measure_union_le _ _)
        _ ≤ volume (U ∩ {t | 0 < ν.rnDeriv volume t}) + 0 := by
            rw [hnull]; exact add_le_add (measure_mono hsub) le_rfl
        _ = volume (U ∩ {t | 0 < ν.rnDeriv volume t}) := add_zero _
    exact hpos.trans_le hle
  · refine (support_restrict_rnDeriv_add_subset
      (PaperLib.JacobiOperator.jacobiScalarMeasure 1 V (lp.single 2 (0 : ℤ) 1))
      (PaperLib.JacobiOperator.jacobiScalarMeasure 1 V (lp.single 2 (1 : ℤ) 1))).trans
      (union_subset ?_ ?_)
    · have h0 : PaperLib.JacobiOperator.jacobiScalarMeasure 1 V (lp.single 2 (0 : ℤ) 1) =
          (PaperLib.JacobiOperator.schrodingerSpectralPVM V).diag (lp.single 2 (0 : ℤ) 1) := by
        rw [PaperLib.JacobiOperator.schrodingerSpectralPVM_diag,
          PaperLib.JacobiOperator.schrodingerScalarMeasure_def]
      rw [h0, ← support_withDensity_eq_support_restrict
          (((PaperLib.JacobiOperator.schrodingerSpectralPVM V).diag
            (lp.single 2 (0 : ℤ) 1)).measurable_rnDeriv volume),
        ← diag_acProjection_eq_withDensity_rnDeriv
          (PaperLib.JacobiOperator.schrodingerSpectralPVM V) (lp.single 2 (0 : ℤ) 1), hP_eq]
      exact subset_closure.trans
        (closure_mono (subset_iUnion_of_subset (lp.single 2 (0 : ℤ) (1 : ℂ)) Subset.rfl))
    · have h1 : PaperLib.JacobiOperator.jacobiScalarMeasure 1 V (lp.single 2 (1 : ℤ) 1) =
          (PaperLib.JacobiOperator.schrodingerSpectralPVM V).diag (lp.single 2 (1 : ℤ) 1) := by
        rw [PaperLib.JacobiOperator.schrodingerSpectralPVM_diag,
          PaperLib.JacobiOperator.schrodingerScalarMeasure_def]
      rw [h1, ← support_withDensity_eq_support_restrict
          (((PaperLib.JacobiOperator.schrodingerSpectralPVM V).diag
            (lp.single 2 (1 : ℤ) 1)).measurable_rnDeriv volume),
        ← diag_acProjection_eq_withDensity_rnDeriv
          (PaperLib.JacobiOperator.schrodingerSpectralPVM V) (lp.single 2 (1 : ℤ) 1), hP_eq]
      exact subset_closure.trans
        (closure_mono (subset_iUnion_of_subset (lp.single 2 (1 : ℤ) (1 : ℂ)) Subset.rfl))

end ACSpectrumReduction

/-! ### 2. Poisson Differentiation and Weak-Limit AC Vanishing -/

section PoissonAndWeakLimits

private lemma poissonKernel_eq_lintegral (ε u : ℝ) (hε : 0 < ε) :
    ENNReal.ofReal (ε / (u ^ 2 + ε ^ 2)) =
      ∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (2 * ε * r / (r ^ 2 + ε ^ 2) ^ 2) *
          (Ici |u|).indicator (1 : ℝ → ℝ≥0∞) r := by
  have h_eq : ∀ r : ℝ,
      ENNReal.ofReal (2 * ε * r / (r ^ 2 + ε ^ 2) ^ 2) *
        (Ici |u|).indicator (1 : ℝ → ℝ≥0∞) r =
      (Ici |u|).indicator (fun r ↦ ENNReal.ofReal (2 * ε * r / (r ^ 2 + ε ^ 2) ^ 2)) r := by
    intro r
    by_cases hr : r ∈ Ici |u| <;> simp [hr]
  simp_rw [h_eq]
  rw [lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
  have hset : Ici |u| ∩ Ioi (0 : ℝ) = if |u| = 0 then Ioi 0 else Ici |u| := by
    split_ifs with hu
    · rw [hu]; ext r; simp
    · have hu_pos : 0 < |u| := lt_of_le_of_ne (abs_nonneg u) (Ne.symm hu)
      ext r; simp only [mem_inter_iff, mem_Ici, mem_Ioi, and_iff_left_iff_imp]
      exact fun hr ↦ hu_pos.trans_le hr
  have hmeas_eq : volume.restrict (Ici |u| ∩ Ioi (0 : ℝ)) = volume.restrict (Ioi |u|) := by
    rw [hset]
    split_ifs with hu
    · rw [hu]
    · exact Measure.restrict_congr_set Ioi_ae_eq_Ici.symm
  rw [hmeas_eq]
  have hderiv : ∀ r ∈ Ici |u|,
      HasDerivAt (fun s : ℝ ↦ -(ε / (s ^ 2 + ε ^ 2)))
        (2 * ε * r / (r ^ 2 + ε ^ 2) ^ 2) r := by
    intro r _
    have hpos : r ^ 2 + ε ^ 2 ≠ 0 := by positivity
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 + ε ^ 2) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r).add_const (ε ^ 2)
    have h2 : HasDerivAt (fun s : ℝ ↦ ε / (s ^ 2 + ε ^ 2))
        ((0 * (r ^ 2 + ε ^ 2) - ε * (2 * r)) / (r ^ 2 + ε ^ 2) ^ 2) r :=
      (hasDerivAt_const r ε).div h1 hpos
    convert h2.neg using 1
    ring
  have hlim : Tendsto (fun s : ℝ ↦ -(ε / (s ^ 2 + ε ^ 2))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ ↦ s ^ 2 + ε ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_add tendsto_const_nhds
    simpa using (tendsto_const_nhds.div_atTop h1).neg
  have hnonneg : ∀ r ∈ Ioi |u|, 0 ≤ 2 * ε * r / (r ^ 2 + ε ^ 2) ^ 2 := fun r hr ↦ by
    have hr0 : 0 ≤ r := (abs_nonneg u).trans hr.le
    positivity
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg hlim
  have hI : IntegrableOn (fun r ↦ 2 * ε * r / (r ^ 2 + ε ^ 2) ^ 2) (Ioi |u|) volume :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg hlim
  rw [← ofReal_integral_eq_lintegral_ofReal hI
      (ae_restrict_of_forall_mem measurableSet_Ioi hnonneg), hint]
  simp [sq_abs]

private lemma integral_poisson_layerCake (μ : Measure ℝ) [IsFiniteMeasure μ]
    (E ε : ℝ) (hε : 0 < ε) :
    ∫ t, ε / ((t - E) ^ 2 + ε ^ 2) ∂μ =
      ∫ u in Ioi (0 : ℝ),
        (4 * u ^ 2 / (u ^ 2 + 1) ^ 2) *
          ((μ (Metric.closedBall E (ε * u))).toReal / (2 * (ε * u))) := by
  have hpos_k : ∀ t : ℝ, 0 ≤ ε / ((t - E) ^ 2 + ε ^ 2) := fun t ↦ by positivity
  have hcont_k : Continuous (fun t : ℝ ↦ ε / ((t - E) ^ 2 + ε ^ 2)) :=
    continuous_const.div (by fun_prop) fun t ↦ by positivity
  have hint_lhs : Integrable (fun t : ℝ ↦ ε / ((t - E) ^ 2 + ε ^ 2)) μ := by
    refine Integrable.of_bound hcont_k.aestronglyMeasurable (ε⁻¹) (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_of_nonneg (hpos_k t)]
    have hle : ε ^ 2 ≤ (t - E) ^ 2 + ε ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
    calc ε / ((t - E) ^ 2 + ε ^ 2) ≤ ε / ε ^ 2 :=
          div_le_div_of_nonneg_left hε.le (by positivity) hle
      _ = ε⁻¹ := by field_simp [hε.ne']
  have hlint : ENNReal.ofReal (∫ t, ε / ((t - E) ^ 2 + ε ^ 2) ∂μ) =
      ∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (2 * ε * r / (r ^ 2 + ε ^ 2) ^ 2) * μ (Metric.closedBall E r) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_lhs (ae_of_all _ hpos_k)]
    simp_rw [poissonKernel_eq_lintegral ε _ hε]
    have hmeas : Measurable (Function.uncurry fun t r : ℝ ↦
        ENNReal.ofReal (2 * ε * r / (r ^ 2 + ε ^ 2) ^ 2) *
          (Ici |t - E|).indicator (1 : ℝ → ℝ≥0∞) r) := by
      have h1 : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (2 * ε * p.2 / (p.2 ^ 2 + ε ^ 2) ^ 2) :=
        by fun_prop
      have hset : MeasurableSet {p : ℝ × ℝ | |p.1 - E| ≤ p.2} :=
        measurableSet_le (by fun_prop) measurable_snd
      have h2 : Measurable fun p : ℝ × ℝ ↦ (Ici |p.1 - E|).indicator (1 : ℝ → ℝ≥0∞) p.2 := by
        have : (fun p : ℝ × ℝ ↦ (Ici |p.1 - E|).indicator (1 : ℝ → ℝ≥0∞) p.2) =
            {p : ℝ × ℝ | |p.1 - E| ≤ p.2}.indicator (1 : ℝ × ℝ → ℝ≥0∞) := by
          ext ⟨t, r⟩; by_cases h : |t - E| ≤ r <;> simp [h]
        rw [this]
        exact measurable_const.indicator hset
      exact h1.mul h2
    rw [lintegral_lintegral_swap hmeas.aemeasurable]
    refine lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun r _ ↦ ?_)
    dsimp only
    have hball : ∀ t : ℝ, (Ici |t - E|).indicator (1 : ℝ → ℝ≥0∞) r =
        (Metric.closedBall E r).indicator (1 : ℝ → ℝ≥0∞) t := fun t ↦ by
      by_cases h : |t - E| ≤ r <;> simp [Metric.mem_closedBall, Real.dist_eq, h]
    simp_rw [hball]
    have hm1 : Measurable ((Metric.closedBall E r).indicator (1 : ℝ → ℝ≥0∞)) :=
      measurable_one.indicator measurableSet_closedBall
    rw [lintegral_const_mul _ hm1, lintegral_indicator_one measurableSet_closedBall]
  let g : ℝ → ℝ := fun r ↦ (2 * ε * r / (r ^ 2 + ε ^ 2) ^ 2) * (μ (Metric.closedBall E r)).toReal
  have hg_nonneg : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ g r := fun r hr ↦
    mul_nonneg (by have : 0 ≤ r := hr.le; positivity) ENNReal.toReal_nonneg
  have hg_meas : Measurable g := by
    have hmono : Monotone (fun r : ℝ ↦ (μ (Metric.closedBall E r)).toReal) := fun a b hab ↦
      ENNReal.toReal_mono (measure_ne_top μ _)
        (measure_mono (Metric.closedBall_subset_closedBall hab))
    exact (by fun_prop : Measurable fun r : ℝ ↦ 2 * ε * r / (r ^ 2 + ε ^ 2) ^ 2).mul
      hmono.measurable
  have hlint_g : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (g r) =
      ENNReal.ofReal (∫ t, ε / ((t - E) ^ 2 + ε ^ 2) ∂μ) := by
    rw [hlint]
    refine lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ ?_)
    dsimp only [g]
    have hkr : 0 ≤ 2 * ε * r / (r ^ 2 + ε ^ 2) ^ 2 := by have : 0 ≤ r := hr.le; positivity
    rw [ENNReal.ofReal_mul hkr, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  have hg_int : IntegrableOn g (Ioi 0) volume := by
    refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioi hg_nonneg),
      hlint_g]
    exact ENNReal.ofReal_lt_top
  have h_eq_r : ∫ t, ε / ((t - E) ^ 2 + ε ^ 2) ∂μ = ∫ r in Ioi (0 : ℝ), g r := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hg_int
      (ae_restrict_of_forall_mem measurableSet_Ioi hg_nonneg)
    rw [hlint_g] at h1
    exact ((ENNReal.ofReal_eq_ofReal_iff (setIntegral_nonneg measurableSet_Ioi hg_nonneg)
      (integral_nonneg hpos_k)).mp h1).symm
  rw [h_eq_r]
  have hchg := MeasureTheory.integral_comp_mul_left_Ioi g 0 hε
  rw [mul_zero] at hchg
  have h_eq_u : ∫ r in Ioi (0 : ℝ), g r = ε * ∫ u in Ioi (0 : ℝ), g (ε * u) := by
    have := congrArg (ε * ·) hchg
    simpa [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hε.ne'] using this.symm
  rw [h_eq_u, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  dsimp only [g]
  have hu0 : u ≠ 0 := hu.ne'
  field_simp [hε.ne', hu0]
  ring

private lemma hasDerivAt_arctan_sub_div (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ 2 * Real.arctan x - 2 * x / (x ^ 2 + 1))
      (4 * u ^ 2 / (u ^ 2 + 1) ^ 2) u := by
  have hpos : u ^ 2 + 1 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun x : ℝ ↦ 2 * Real.arctan x) (2 * (1 / (1 + u ^ 2))) u :=
    (Real.hasDerivAt_arctan u).const_mul 2
  have h2 : HasDerivAt (fun x : ℝ ↦ 2 * x / (x ^ 2 + 1))
      ((2 * (u ^ 2 + 1) - 2 * u * (2 * u)) / (u ^ 2 + 1) ^ 2) u := by
    have ha : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 u := by simpa using (hasDerivAt_id u).const_mul 2
    have hb : HasDerivAt (fun x : ℝ ↦ x ^ 2 + 1) (2 * u) u := by
      simpa using (hasDerivAt_pow 2 u).add_const 1
    exact ha.div hb hpos
  convert h1.sub h2 using 1
  field_simp [hpos]
  ring

private lemma tendsto_arctan_sub_div :
    Tendsto (fun x : ℝ ↦ 2 * Real.arctan x - 2 * x / (x ^ 2 + 1)) atTop (𝓝 Real.pi) := by
  have h1 : Tendsto (fun x : ℝ ↦ 2 * Real.arctan x) atTop (𝓝 (2 * (Real.pi / 2))) :=
    (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).const_mul 2
  have h2 : Tendsto (fun x : ℝ ↦ 2 * x / (x ^ 2 + 1)) atTop (𝓝 0) := by
    have hrew : (fun x : ℝ ↦ 2 / (x + x⁻¹)) =ᶠ[atTop] (fun x : ℝ ↦ 2 * x / (x ^ 2 + 1)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      field_simp [hx.ne']
    exact (tendsto_const_nhds.div_atTop
      (tendsto_id.atTop_add tendsto_inv_atTop_zero)).congr' hrew
  simpa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using h1.sub h2

private lemma integral_four_sq_div_sq_add_one_sq :
    ∫ u in Ioi (0 : ℝ), 4 * u ^ 2 / (u ^ 2 + 1) ^ 2 = Real.pi := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' (a := (0 : ℝ))
    (fun u _ ↦ hasDerivAt_arctan_sub_div u) (fun _ _ ↦ by positivity) tendsto_arctan_sub_div
  simpa using h

/-- **Poisson boundary differentiation** for any finite Borel measure `μ` on `ℝ`: for Lebesgue-a.e.
`E : ℝ`, the normalized Poisson integral `(π)⁻¹ * ∫ t, ε / ((t - E)^2 + ε^2) ∂μ` converges to
`(μ.rnDeriv volume E).toReal` as `ε ↓ 0`. -/
theorem ae_tendsto_poissonIntegral_rnDeriv (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∀ᵐ E ∂volume,
      Tendsto (fun ε : ℝ ↦ Real.pi⁻¹ * ∫ t, ε / ((t - E) ^ 2 + ε ^ 2) ∂μ)
        (𝓝[>] 0) (𝓝 ((μ.rnDeriv volume E).toReal)) := by
  have hbes := Besicovitch.ae_tendsto_rnDeriv μ volume
  have hfin := μ.rnDeriv_lt_top volume
  filter_upwards [hbes, hfin] with E hE hEfin
  have hratio : Tendsto (fun r : ℝ ↦ (μ (Metric.closedBall E r)).toReal / (2 * r))
      (𝓝[>] 0) (𝓝 ((μ.rnDeriv volume E).toReal)) := by
    have htoReal : Tendsto (fun r : ℝ ↦ (μ (Metric.closedBall E r) /
        volume (Metric.closedBall E r)).toReal) (𝓝[>] 0) (𝓝 ((μ.rnDeriv volume E).toReal)) :=
      (ENNReal.continuousAt_toReal hEfin.ne).tendsto.comp hE
    refine htoReal.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr0 : 0 ≤ 2 * r := by linarith [mem_Ioi.mp hr]
    rw [Real.volume_closedBall, ENNReal.toReal_div, ENNReal.toReal_ofReal hr0]
  obtain ⟨δ, hδ, hδ_bound⟩ : ∃ δ > 0, ∀ r ∈ Ioo 0 δ,
      (μ (Metric.closedBall E r)).toReal / (2 * r) ≤ (μ.rnDeriv volume E).toReal + 1 := by
    have hev := hratio.eventually (Iio_mem_nhds (lt_add_one _))
    rw [eventually_nhdsWithin_iff] at hev
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp hev
    refine ⟨δ, hδ, fun r hr ↦ ?_⟩
    have hdist : dist r 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hr.1]
      exact hr.2
    exact (h hdist hr.1).le
  let C : ℝ := max ((μ.rnDeriv volume E).toReal + 1) ((μ univ).toReal / (2 * δ))
  have hC_bound : ∀ r : ℝ, 0 < r → (μ (Metric.closedBall E r)).toReal / (2 * r) ≤ C := by
    intro r hr
    by_cases hlt : r < δ
    · exact (hδ_bound r ⟨hr, hlt⟩).trans (le_max_left _ _)
    · push Not at hlt
      calc (μ (Metric.closedBall E r)).toReal / (2 * r)
          ≤ (μ univ).toReal / (2 * r) :=
            div_le_div_of_nonneg_right
              (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (subset_univ _)))
              (by positivity)
        _ ≤ (μ univ).toReal / (2 * δ) :=
            div_le_div_of_nonneg_left ENNReal.toReal_nonneg (by positivity) (by linarith)
        _ ≤ C := le_max_right _ _
  have hlim_int : Tendsto (fun ε : ℝ ↦ ∫ t, ε / ((t - E) ^ 2 + ε ^ 2) ∂μ)
      (𝓝[>] 0) (𝓝 (Real.pi * (μ.rnDeriv volume E).toReal)) := by
    have hcongr : (fun ε : ℝ ↦ ∫ t, ε / ((t - E) ^ 2 + ε ^ 2) ∂μ) =ᶠ[𝓝[>] 0]
        (fun ε : ℝ ↦ ∫ u in Ioi (0 : ℝ),
          (4 * u ^ 2 / (u ^ 2 + 1) ^ 2) *
            ((μ (Metric.closedBall E (ε * u))).toReal / (2 * (ε * u)))) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact integral_poisson_layerCake μ E ε hε
    rw [tendsto_congr' hcongr]
    have hdom_int : IntegrableOn (fun u : ℝ ↦ (4 * u ^ 2 / (u ^ 2 + 1) ^ 2) * C)
        (Ioi 0) volume :=
      (integrableOn_Ioi_deriv_of_nonneg' (fun u _ ↦ hasDerivAt_arctan_sub_div u)
        (fun _ _ ↦ by positivity) tendsto_arctan_sub_div).mul_const C
    have htarget : ∫ u in Ioi (0 : ℝ),
        (4 * u ^ 2 / (u ^ 2 + 1) ^ 2) * (μ.rnDeriv volume E).toReal =
        Real.pi * (μ.rnDeriv volume E).toReal := by
      rw [integral_mul_const, integral_four_sq_div_sq_add_one_sq]
    rw [← htarget]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u : ℝ ↦ (4 * u ^ 2 / (u ^ 2 + 1) ^ 2) * C) ?_ ?_ hdom_int ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hmono : Monotone (fun u : ℝ ↦ (μ (Metric.closedBall E (ε * u))).toReal) := fun a b hab ↦
        ENNReal.toReal_mono (measure_ne_top μ _)
          (measure_mono (Metric.closedBall_subset_closedBall (mul_le_mul_of_nonneg_left hab hε.le)))
      exact ((by fun_prop : Measurable fun u : ℝ ↦ 4 * u ^ 2 / (u ^ 2 + 1) ^ 2).mul
        (hmono.measurable.div (by fun_prop))).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_
      have hεu : 0 < ε * u := mul_pos hε hu
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hC_bound (ε * u) hεu) (by positivity)
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_
      have hmul : Tendsto (fun ε : ℝ ↦ ε * u) (𝓝[>] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · simpa using ((continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).mul_const u
        · filter_upwards [self_mem_nhdsWithin] with ε hε
          exact mul_pos hε hu
      exact tendsto_const_nhds.mul (hratio.comp hmul)
  simpa [Real.pi_ne_zero] using hlim_int.const_mul Real.pi⁻¹

private lemma integrableOn_sqrt_rnDeriv {ν : Measure ℝ} [IsFiniteMeasure ν] {A : Set ℝ}
    (hAm : MeasurableSet A) (hAfin : volume A < ∞) :
    IntegrableOn (fun E ↦ Real.sqrt ((ν.rnDeriv volume E).toReal)) A volume := by
  let f : ℝ → ℝ := fun E ↦ Real.sqrt ((ν.rnDeriv volume E).toReal)
  have hf_meas : Measurable f :=
    Real.continuous_sqrt.measurable.comp
      (ENNReal.measurable_toReal.comp (ν.measurable_rnDeriv volume))
  have hsq_le : ∫⁻ E in A, ENNReal.ofReal (f E ^ 2) ≤ ν A := by
    calc ∫⁻ E in A, ENNReal.ofReal (f E ^ 2)
        ≤ ∫⁻ E in A, ν.rnDeriv volume E := lintegral_mono fun E ↦ by
          dsimp [f]; rw [Real.sq_sqrt ENNReal.toReal_nonneg]; exact ENNReal.ofReal_toReal_le
      _ = volume.withDensity (ν.rnDeriv volume) A := (withDensity_apply _ hAm).symm
      _ ≤ ν A := Measure.withDensity_rnDeriv_le ν volume A
  have hsq_int : IntegrableOn (fun E ↦ f E ^ 2) A volume := by
    refine ⟨(hf_meas.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun E ↦ sq_nonneg (f E))]
    exact hsq_le.trans_lt (measure_lt_top ν A)
  have h1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) A volume := integrableOn_const hAfin.ne
  refine (h1.add hsq_int).mono' hf_meas.aestronglyMeasurable (ae_of_all _ fun E ↦ ?_)
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Pi.add_apply]
  nlinarith [sq_nonneg (f E - 1)]

private lemma integral_sqrt_rnDeriv_le_sqrt_mul {ν : Measure ℝ} [IsFiniteMeasure ν] {A : Set ℝ}
    (hAm : MeasurableSet A) (hAfin : volume A < ∞) :
    ∫ E in A, Real.sqrt ((ν.rnDeriv volume E).toReal) ≤
      Real.sqrt ((volume A).toReal * (ν A).toReal) := by
  let f : ℝ → ℝ := fun E ↦ Real.sqrt ((ν.rnDeriv volume E).toReal)
  have hf_meas : Measurable f :=
    Real.continuous_sqrt.measurable.comp
      (ENNReal.measurable_toReal.comp (ν.measurable_rnDeriv volume))
  have hsq_le : ∫⁻ E in A, ENNReal.ofReal (f E ^ 2) ≤ ν A := by
    calc ∫⁻ E in A, ENNReal.ofReal (f E ^ 2)
        ≤ ∫⁻ E in A, ν.rnDeriv volume E := lintegral_mono fun E ↦ by
          dsimp [f]; rw [Real.sq_sqrt ENNReal.toReal_nonneg]; exact ENNReal.ofReal_toReal_le
      _ = volume.withDensity (ν.rnDeriv volume) A := (withDensity_apply _ hAm).symm
      _ ≤ ν A := Measure.withDensity_rnDeriv_le ν volume A
  have hsq_int : IntegrableOn (fun E ↦ f E ^ 2) A volume := by
    refine ⟨(hf_meas.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun E ↦ sq_nonneg (f E))]
    exact hsq_le.trans_lt (measure_lt_top ν A)
  have hf_int : IntegrableOn f A volume := integrableOn_sqrt_rnDeriv hAm hAfin
  have h1_int : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) A volume := integrableOn_const hAfin.ne
  have hsq_real : ∫ E in A, f E ^ 2 ≤ (ν A).toReal := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hsq_int (ae_of_all _ fun _ ↦ sq_nonneg _)
    have h2 := ENNReal.toReal_mono (measure_ne_top ν A) (h1 ▸ hsq_le)
    rwa [ENNReal.toReal_ofReal (setIntegral_nonneg hAm fun _ _ ↦ sq_nonneg _)] at h2
  -- Elementary Cauchy–Schwarz via `0 ≤ ∫ (t * 1 - f E)^2` for all `t : ℝ`.
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * (volume A).toReal - 2 * t * (∫ E in A, f E) +
      ∫ E in A, f E ^ 2 := by
    intro t
    have hnonneg : 0 ≤ ∫ E in A, (t - f E) ^ 2 :=
      setIntegral_nonneg hAm fun E _ ↦ sq_nonneg _
    have h_a : IntegrableOn (fun _ : ℝ ↦ t ^ 2 * (1 : ℝ)) A volume := h1_int.const_mul (t ^ 2)
    have h_b : IntegrableOn (fun E : ℝ ↦ 2 * t * f E) A volume := hf_int.const_mul (2 * t)
    have h_sub : IntegrableOn (fun E : ℝ ↦ t ^ 2 * (1 : ℝ) - 2 * t * f E) A volume := h_a.sub h_b
    have hexp : (fun E : ℝ ↦ (t - f E) ^ 2) =
        fun E ↦ (t ^ 2 * (1 : ℝ) - 2 * t * f E) + f E ^ 2 := by
      ext E; ring
    rw [hexp, integral_add h_sub hsq_int, integral_sub h_a h_b,
      integral_const_mul, integral_const_mul] at hnonneg
    simpa [Measure.real_def] using hnonneg
  have hcs_sq : (∫ E in A, f E) ^ 2 ≤ (volume A).toReal * (∫ E in A, f E ^ 2) := by
    by_cases hA0 : (volume A).toReal = 0
    · have hvol0 : volume A = 0 :=
        (ENNReal.toReal_eq_zero_iff (volume A)).mp hA0 |>.resolve_right hAfin.ne
      have hzero : ∫ E in A, f E = 0 := by
        rw [Measure.restrict_eq_zero.mpr hvol0, integral_zero_measure]
      rw [hzero, sq, zero_mul, hA0, zero_mul]
    · have hApos : 0 < (volume A).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hA0)
      have hq := hquad ((∫ E in A, f E) / (volume A).toReal)
      have hmul := mul_nonneg hApos.le hq
      have hsimp : (volume A).toReal * (((∫ E in A, f E) / (volume A).toReal) ^ 2 *
          (volume A).toReal - 2 * ((∫ E in A, f E) / (volume A).toReal) * (∫ E in A, f E) +
          ∫ E in A, f E ^ 2) =
          (volume A).toReal * (∫ E in A, f E ^ 2) - (∫ E in A, f E) ^ 2 := by
        field_simp [hApos.ne']
        ring
      linarith [hmul, hsimp]
  have hprod : (∫ E in A, f E) ^ 2 ≤ (volume A).toReal * (ν A).toReal :=
    hcs_sq.trans (mul_le_mul_of_nonneg_left hsq_real ENNReal.toReal_nonneg)
  calc ∫ E in A, f E = Real.sqrt ((∫ E in A, f E) ^ 2) :=
        (Real.sqrt_sq (setIntegral_nonneg hAm fun _ _ ↦ Real.sqrt_nonneg _)).symm
    _ ≤ Real.sqrt ((volume A).toReal * (ν A).toReal) := Real.sqrt_le_sqrt hprod

/-- Upper semicontinuity of the Hellinger square-root integral at a singular limit: if finite
measures `μ_n` converge weakly to `μ` on all bounded continuous functions, with uniformly bounded
total mass, and `μ` has vanishing Lebesgue Radon–Nikodym derivative on a finite-volume measurable
set `B`, then `∫ E in B, Real.sqrt ((μ_n.rnDeriv volume E).toReal) → 0`. -/
theorem tendsto_integral_sqrt_rnDeriv_eq_zero_of_weak {μ_seq : ℕ → Measure ℝ} {μ : Measure ℝ}
    [∀ n, IsFiniteMeasure (μ_seq n)] [IsFiniteMeasure μ]
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ n, (μ_seq n univ).toReal ≤ M)
    (hweak : ∀ φ : ℝ → ℝ, Continuous φ → (∃ C, ∀ t, |φ t| ≤ C) →
      Tendsto (fun n ↦ ∫ t, φ t ∂(μ_seq n)) atTop (𝓝 (∫ t, φ t ∂μ)))
    {B : Set ℝ} (hBm : MeasurableSet B) (hBfin : volume B < ∞)
    (hsing : ∀ᵐ E ∂volume.restrict B, μ.rnDeriv volume E = 0) :
    Tendsto (fun n ↦ ∫ E in B, Real.sqrt (((μ_seq n).rnDeriv volume E).toReal))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hNm, hμsN, hvolNc⟩ := μ.mutuallySingular_singularPart volume
  let B₀ : Set ℝ := B ∩ N ∩ {E | μ.rnDeriv volume E = 0}
  have hB₀m : MeasurableSet B₀ :=
    (hBm.inter hNm).inter (measurableSet_eq_fun (μ.measurable_rnDeriv volume) measurable_const)
  have hB₀_sub : B₀ ⊆ B := inter_subset_left.trans inter_subset_left
  have hμ_B₀ : μ B₀ = 0 := by
    have hdec := μ.haveLebesgueDecomposition_add volume
    conv_lhs => rw [hdec]
    rw [add_apply]
    have h1 : μ.singularPart volume B₀ = 0 :=
      measure_mono_null (inter_subset_left.trans inter_subset_right) hμsN
    have h2 : volume.withDensity (μ.rnDeriv volume) B₀ = 0 := by
      rw [withDensity_apply _ hB₀m]
      exact setLIntegral_eq_zero hB₀m fun E hE ↦ hE.2
    rw [h1, h2, add_zero]
  have hvol_diff0 : volume (B \ B₀) = 0 := by
    have hsub : B \ B₀ ⊆ Nᶜ ∪ (B ∩ {E | μ.rnDeriv volume E ≠ 0}) := by
      intro E ⟨hEB, hnot⟩
      by_cases hEN : E ∈ N
      · right; refine ⟨hEB, fun h0 ↦ hnot ⟨⟨hEB, hEN⟩, h0⟩⟩
      · exact Or.inl hEN
    have h2 : volume (B ∩ {E | μ.rnDeriv volume E ≠ 0}) = 0 := by
      have hm_ne : MeasurableSet {E : ℝ | μ.rnDeriv volume E ≠ 0} :=
        (measurableSet_eq_fun (μ.measurable_rnDeriv volume) measurable_const).compl
      have hrew : volume.restrict B {E : ℝ | μ.rnDeriv volume E ≠ 0} = 0 := by
        simpa [ae_iff] using hsing
      rwa [Measure.restrict_apply hm_ne, inter_comm] at hrew
    exact measure_mono_null hsub (measure_union_null hvolNc h2)
  let δ : ℝ := (ε / 2) ^ 2 / (M + 1)
  have hδ : 0 < δ := by positivity
  have hvol_B₀_lt : volume B₀ < ∞ := (measure_mono hB₀_sub).trans_lt hBfin
  obtain ⟨K, hKB₀, hKc, hKvol⟩ :=
    hB₀m.exists_isCompact_sdiff_lt hvol_B₀_lt.ne (ENNReal.ofReal_pos.mpr hδ).ne'
  have hKB : K ⊆ B := hKB₀.trans hB₀_sub
  have hμK : μ K = 0 := measure_mono_null hKB₀ hμ_B₀
  have hvol_BK : (volume (B \ K)).toReal ≤ δ := by
    have hle : volume (B \ K) ≤ volume (B₀ \ K) + volume (B \ B₀) := by
      refine (measure_mono fun E hE ↦ ?_).trans (measure_union_le _ _)
      by_cases hE0 : E ∈ B₀
      · exact Or.inl ⟨hE0, hE.2⟩
      · exact Or.inr ⟨hE.1, hE0⟩
    rw [hvol_diff0, add_zero] at hle
    exact ENNReal.toReal_le_of_le_ofReal hδ.le (hle.trans_lt hKvol).le
  have hlimsup_K : Tendsto (fun n ↦ ((μ_seq n) K).toReal) atTop (𝓝 0) := by
    by_cases hKne : K.Nonempty
    · rw [Metric.tendsto_atTop]
      intro η hη
      have hφ_lim : Tendsto (fun m : ℕ ↦
          ∫ t, max (0 : ℝ) (1 - ((m : ℝ) + 1) * Metric.infDist t K) ∂μ) atTop (𝓝 (μ K).toReal) := by
        have hconv : ∀ t : ℝ, Tendsto (fun m : ℕ ↦
            max (0 : ℝ) (1 - ((m : ℝ) + 1) * Metric.infDist t K)) atTop
            (𝓝 (K.indicator (1 : ℝ → ℝ) t)) := by
          intro t
          by_cases ht : t ∈ K
          · simp [ht, Metric.infDist_zero_of_mem ht]
          · have hpos : 0 < Metric.infDist t K :=
              (hKc.isClosed.notMem_iff_infDist_pos hKne).mp ht
            have h0 : (fun _ : ℕ ↦ (0 : ℝ)) =ᶠ[atTop]
                (fun m : ℕ ↦ max (0 : ℝ) (1 - ((m : ℝ) + 1) * Metric.infDist t K)) := by
              obtain ⟨N₀, hN₀⟩ := exists_nat_gt (Metric.infDist t K)⁻¹
              filter_upwards [eventually_ge_atTop N₀] with m hm
              have hm' : (Metric.infDist t K)⁻¹ < (m : ℝ) + 1 := by
                have : (N₀ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
                linarith
              have hmul : 1 < ((m : ℝ) + 1) * Metric.infDist t K :=
                (inv_lt_iff_one_lt_mul₀ hpos).mp hm'
              exact (max_eq_left (by linarith)).symm
            simpa [ht] using tendsto_const_nhds.congr' h0
        have htarget : ∫ t, K.indicator (1 : ℝ → ℝ) t ∂μ = (μ K).toReal := by
          simp [integral_indicator_one hKc.measurableSet, Measure.real_def]
        rw [← htarget]
        refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_
          (integrable_const 1) ?_ (ae_of_all _ hconv)
        · intro m
          exact (continuous_const.max (continuous_const.sub
            (continuous_const.mul (Metric.continuous_infDist_pt K)))).aestronglyMeasurable
        · intro m
          refine ae_of_all _ fun t ↦ ?_
          rw [Real.norm_of_nonneg (le_max_left _ _)]
          refine max_le zero_le_one ?_
          have : 0 ≤ ((m : ℝ) + 1) * Metric.infDist t K :=
            mul_nonneg (by positivity) Metric.infDist_nonneg
          linarith
      rw [hμK, ENNReal.toReal_zero] at hφ_lim
      obtain ⟨m, hm⟩ := (hφ_lim.eventually (Iio_mem_nhds (half_pos hη))).exists
      let φ : ℝ → ℝ := fun t ↦ max (0 : ℝ) (1 - ((m : ℝ) + 1) * Metric.infDist t K)
      have hφ_cont : Continuous φ :=
        continuous_const.max (continuous_const.sub
          (continuous_const.mul (Metric.continuous_infDist_pt K)))
      have hφ_le1 : ∀ t, |φ t| ≤ 1 := fun t ↦ by
        rw [abs_of_nonneg (le_max_left _ _)]
        refine max_le zero_le_one ?_
        have : 0 ≤ ((m : ℝ) + 1) * Metric.infDist t K :=
          mul_nonneg (by positivity) Metric.infDist_nonneg
        linarith
      have hφ_lim_n := hweak φ hφ_cont ⟨1, hφ_le1⟩
      obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hφ_lim_n) (η / 2) (half_pos hη)
      refine ⟨N₁, fun n hn ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
      have hle_int : ((μ_seq n) K).toReal ≤ ∫ t, φ t ∂(μ_seq n) := by
        have h1 : ((μ_seq n) K).toReal = ∫ t, K.indicator (1 : ℝ → ℝ) t ∂(μ_seq n) := by
          simp [integral_indicator_one hKc.measurableSet, Measure.real_def]
        rw [h1]
        refine integral_mono (integrable_indicator_iff hKc.measurableSet |>.mpr (integrableOn_const
            (measure_lt_top (μ_seq n) K).ne))
          (Integrable.of_bound hφ_cont.aestronglyMeasurable 1 (ae_of_all _ fun t ↦ by
            simpa [Real.norm_eq_abs] using hφ_le1 t)) fun t ↦ ?_
        by_cases ht : t ∈ K
        · simp [φ, ht, Metric.infDist_zero_of_mem ht]
        · simp [φ, ht]
      have hclose := hN₁ n hn
      rw [Real.dist_eq] at hclose
      have hsub : ∫ t, φ t ∂(μ_seq n) < ∫ t, φ t ∂μ + η / 2 := by
        linarith [(abs_lt.mp hclose).2]
      linarith [hm, hle_int, hsub]
    · simp only [Set.not_nonempty_iff_eq_empty] at hKne
      subst hKne
      simp
  have hK_term : Tendsto (fun n ↦ Real.sqrt ((volume K).toReal * ((μ_seq n) K).toReal))
      atTop (𝓝 0) := by
    have hmul : Tendsto (fun n ↦ (volume K).toReal * ((μ_seq n) K).toReal) atTop (𝓝 0) := by
      simpa using hlimsup_K.const_mul (volume K).toReal
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hmul
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hK_term) (ε / 2) (half_pos hε)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg hBm fun _ _ ↦ Real.sqrt_nonneg _)]
  have hsplit : ∫ E in B, Real.sqrt (((μ_seq n).rnDeriv volume E).toReal) =
      (∫ E in K, Real.sqrt (((μ_seq n).rnDeriv volume E).toReal)) +
      (∫ E in B \ K, Real.sqrt (((μ_seq n).rnDeriv volume E).toReal)) := by
    have hf_int := integrableOn_sqrt_rnDeriv (ν := μ_seq n) hBm hBfin
    have hdisj : Disjoint K (B \ K) := disjoint_sdiff_self_right
    have hunion : K ∪ (B \ K) = B := union_sdiff_cancel hKB
    conv_lhs => rw [← hunion]
    exact setIntegral_union hdisj (hBm.diff hKc.measurableSet)
      (hf_int.mono_set hKB) (hf_int.mono_set sdiff_subset)
  rw [hsplit]
  have h1 : ∫ E in K, Real.sqrt (((μ_seq n).rnDeriv volume E).toReal) < ε / 2 := by
    have hcs := integral_sqrt_rnDeriv_le_sqrt_mul (ν := μ_seq n) hKc.measurableSet
      ((measure_mono hKB).trans_lt hBfin)
    have hsmall := hN₀ n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at hsmall
    exact hcs.trans_lt hsmall
  have h2 : ∫ E in B \ K, Real.sqrt (((μ_seq n).rnDeriv volume E).toReal) ≤ ε / 2 := by
    have hcs := integral_sqrt_rnDeriv_le_sqrt_mul (ν := μ_seq n) (hBm.diff hKc.measurableSet)
      ((measure_mono sdiff_subset).trans_lt hBfin)
    have hmu : ((μ_seq n) (B \ K)).toReal ≤ M :=
      (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))).trans (hbound n)
    have hprod : (volume (B \ K)).toReal * ((μ_seq n) (B \ K)).toReal ≤ (ε / 2) ^ 2 := by
      calc (volume (B \ K)).toReal * ((μ_seq n) (B \ K)).toReal
          ≤ δ * M := mul_le_mul hvol_BK hmu ENNReal.toReal_nonneg hδ.le
        _ ≤ δ * (M + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
        _ = (ε / 2) ^ 2 := by dsimp [δ]; field_simp [(show (0 : ℝ) < M + 1 by linarith).ne']
    exact hcs.trans ((Real.sqrt_le_sqrt hprod).trans_eq (Real.sqrt_sq (half_pos hε).le))
  linarith

end PoissonAndWeakLimits

end Dynamics
