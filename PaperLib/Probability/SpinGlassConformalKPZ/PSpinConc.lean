module

public import PaperLib.Probability.SpinGlassConformalKPZ.MixedPSpin
public import PaperLib.Probability.SpinGlassConformalKPZ.GaussianPoincare

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProductMeasure

/-!
# Mixed $p$-Spin Concentration, Law Invariance, and Weight Truncation

Establishes disorder-law invariance (`IsStandardGaussianDisorder`), $L^2$ truncation convergence,
a uniform-in-$N$ finite-mode truncation sandwich bound, and Gaussian Poincaré variance / $L^1$
concentration for `pSpinRandomFreeEnergy`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

section DisorderInvariance

/-- Under `IsStandardGaussianDisorder P g`, the joint coupling map pushes `P` forward to the
canonical infinite product of standard Gaussians. -/
theorem map_disorder_eq_infinitePi {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g : PSpinCouplingIndex N → Ω → ℝ} (hdis : IsStandardGaussianDisorder P g) :
    P.map (fun ω idx ↦ g idx ω) =
      Measure.infinitePi (fun _ : PSpinCouplingIndex N ↦ gaussianReal 0 1) := by
  have := hdis.1
  have hlaw := hdis.2.2.hasLaw_infinitePi hdis.2.1
    (aemeasurable_pi_iff.mpr fun idx ↦ (hdis.2.1 idx).aemeasurable)
  exact hlaw.map_eq

private lemma aemeasurable_pSpinPartition_infinitePi {N : ℕ} {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β) (h : ℝ) :
    AEMeasurable
      (pSpinPartition β (fun idx (ω : PSpinCouplingIndex N → ℝ) ↦ ω idx) h)
      (Measure.infinitePi (fun _ : PSpinCouplingIndex N ↦ gaussianReal 0 1)) := by
  have hdis := isStandardGaussianDisorder_infinitePi N
  exact Finset.aemeasurable_fun_sum Finset.univ fun σ _ ↦
    Real.measurable_exp.comp_aemeasurable
      ((hasLaw_pSpinHamiltonian hβ hdis σ).aemeasurable.add_const _)

private lemma aemeasurable_pSpinRandomFreeEnergy_infinitePi {N : ℕ} {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β) (h : ℝ) :
    AEMeasurable
      (pSpinRandomFreeEnergy β (fun idx (ω : PSpinCouplingIndex N → ℝ) ↦ ω idx) h)
      (Measure.infinitePi (fun _ : PSpinCouplingIndex N ↦ gaussianReal 0 1)) :=
  (Real.measurable_log.comp_aemeasurable
    (aemeasurable_pSpinPartition_infinitePi hβ h)).const_mul _

/-- Distributional invariance of `pSpinRandomFreeEnergy` under `IsStandardGaussianDisorder`. -/
theorem map_pSpinRandomFreeEnergy_eq_infinitePi {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    {g : PSpinCouplingIndex N → Ω → ℝ} (hdis : IsStandardGaussianDisorder P g) (h : ℝ) :
    P.map (pSpinRandomFreeEnergy β g h) =
      (Measure.infinitePi (fun _ : PSpinCouplingIndex N ↦ gaussianReal 0 1)).map
        (pSpinRandomFreeEnergy β (fun idx ω ↦ ω idx) h) := by
  let Φ : Ω → PSpinCouplingIndex N → ℝ := fun ω idx ↦ g idx ω
  have hΦ : AEMeasurable Φ P := aemeasurable_pi_iff.mpr fun idx ↦ (hdis.2.1 idx).aemeasurable
  have hmap : P.map Φ = Measure.infinitePi (fun _ : PSpinCouplingIndex N ↦ gaussianReal 0 1) :=
    map_disorder_eq_infinitePi hdis
  have hm_inf := aemeasurable_pSpinRandomFreeEnergy_infinitePi (N := N) hβ h
  rw [← hmap] at hm_inf ⊢
  rw [AEMeasurable.map_map_of_aemeasurable hm_inf hΦ]
  rfl

/-- `pSpinFreeEnergy` depends only on the weights `β` and external field `h`, not on the choice of
standard Gaussian disorder space `(Ω, P, g)`. -/
theorem pSpinFreeEnergy_eq_infinitePi {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β) {g : PSpinCouplingIndex N → Ω → ℝ}
    (hdis : IsStandardGaussianDisorder P g) (h : ℝ) :
    pSpinFreeEnergy P β g h =
      pSpinFreeEnergy (Measure.infinitePi (fun _ : PSpinCouplingIndex N ↦ gaussianReal 0 1))
        β (fun idx ω ↦ ω idx) h := by
  let P₀ := Measure.infinitePi (fun _ : PSpinCouplingIndex N ↦ gaussianReal 0 1)
  let g₀ : PSpinCouplingIndex N → (PSpinCouplingIndex N → ℝ) → ℝ := fun idx ω ↦ ω idx
  let Φ : Ω → PSpinCouplingIndex N → ℝ := fun ω idx ↦ g idx ω
  have hΦ : AEMeasurable Φ P := aemeasurable_pi_iff.mpr fun idx ↦ (hdis.2.1 idx).aemeasurable
  have hm_inf : AEStronglyMeasurable (pSpinRandomFreeEnergy β g₀ h) P₀ :=
    (aemeasurable_pSpinRandomFreeEnergy_infinitePi (N := N) hβ h).aestronglyMeasurable
  rw [← integral_pSpinRandomFreeEnergy P β g h, ← integral_pSpinRandomFreeEnergy P₀ β g₀ h]
  have hmap : P.map Φ = P₀ := map_disorder_eq_infinitePi hdis
  rw [← hmap, integral_map hΦ (hmap.symm ▸ hm_inf)]
  rfl

/-- `pSpinOverlapMeasure` is invariant across standard Gaussian disorder realizations. -/
theorem pSpinOverlapMeasure_eq_infinitePi {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β) {g : PSpinCouplingIndex N → Ω → ℝ}
    (hdis : IsStandardGaussianDisorder P g) (h : ℝ) :
    pSpinOverlapMeasure P β g h =
      pSpinOverlapMeasure (Measure.infinitePi (fun _ : PSpinCouplingIndex N ↦ gaussianReal 0 1))
        β (fun idx ω ↦ ω idx) h := by
  let P₀ := Measure.infinitePi (fun _ : PSpinCouplingIndex N ↦ gaussianReal 0 1)
  let g₀ : PSpinCouplingIndex N → (PSpinCouplingIndex N → ℝ) → ℝ := fun idx ω ↦ ω idx
  let Φ : Ω → PSpinCouplingIndex N → ℝ := fun ω idx ↦ g idx ω
  have hdis₀ := isStandardGaussianDisorder_infinitePi N
  have hΦ : AEMeasurable Φ P := aemeasurable_pi_iff.mpr fun idx ↦ (hdis.2.1 idx).aemeasurable
  have hmap : P.map Φ = P₀ := map_disorder_eq_infinitePi hdis
  have hH_ae : ∀ σ : Fin N → Bool, AEMeasurable (pSpinHamiltonian β g₀ σ) P₀ := fun σ ↦
    (hasLaw_pSpinHamiltonian hβ hdis₀ σ).aemeasurable
  let H' : (Fin N → Bool) → (PSpinCouplingIndex N → ℝ) → ℝ := fun σ ↦
    (hH_ae σ).mk (pSpinHamiltonian β g₀ σ)
  have hH'_meas : ∀ σ, Measurable (H' σ) := fun σ ↦ (hH_ae σ).measurable_mk
  have hH'_ae : ∀ᵐ ω ∂P₀, ∀ σ, H' σ ω = pSpinHamiltonian β g₀ σ ω :=
    ae_all_iff.mpr fun σ ↦ (hH_ae σ).ae_eq_mk.symm
  let w' : (PSpinCouplingIndex N → ℝ) → (Fin N → Bool) → ℝ := fun ω σ ↦
    Real.exp (H' σ ω + h * ∑ i : Fin N, isingSpin (σ i)) /
      ∑ τ : Fin N → Bool, Real.exp (H' τ ω + h * ∑ i : Fin N, isingSpin (τ i))
  have hw'_meas : ∀ σ, Measurable fun ω ↦ w' ω σ := fun σ ↦
    (Real.measurable_exp.comp ((hH'_meas σ).add measurable_const)).div
      (Finset.measurable_sum Finset.univ fun τ _ ↦
        Real.measurable_exp.comp ((hH'_meas τ).add measurable_const))
  have hw'_nn : ∀ ω σ, 0 ≤ w' ω σ := fun ω σ ↦
    div_nonneg (Real.exp_pos _).le
      (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).le
  have hw'_sum : ∀ ω, ∑ σ : Fin N → Bool, w' ω σ = 1 := fun ω ↦ by
    simp only [w', ← Finset.sum_div]
    exact div_self (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'
  let G' : (PSpinCouplingIndex N → ℝ) → ProbabilityMeasure (Fin N → Bool) := fun ω ↦
    ⟨(PMF.ofFintype (fun σ ↦ ENNReal.ofReal (w' ω σ)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun σ _ ↦ hw'_nn ω σ, hw'_sum ω,
        ENNReal.ofReal_one])).toMeasure,
      PMF.toMeasure.isProbabilityMeasure _⟩
  have hG'_meas : Measurable G' := by
    classical
    refine Measurable.subtype_mk (Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_)
    have hev : (fun ω ↦ (G' ω : Measure (Fin N → Bool)) s) =
        fun ω ↦ ∑ σ : Fin N → Bool, if σ ∈ s then ENNReal.ofReal (w' ω σ) else 0 := by
      ext ω
      simp only [G', ProbabilityMeasure.coe_mk, PMF.toMeasure_apply_fintype, PMF.ofFintype_apply,
        Set.indicator]
    change Measurable fun ω ↦ (G' ω : Measure (Fin N → Bool)) s
    rw [hev]
    exact Finset.measurable_sum Finset.univ fun σ _ ↦ by
      by_cases hs : σ ∈ s
      · simp only [hs, ↓reduceIte]; exact ENNReal.measurable_ofReal.comp (hw'_meas σ)
      · simp only [hs, ↓reduceIte]; exact measurable_const
  have hmK' : Measurable fun ω ↦
      (Measure.infinitePi fun _ : ℕ ↦ (G' ω : Measure (Fin N → Bool))).map pSpinOverlapArray :=
    (Measure.measurable_map _ measurable_pSpinOverlapArray).comp
      (TauCeti.MeasureTheory.measurable_infinitePi_const.comp hG'_meas)
  have hmK : AEMeasurable (fun ω ↦ (pSpinReplicaMeasure β g₀ h ω).map pSpinOverlapArray) P₀ := by
    refine hmK'.aemeasurable.congr ?_
    filter_upwards [hH'_ae] with ω hω
    have hgibbs : (G' ω : Measure (Fin N → Bool)) = pSpinGibbsMeasure β g₀ h ω := by
      have hw : ∀ σ, w' ω σ = pSpinGibbsWeight β g₀ h ω σ := fun σ ↦ by
        simp [w', pSpinGibbsWeight_def, pSpinPartition_def, hω]
      rw [pSpinGibbsMeasure_def]
      dsimp only [G']
      exact congrArg PMF.toMeasure (PMF.ext fun σ ↦ by simp [w', hw, pSpinGibbsPMF_apply])
    simp only [pSpinReplicaMeasure_def, hgibbs]
  rw [pSpinOverlapMeasure_def, pSpinOverlapMeasure_def]
  change (fun ω ↦ (pSpinReplicaMeasure β g₀ h (Φ ω)).map pSpinOverlapArray) ∘ₘ P =
    (fun ω ↦ (pSpinReplicaMeasure β g₀ h ω).map pSpinOverlapArray) ∘ₘ P₀
  rw [← hmap, Measure.bind_map hΦ (hmap.symm ▸ hmK)]

/-- `pSpinOverlapLaw` depends only on `(N, β, h)`, not on the choice of disorder space `(Ω, P, g)`.
-/
theorem pSpinOverlapLaw_eq_infinitePi {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β) {g : PSpinCouplingIndex N → Ω → ℝ}
    (hdis : IsStandardGaussianDisorder P g) (h : ℝ) :
    pSpinOverlapLaw P β g h =
      pSpinOverlapLaw (Measure.infinitePi (fun _ : PSpinCouplingIndex N ↦ gaussianReal 0 1))
        β (fun idx ω ↦ ω idx) h := by
  have hdis₀ := isStandardGaussianDisorder_infinitePi N
  exact ProbabilityMeasure.toMeasure_injective
    ((pSpinOverlapLaw_toMeasure hβ hdis h).trans
      ((pSpinOverlapMeasure_eq_infinitePi hβ hdis h).trans
        (pSpinOverlapLaw_toMeasure hβ hdis₀ h).symm))

end DisorderInvariance

section Truncation

/-- Weight sequence truncated to interaction orders `p < M + 2` (i.e. `k < M`). -/
def pSpinTruncWeights (M : ℕ) (β : ℕ → ℝ) (p : ℕ) : ℝ :=
  if p < M + 2 then β p else 0

lemma pSpinTruncWeights_def (M : ℕ) (β : ℕ → ℝ) (p : ℕ) :
    pSpinTruncWeights M β p = if p < M + 2 then β p else 0 := rfl

theorem isAdmissiblePSpinWeights_pSpinTruncWeights (M : ℕ) {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β) : IsAdmissiblePSpinWeights (pSpinTruncWeights M β) := by
  obtain ⟨a, ha⟩ := hβ
  have hsum : Summable fun k : ℕ ↦ 2 ^ (k + 2) * (pSpinTruncWeights M β (k + 2)) ^ 2 :=
    ha.summable.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ by
      dsimp only [pSpinTruncWeights]
      split_ifs <;> simp [sq_nonneg]
  exact ⟨_, hsum.hasSum⟩

lemma pSpinHamiltonian_pSpinTruncWeights_eq_partialSum {N : ℕ} {Ω : Type*} (M : ℕ) (β : ℕ → ℝ)
    (g : PSpinCouplingIndex N → Ω → ℝ) (σ : Fin N → Bool) (ω : Ω) :
    pSpinHamiltonian (pSpinTruncWeights M β) g σ ω = pSpinPartialSum β g M σ ω := by
  rw [pSpinHamiltonian_def, pSpinPartialSum_def]
  have hsupp : ∀ k ∉ Finset.range M, pSpinTerm (pSpinTruncWeights M β) g k σ ω = 0 := by
    intro k hk
    rw [Finset.mem_range, not_lt] at hk
    have hnot : ¬ (k + 2 < M + 2) := by omega
    simp [pSpinTerm_def, pSpinTruncWeights, hnot]
  rw [tsum_eq_sum hsupp]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have hlt : k + 2 < M + 2 := by omega
  simp [pSpinTerm_def, pSpinTruncWeights, hlt]

lemma pSpinCovSeries_pSpinTruncWeights_eq {M : ℕ} (β : ℕ → ℝ) (q : ℝ) :
    pSpinCovSeries (pSpinTruncWeights M β) q =
      ∑ k ∈ Finset.range M, (β (k + 2)) ^ 2 * q ^ (k + 2) := by
  rw [pSpinCovSeries_def]
  have hsupp : ∀ k ∉ Finset.range M,
      (pSpinTruncWeights M β (k + 2)) ^ 2 * q ^ (k + 2) = 0 := by
    intro k hk
    rw [Finset.mem_range, not_lt] at hk
    have hnot : ¬ (k + 2 < M + 2) := by omega
    simp [pSpinTruncWeights, hnot]
  rw [tsum_eq_sum hsupp]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have hlt : k + 2 < M + 2 := by omega
  simp [pSpinTruncWeights, hlt]

theorem pSpinCovSeries_pSpinTruncWeights_le_one {M : ℕ} (β : ℕ → ℝ)
    (hβ : IsAdmissiblePSpinWeights β) :
    pSpinCovSeries (pSpinTruncWeights M β) 1 ≤ pSpinCovSeries β 1 := by
  rw [pSpinCovSeries_pSpinTruncWeights_eq, pSpinCovSeries_def]
  exact (hβ.summable_covSeries (by norm_num : |(1 : ℝ)| ≤ 1)).sum_le_tsum (Finset.range M)
    (fun k _ ↦ by positivity)

theorem tendsto_pSpinCovSeries_pSpinTruncWeights {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    {q : ℝ} (hq : |q| ≤ 1) :
    Tendsto (fun M ↦ pSpinCovSeries (pSpinTruncWeights M β) q) atTop (𝓝 (pSpinCovSeries β q)) := by
  simp_rw [pSpinCovSeries_pSpinTruncWeights_eq]
  rw [pSpinCovSeries_def]
  exact (hβ.summable_covSeries hq).hasSum.tendsto_sum_nat

private lemma abs_log_sum_exp_sub_le {S : Type*} [Fintype S] [Nonempty S] (f₁ f₂ : S → ℝ)
    {C : ℝ} (hfg : ∀ σ, |f₁ σ - f₂ σ| ≤ C) :
    |Real.log (∑ σ, Real.exp (f₁ σ)) - Real.log (∑ σ, Real.exp (f₂ σ))| ≤ C := by
  have hpos : ∀ f : S → ℝ, 0 < ∑ σ, Real.exp (f σ) := fun f ↦
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hhalf : ∀ f g : S → ℝ, (∀ σ, f σ - g σ ≤ C) →
      Real.log (∑ σ, Real.exp (f σ)) - Real.log (∑ σ, Real.exp (g σ)) ≤ C := fun f g hle ↦ by
    have hsum : ∑ σ, Real.exp (f σ) ≤ Real.exp C * ∑ σ, Real.exp (g σ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun σ _ ↦ ?_
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [hle σ])
    have hlog := Real.log_le_log (hpos f) hsum
    rw [Real.log_mul (Real.exp_pos C).ne' (hpos g).ne', Real.log_exp] at hlog
    linarith
  exact abs_le.mpr ⟨by linarith [hhalf f₂ f₁ fun σ ↦ by linarith [(abs_le.mp (hfg σ)).1]],
    hhalf f₁ f₂ fun σ ↦ (abs_le.mp (hfg σ)).2⟩

private lemma hasLaw_gaussianReal_memLp_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {v : ℝ≥0} (h : HasLaw X (gaussianReal 0 v) P) : MemLp X 2 P := by
  have hm2 : MemLp (id : ℝ → ℝ) ((2 : ℝ≥0) : ℝ≥0∞) (gaussianReal 0 v) := memLp_id_gaussianReal 2
  rw [← h.map_eq] at hm2; simpa using hm2.comp_of_map h.aemeasurable

/-- `pSpinRandomFreeEnergy β g h` belongs to `L^2(P)` for every admissible `β`. -/
theorem memLp_pSpinRandomFreeEnergy {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β) {g : PSpinCouplingIndex N → Ω → ℝ}
    (hdis : IsStandardGaussianDisorder P g) (h : ℝ) :
    MemLp (pSpinRandomFreeEnergy β g h) 2 P := by
  have := hdis.1
  have haeZ : AEMeasurable (pSpinPartition β g h) P :=
    Finset.aemeasurable_fun_sum Finset.univ fun σ _ ↦
      Real.measurable_exp.comp_aemeasurable
        ((hasLaw_pSpinHamiltonian hβ hdis σ).aemeasurable.add_const _)
  have haeF : AEStronglyMeasurable (pSpinRandomFreeEnergy β g h) P :=
    ((Real.measurable_log.comp_aemeasurable haeZ).const_mul (1 / (N : ℝ))).aestronglyMeasurable
  have hmemH : ∀ σ : Fin N → Bool, MemLp (fun ω ↦ |pSpinHamiltonian β g σ ω|) 2 P := fun σ ↦
    (hasLaw_gaussianReal_memLp_two (hasLaw_pSpinHamiltonian hβ hdis σ)).norm
  have hdom : MemLp (fun ω ↦ (1 / (N : ℝ)) * ((N : ℝ) * Real.log 2 + |h| * (N : ℝ) +
      ∑ τ : Fin N → Bool, |pSpinHamiltonian β g τ ω|)) 2 P := by
    refine (((memLp_const _).add ?_)).const_mul _
    convert memLp_finsetSum' Finset.univ fun τ _ ↦ hmemH τ using 1
    ext ω; simp
  refine hdom.mono haeF (ae_of_all P fun ω ↦ ?_)
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hbound : |Real.log (pSpinPartition β g h ω)| ≤
      (N : ℝ) * Real.log 2 + |h| * (N : ℝ) + ∑ τ : Fin N → Bool, |pSpinHamiltonian β g τ ω| := by
    have hmag : ∀ σ : Fin N → Bool, |h * ∑ i : Fin N, isingSpin (σ i)| ≤ |h| * (N : ℝ) :=
      fun σ ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          ((Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp [abs_isingSpin])) (abs_nonneg _)
    have hHle : ∀ σ : Fin N → Bool,
        |pSpinHamiltonian β g σ ω| ≤ ∑ τ : Fin N → Bool, |pSpinHamiltonian β g τ ω| :=
      fun σ ↦ Finset.single_le_sum (f := fun τ ↦ |pSpinHamiltonian β g τ ω|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ σ)
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · let σ₀ : Fin N → Bool := fun _ ↦ true
      have hlow : pSpinHamiltonian β g σ₀ ω + h * ∑ i : Fin N, isingSpin (σ₀ i) ≤
          Real.log (pSpinPartition β g h ω) :=
        (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _)
          (Finset.single_le_sum (f := fun σ ↦ Real.exp (pSpinHamiltonian β g σ ω +
            h * ∑ i : Fin N, isingSpin (σ i))) (fun _ _ ↦ (Real.exp_pos _).le)
            (Finset.mem_univ σ₀)))
      have hlog2 : 0 ≤ (N : ℝ) * Real.log 2 :=
        mul_nonneg (Nat.cast_nonneg N) (Real.log_nonneg one_le_two)
      linarith [neg_abs_le (pSpinHamiltonian β g σ₀ ω),
        neg_abs_le (h * ∑ i : Fin N, isingSpin (σ₀ i)), hmag σ₀, hHle σ₀]
    · have hupZ : pSpinPartition β g h ω ≤
          (2 : ℝ) ^ N * Real.exp (|h| * (N : ℝ) + ∑ τ, |pSpinHamiltonian β g τ ω|) := by
        refine (Finset.sum_le_sum (g := fun _ ↦
          Real.exp (|h| * (N : ℝ) + ∑ τ, |pSpinHamiltonian β g τ ω|)) fun σ _ ↦
          Real.exp_le_exp.mpr ?_).trans_eq ?_
        · linarith [le_abs_self (pSpinHamiltonian β g σ ω),
            le_abs_self (h * ∑ i : Fin N, isingSpin (σ i)), hmag σ, hHle σ]
        · simp [Finset.card_univ, Fintype.card_pi, Fintype.card_bool]
      have hup := (Real.log_le_log (pSpinPartition_pos β g h ω) hupZ).trans_eq
        ((Real.log_mul (by positivity) (Real.exp_pos _).ne').trans
          (by rw [Real.log_pow, Real.log_exp]))
      linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, pSpinRandomFreeEnergy_def, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 1 / (N : ℝ))]
  calc (1 / (N : ℝ)) * |Real.log (pSpinPartition β g h ω)|
      ≤ (1 / (N : ℝ)) * ((N : ℝ) * Real.log 2 + |h| * (N : ℝ) +
          ∑ τ : Fin N → Bool, |pSpinHamiltonian β g τ ω|) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ ≤ |(1 / (N : ℝ)) * ((N : ℝ) * Real.log 2 + |h| * (N : ℝ) +
          ∑ τ : Fin N → Bool, |pSpinHamiltonian β g τ ω|)| := le_abs_self _

/-- $L^2(P)$ convergence of truncated random free energies `pSpinTruncWeights M β` to `β`. -/
theorem tendsto_eLpNorm_pSpinRandomFreeEnergy_trunc {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    {g : PSpinCouplingIndex N → Ω → ℝ} (hdis : IsStandardGaussianDisorder P g) (h : ℝ) :
    Tendsto (fun M ↦ eLpNorm
      (pSpinRandomFreeEnergy (pSpinTruncWeights M β) g h - pSpinRandomFreeEnergy β g h) 2 P)
      atTop (𝓝 0) := by
  have := hdis.1
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hz : ∀ M, (pSpinRandomFreeEnergy (pSpinTruncWeights M β) g h -
        pSpinRandomFreeEnergy β g h) = 0 := fun M ↦ by ext ω; simp
    simp_rw [hz]
    simp
  have hF := memLp_pSpinRandomFreeEnergy hβ hdis h
  have hFM : ∀ M, MemLp (pSpinRandomFreeEnergy (pSpinTruncWeights M β) g h) 2 P := fun M ↦
    memLp_pSpinRandomFreeEnergy (isAdmissiblePSpinWeights_pSpinTruncWeights M hβ) hdis h
  have hσ_lim : ∀ σ : Fin N → Bool,
      Tendsto (fun M ↦ eLpNorm (pSpinPartialSum β g M σ - pSpinHamiltonian β g σ) 2 P)
        atTop (𝓝 0) := fun σ ↦ tendsto_eLpNorm_pSpinPartialSum_sub hβ hdis σ
  have hsum_lim_s : ∀ s : Finset (Fin N → Bool),
      Tendsto (fun M ↦ ∑ σ ∈ s, eLpNorm (pSpinPartialSum β g M σ - pSpinHamiltonian β g σ) 2 P)
        atTop (𝓝 0) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      simpa using (hσ_lim a).add ih
  have hsum_lim :
      Tendsto (fun M ↦ ENNReal.ofReal (1 / (N : ℝ)) * ∑ σ : Fin N → Bool,
        eLpNorm (pSpinPartialSum β g M σ - pSpinHamiltonian β g σ) 2 P) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (hsum_lim_s Finset.univ) (Or.inr ENNReal.ofReal_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_lim
    (fun _ ↦ bot_le) fun M ↦ ?_
  let G : (Fin N → Bool) → Ω → ℝ := fun σ ω ↦
    (1 / (N : ℝ)) * |pSpinPartialSum β g M σ ω - pSpinHamiltonian β g σ ω|
  have hGm : ∀ σ, AEStronglyMeasurable (G σ) P := fun σ ↦ by
    have hm1 : AEMeasurable (pSpinPartialSum β g M σ) P :=
      (hasLaw_pSpinHamiltonian (isAdmissiblePSpinWeights_pSpinTruncWeights M hβ) hdis
        σ).aemeasurable.congr
        (ae_of_all P fun ω ↦ pSpinHamiltonian_pSpinTruncWeights_eq_partialSum M β g σ ω)
    have hm2 : AEMeasurable (pSpinHamiltonian β g σ) P :=
      (hasLaw_pSpinHamiltonian hβ hdis σ).aemeasurable
    exact (((hm1.sub hm2).norm).const_mul _).aestronglyMeasurable
  have hpw : ∀ ω, ‖(pSpinRandomFreeEnergy (pSpinTruncWeights M β) g h -
        pSpinRandomFreeEnergy β g h) ω‖ ≤ ‖(∑ σ : Fin N → Bool, G σ) ω‖ := fun ω ↦ by
    have hnonneg : 0 ≤ (∑ σ : Fin N → Bool, G σ) ω := by
      rw [Finset.sum_apply]
      exact Finset.sum_nonneg fun σ _ ↦ mul_nonneg (by positivity) (abs_nonneg _)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg hnonneg, Finset.sum_apply]
    simp only [G, ← Finset.mul_sum]
    rw [Pi.sub_apply, pSpinRandomFreeEnergy_def, pSpinRandomFreeEnergy_def, ← mul_sub, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ 1 / (N : ℝ))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine abs_log_sum_exp_sub_le _ _ fun σ ↦ ?_
    rw [pSpinHamiltonian_pSpinTruncWeights_eq_partialSum]
    calc |(pSpinPartialSum β g M σ ω + h * ∑ i : Fin N, isingSpin (σ i)) -
          (pSpinHamiltonian β g σ ω + h * ∑ i : Fin N, isingSpin (σ i))|
        = |pSpinPartialSum β g M σ ω - pSpinHamiltonian β g σ ω| := by ring_nf
      _ ≤ ∑ τ : Fin N → Bool, |pSpinPartialSum β g M τ ω - pSpinHamiltonian β g τ ω| :=
          Finset.single_le_sum (f := fun τ ↦ |pSpinPartialSum β g M τ ω - pSpinHamiltonian β g τ ω|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ σ)
  have hmono := eLpNorm_mono_ae (p := 2) ((hFM M).sub hF).aestronglyMeasurable (ae_of_all P hpw)
  have hsum_le : ∀ s : Finset (Fin N → Bool),
      eLpNorm (∑ σ ∈ s, G σ) 2 P ≤ ∑ σ ∈ s, eLpNorm (G σ) 2 P := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (eLpNorm_add_le (f := G a) (g := ∑ σ ∈ s, G σ) one_le_two).trans
        (add_le_add le_rfl ih)
  refine hmono.trans ((hsum_le Finset.univ).trans_eq ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hsm : AEStronglyMeasurable (pSpinPartialSum β g M σ - pSpinHamiltonian β g σ) P := by
    have hM := (hasLaw_pSpinHamiltonian (isAdmissiblePSpinWeights_pSpinTruncWeights M hβ) hdis
      σ).aemeasurable.congr
      (ae_of_all P fun ω ↦ pSpinHamiltonian_pSpinTruncWeights_eq_partialSum M β g σ ω)
    exact (hM.sub (hasLaw_pSpinHamiltonian hβ hdis σ).aemeasurable).aestronglyMeasurable
  have hcongr : eLpNorm (G σ) 2 P =
      eLpNorm ((1 / (N : ℝ)) • (fun ω ↦ ‖(pSpinPartialSum β g M σ - pSpinHamiltonian β g σ) ω‖))
        2 P := rfl
  rw [hcongr, eLpNorm_const_smul, Real.eNorm_of_nonneg (by positivity), eLpNorm_norm]
  exact hsm

/-- Convergence of truncated quenched free energies `F_N(trunc M β, h) → F_N(β, h)` for fixed `N`.
-/
theorem tendsto_pSpinFreeEnergy_trunc {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β) {g : PSpinCouplingIndex N → Ω → ℝ}
    (hdis : IsStandardGaussianDisorder P g) (h : ℝ) :
    Tendsto (fun M ↦ pSpinFreeEnergy P (pSpinTruncWeights M β) g h) atTop
      (𝓝 (pSpinFreeEnergy P β g h)) := by
  have := hdis.1
  have hF := memLp_pSpinRandomFreeEnergy hβ hdis h
  have hFM : ∀ M, MemLp (pSpinRandomFreeEnergy (pSpinTruncWeights M β) g h) 2 P := fun M ↦
    memLp_pSpinRandomFreeEnergy (isAdmissiblePSpinWeights_pSpinTruncWeights M hβ) hdis h
  have hL2 := tendsto_eLpNorm_pSpinRandomFreeEnergy_trunc hβ hdis h
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := (ENNReal.tendsto_atTop_zero.mp hL2) (ENNReal.ofReal (ε / 2)) (by positivity)
  refine ⟨M₀, fun M hM ↦ ?_⟩
  have hdiff : eLpNorm (pSpinRandomFreeEnergy (pSpinTruncWeights M β) g h -
      pSpinRandomFreeEnergy β g h) 2 P ≤ ENNReal.ofReal (ε / 2) := hM₀ M hM
  have hL1 : eLpNorm (pSpinRandomFreeEnergy (pSpinTruncWeights M β) g h -
      pSpinRandomFreeEnergy β g h) 1 P ≤
      eLpNorm (pSpinRandomFreeEnergy (pSpinTruncWeights M β) g h -
        pSpinRandomFreeEnergy β g h) 2 P := by
    have hp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (one_le_two : (1 : ℝ≥0∞) ≤ 2)
      ((hFM M).sub hF).aestronglyMeasurable
    simpa using hp
  have hlint : ∫⁻ ω, ‖pSpinRandomFreeEnergy (pSpinTruncWeights M β) g h ω -
      pSpinRandomFreeEnergy β g h ω‖ₑ ∂P ≤ ENNReal.ofReal (ε / 2) := by
    have h1 := hL1.trans hdiff
    rwa [eLpNorm_one_eq_lintegral_eNorm ((hFM M).sub hF).aestronglyMeasurable] at h1
  have hint : Integrable (fun ω ↦ pSpinRandomFreeEnergy (pSpinTruncWeights M β) g h ω -
      pSpinRandomFreeEnergy β g h ω) P :=
    ((hFM M).integrable one_le_two).sub (hF.integrable one_le_two)
  rw [Real.dist_eq, ← integral_pSpinRandomFreeEnergy, ← integral_pSpinRandomFreeEnergy,
    ← integral_sub ((hFM M).integrable one_le_two) (hF.integrable one_le_two)]
  have hnorm_le : ‖∫ ω, (pSpinRandomFreeEnergy (pSpinTruncWeights M β) g h ω -
      pSpinRandomFreeEnergy β g h ω) ∂P‖ ≤
      ∫ ω, ‖pSpinRandomFreeEnergy (pSpinTruncWeights M β) g h ω -
        pSpinRandomFreeEnergy β g h ω‖ ∂P := norm_integral_le_integral_norm _
  have hint_le : ∫ ω, ‖pSpinRandomFreeEnergy (pSpinTruncWeights M β) g h ω -
      pSpinRandomFreeEnergy β g h ω‖ ∂P ≤ ε / 2 := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ ε / 2),
      ofReal_integral_norm_eq_lintegral_eNorm hint]
    exact hlint
  rw [Real.norm_eq_abs] at hnorm_le
  linarith

end Truncation

section PoincareConcentration

private abbrev TruncCouplingIdx (N M : ℕ) : Type := Σ k : Fin M, (Fin (k.1 + 2) → Fin N)

private lemma map_truncCoupling_eq_pi (N M : ℕ) :
    (Measure.infinitePi (fun _ : PSpinCouplingIndex N ↦ gaussianReal 0 1)).map
        (fun (ω : PSpinCouplingIndex N → ℝ) (p : TruncCouplingIdx N M) ↦ ω ⟨p.1.1, p.2⟩) =
      Measure.pi (fun _ : TruncCouplingIdx N M ↦ gaussianReal 0 1) := by
  let P₀ := Measure.infinitePi (fun _ : PSpinCouplingIndex N ↦ gaussianReal 0 1)
  have hemb : Function.Injective (fun p : TruncCouplingIdx N M ↦ (⟨p.1.1, p.2⟩ :
      PSpinCouplingIndex N)) := by
    rintro ⟨⟨k₁, hk₁⟩, idx₁⟩ ⟨⟨k₂, hk₂⟩, idx₂⟩ h
    obtain ⟨rfl, hidx⟩ := Sigma.mk.inj h
    obtain rfl := eq_of_heq hidx
    rfl
  have hind : iIndepFun (fun (p : TruncCouplingIdx N M) (ω : PSpinCouplingIndex N → ℝ) ↦
      ω ⟨p.1.1, p.2⟩) P₀ :=
    (iIndepFun_infinitePi (X := fun (_ : PSpinCouplingIndex N) (x : ℝ) ↦ x)
      fun _ ↦ measurable_id).precomp hemb
  rw [hind.map_fun_eq_pi_map fun p ↦
    (measurable_pi_apply (⟨p.1.1, p.2⟩ : PSpinCouplingIndex N)).aemeasurable]
  congr 1; funext p
  exact Measure.infinitePi_map_eval (fun _ : PSpinCouplingIndex N ↦ gaussianReal 0 1)
    ⟨p.1.1, p.2⟩

private lemma variance_pSpinRandomFreeEnergy_trunc_le {N : ℕ} (hN : 1 ≤ N) (M : ℕ) (β : ℕ → ℝ)
    (h : ℝ) :
    variance (pSpinRandomFreeEnergy (pSpinTruncWeights M β)
        (fun idx (ω : PSpinCouplingIndex N → ℝ) ↦ ω idx) h)
        (Measure.infinitePi (fun _ : PSpinCouplingIndex N ↦ gaussianReal 0 1)) ≤
      pSpinCovSeries (pSpinTruncWeights M β) 1 / (N : ℝ) := by
  classical
  let P₀ := Measure.infinitePi (fun _ : PSpinCouplingIndex N ↦ gaussianReal 0 1)
  let g₀ : PSpinCouplingIndex N → (PSpinCouplingIndex N → ℝ) → ℝ := fun idx ω ↦ ω idx
  let μ := Measure.pi (fun _ : TruncCouplingIdx N M ↦ gaussianReal 0 1)
  let Φ : (PSpinCouplingIndex N → ℝ) → (TruncCouplingIdx N M → ℝ) := fun ω p ↦ ω ⟨p.1.1, p.2⟩
  let b : (Fin N → Bool) → ℝ := fun σ ↦ h * ∑ i : Fin N, isingSpin (σ i)
  let c : TruncCouplingIdx N M → (Fin N → Bool) → ℝ := fun p σ ↦
    (β (p.1.1 + 2) / (N : ℝ) ^ (((p.1.1 + 1 : ℕ) : ℝ) / 2)) *
      ∏ r : Fin (p.1.1 + 2), isingSpin (σ (p.2 r))
  let Fπ : (TruncCouplingIdx N M → ℝ) → ℝ := fun v ↦
    Real.log (∑ σ : Fin N → Bool, Real.exp (b σ + ∑ p : TruncCouplingIdx N M, v p * c p σ))
  have hZ_eq : (fun ω ↦ Real.log (pSpinPartition (pSpinTruncWeights M β) g₀ h ω)) = Fπ ∘ Φ := by
    ext ω
    dsimp only [Function.comp_apply, Fπ, Φ]
    rw [pSpinPartition_def]
    congr 1
    refine Finset.sum_congr rfl fun σ _ ↦ congrArg Real.exp ?_
    rw [pSpinHamiltonian_pSpinTruncWeights_eq_partialSum, pSpinPartialSum_def]
    have hsum : ∑ p : TruncCouplingIdx N M, ω ⟨p.1.1, p.2⟩ * c p σ =
        ∑ k ∈ Finset.range M, pSpinTerm β g₀ k σ ω := by
      rw [Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pSpinTerm_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      dsimp only [c, g₀]
      ring
    rw [hsum]; ring
  have hpoinc : variance Fπ μ ≤ ∑ p : TruncCouplingIdx N M, ‖c p‖ ^ 2 :=
    variance_logSumExp_linear_le b c
  have hnorm_sum : ∑ p : TruncCouplingIdx N M, ‖c p‖ ^ 2 ≤
      (N : ℝ) * pSpinCovSeries (pSpinTruncWeights M β) 1 := by
    have hnorm_le (p : TruncCouplingIdx N M) :
        ‖c p‖ ^ 2 ≤ (β (p.1.1 + 2)) ^ 2 / (N : ℝ) ^ (p.1.1 + 1) := by
      have hbd : ‖c p‖ ≤ |β (p.1.1 + 2)| / (N : ℝ) ^ (((p.1.1 + 1 : ℕ) : ℝ) / 2) := by
        rw [pi_norm_le_iff_of_nonneg (by positivity)]
        intro σ
        dsimp only [c]
        rw [Real.norm_eq_abs, abs_mul, abs_div,
          abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _), Finset.abs_prod]
        simp [abs_isingSpin]
      have hsq := pow_le_pow_left₀ (norm_nonneg (c p)) hbd 2
      refine hsq.trans_eq ?_
      rw [div_pow, sq_abs]
      congr 1
      rw [← Real.rpow_natCast ((N : ℝ) ^ (((p.1.1 + 1 : ℕ) : ℝ) / 2)) 2, Nat.cast_ofNat,
        ← Real.rpow_mul (Nat.cast_nonneg N), div_mul_cancel₀ _ two_ne_zero, Real.rpow_natCast]
    calc ∑ p : TruncCouplingIdx N M, ‖c p‖ ^ 2
        ≤ ∑ p : TruncCouplingIdx N M, (β (p.1.1 + 2)) ^ 2 / (N : ℝ) ^ (p.1.1 + 1) :=
          Finset.sum_le_sum fun p _ ↦ hnorm_le p
      _ = ∑ k : Fin M, (N : ℝ) ^ (k.1 + 2) * ((β (k.1 + 2)) ^ 2 / (N : ℝ) ^ (k.1 + 1)) := by
          rw [Fintype.sum_sigma]
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ k : Fin M, (N : ℝ) * (β (k.1 + 2)) ^ 2 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rw [pow_succ' (N : ℝ) (k.1 + 1)]
          field_simp [pow_ne_zero _ hN0]
      _ = (N : ℝ) * pSpinCovSeries (pSpinTruncWeights M β) 1 := by
          rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (f := fun k ↦ (β (k + 2)) ^ 2),
            pSpinCovSeries_pSpinTruncWeights_eq]
          simp
  have hvarZ : variance (fun ω ↦ Real.log (pSpinPartition (pSpinTruncWeights M β) g₀ h ω)) P₀ =
      variance Fπ μ := by
    have hΦm : Measurable Φ := measurable_pi_iff.mpr fun p : TruncCouplingIdx N M ↦
      measurable_pi_apply (⟨p.1.1, p.2⟩ : PSpinCouplingIndex N)
    have hFm : Measurable Fπ := by
      refine Continuous.measurable (Continuous.log (continuous_finsetSum Finset.univ fun σ _ ↦
        Real.continuous_exp.comp (continuous_const.add (continuous_finsetSum Finset.univ
          fun p _ ↦ (continuous_apply p).mul continuous_const))) fun v ↦
        (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne')
    rw [hZ_eq, ← variance_id_map (hFm.comp hΦm).aemeasurable,
      ← Measure.map_map hFm hΦm, map_truncCoupling_eq_pi, variance_id_map hFm.aemeasurable]
  rw [show pSpinRandomFreeEnergy (pSpinTruncWeights M β) g₀ h =
      fun ω ↦ (1 / (N : ℝ)) * Real.log (pSpinPartition (pSpinTruncWeights M β) g₀ h ω) from rfl,
    variance_const_mul, hvarZ]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  calc (1 / (N : ℝ)) ^ 2 * variance Fπ μ
      ≤ (1 / (N : ℝ)) ^ 2 * ((N : ℝ) * pSpinCovSeries (pSpinTruncWeights M β) 1) :=
        mul_le_mul_of_nonneg_left (hpoinc.trans hnorm_sum) (sq_nonneg _)
    _ = pSpinCovSeries (pSpinTruncWeights M β) 1 / (N : ℝ) := by
        field_simp [hNpos.ne']

/-- Gaussian Poincaré variance bound for `pSpinRandomFreeEnergy`: for all `N ≥ 1` and admissible
weights `β`, `Var[F_N] ≤ ξ(1) / N`. -/
theorem variance_pSpinRandomFreeEnergy_le {N : ℕ} (hN : 1 ≤ N) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    {g : PSpinCouplingIndex N → Ω → ℝ} (hdis : IsStandardGaussianDisorder P g) (h : ℝ) :
    variance (pSpinRandomFreeEnergy β g h) P ≤ pSpinCovSeries β 1 / (N : ℝ) := by
  have := hdis.1
  let P₀ := Measure.infinitePi (fun _ : PSpinCouplingIndex N ↦ gaussianReal 0 1)
  let g₀ : PSpinCouplingIndex N → (PSpinCouplingIndex N → ℝ) → ℝ := fun idx ω ↦ ω idx
  have hdis₀ := isStandardGaussianDisorder_infinitePi N
  have hF_mem : MemLp (pSpinRandomFreeEnergy β g h) 2 P :=
    memLp_pSpinRandomFreeEnergy hβ hdis h
  have hvar_eq : variance (pSpinRandomFreeEnergy β g h) P =
      variance (pSpinRandomFreeEnergy β g₀ h) P₀ := by
    rw [← variance_id_map hF_mem.aemeasurable, map_pSpinRandomFreeEnergy_eq_infinitePi hβ hdis h,
      variance_id_map (aemeasurable_pSpinRandomFreeEnergy_infinitePi hβ h)]
  rw [hvar_eq]
  have hF0_mem : MemLp (pSpinRandomFreeEnergy β g₀ h) 2 P₀ :=
    memLp_pSpinRandomFreeEnergy hβ hdis₀ h
  have hFM_mem : ∀ M, MemLp (pSpinRandomFreeEnergy (pSpinTruncWeights M β) g₀ h) 2 P₀ := fun M ↦
    memLp_pSpinRandomFreeEnergy (isAdmissiblePSpinWeights_pSpinTruncWeights M hβ) hdis₀ h
  have hL2 := tendsto_eLpNorm_pSpinRandomFreeEnergy_trunc hβ hdis₀ h
  have hFE_lim := tendsto_pSpinFreeEnergy_trunc hβ hdis₀ h
  let C : ℝ := pSpinCovSeries β 1 / (N : ℝ)
  have hC_nn : 0 ≤ C := div_nonneg (pSpinCovSeries_one_nonneg β) (Nat.cast_nonneg N)
  have heLp_var (X : (PSpinCouplingIndex N → ℝ) → ℝ) (hXm : MemLp X 2 P₀) :
      (eLpNorm (fun ω ↦ X ω - P₀[X]) 2 P₀) ^ 2 = evariance X P₀ := by
    change eLpNorm (X - fun _ ↦ P₀[X]) 2 P₀ ^ 2 = evariance X P₀
    rw [evariance, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (hXm.sub <| memLp_const P₀[X]).aestronglyMeasurable, ← ENNReal.rpow_two]
    simp only [ENNReal.toReal_ofNat, one_div]
    rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
    simp_rw [ENNReal.rpow_two]; rfl
  have hbound_eLp : ∀ M,
      eLpNorm (fun ω ↦ pSpinRandomFreeEnergy β g₀ h ω - P₀[pSpinRandomFreeEnergy β g₀ h]) 2 P₀ ≤
      eLpNorm (pSpinRandomFreeEnergy β g₀ h - pSpinRandomFreeEnergy (pSpinTruncWeights M β) g₀ h)
        2 P₀ +
      ENNReal.ofReal (Real.sqrt C) +
      ENNReal.ofReal |P₀[pSpinRandomFreeEnergy (pSpinTruncWeights M β) g₀ h] -
        P₀[pSpinRandomFreeEnergy β g₀ h]| := fun M ↦ by
    let F := pSpinRandomFreeEnergy β g₀ h
    let FM := pSpinRandomFreeEnergy (pSpinTruncWeights M β) g₀ h
    have hsplit : (fun ω ↦ F ω - P₀[F]) =
        (F - FM) + ((fun ω ↦ FM ω - P₀[FM]) + (fun _ ↦ P₀[FM] - P₀[F])) := by
      ext ω; simp [Pi.add_apply]
    have h1 := eLpNorm_add_le (f := F - FM)
      (g := (fun ω ↦ FM ω - P₀[FM]) + (fun _ ↦ P₀[FM] - P₀[F])) (p := 2) (μ := P₀) one_le_two
    have h2 := eLpNorm_add_le (f := fun ω ↦ FM ω - P₀[FM])
      (g := fun _ ↦ P₀[FM] - P₀[F]) (p := 2) (μ := P₀) one_le_two
    rw [← hsplit] at h1
    have hvar_M : eLpNorm (fun ω ↦ FM ω - P₀[FM]) 2 P₀ ≤ ENNReal.ofReal (Real.sqrt C) := by
      have hvar_le : Var[FM; P₀] ≤ C :=
        (variance_pSpinRandomFreeEnergy_trunc_le hN M β h).trans
          (div_le_div_of_nonneg_right (pSpinCovSeries_pSpinTruncWeights_le_one β hβ)
            (Nat.cast_nonneg N))
      have hev_le : (eLpNorm (fun ω ↦ FM ω - P₀[FM]) 2 P₀) ^ 2 ≤
          ENNReal.ofReal (Real.sqrt C) ^ 2 := by
        rw [heLp_var FM (hFM_mem M), ← ofReal_variance (hFM_mem M),
          ← ENNReal.ofReal_pow (Real.sqrt_nonneg C), Real.sq_sqrt hC_nn]
        exact ENNReal.ofReal_le_ofReal hvar_le
      have hpow := ENNReal.rpow_le_rpow hev_le (by positivity : (0 : ℝ) ≤ 1 / 2)
      simpa only [← ENNReal.rpow_natCast, Nat.cast_ofNat, ← ENNReal.rpow_mul,
        mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one] using hpow
    have hconst_M : eLpNorm (fun _ : PSpinCouplingIndex N → ℝ ↦ P₀[FM] - P₀[F]) 2 P₀ =
        ENNReal.ofReal |P₀[FM] - P₀[F]| := by
      rw [eLpNorm_const' _ (by norm_num) (by norm_num), measure_univ, ENNReal.one_rpow,
        mul_one, ← Real.norm_eq_abs, ofReal_norm]
    have h2' := h2.trans (add_le_add hvar_M hconst_M.le)
    refine h1.trans (le_trans (add_le_add le_rfl h2') ?_)
    rw [add_assoc]
  have hrhs_lim : Tendsto (fun M ↦
      eLpNorm (pSpinRandomFreeEnergy β g₀ h - pSpinRandomFreeEnergy (pSpinTruncWeights M β) g₀ h)
        2 P₀ +
      ENNReal.ofReal (Real.sqrt C) +
      ENNReal.ofReal |P₀[pSpinRandomFreeEnergy (pSpinTruncWeights M β) g₀ h] -
        P₀[pSpinRandomFreeEnergy β g₀ h]|) atTop (𝓝 (ENNReal.ofReal (Real.sqrt C))) := by
    have hL2_symm : Tendsto (fun M ↦
        eLpNorm (pSpinRandomFreeEnergy β g₀ h - pSpinRandomFreeEnergy (pSpinTruncWeights M β) g₀ h)
          2 P₀) atTop (𝓝 0) := by
      refine hL2.congr fun M ↦ ?_
      rw [show pSpinRandomFreeEnergy β g₀ h - pSpinRandomFreeEnergy (pSpinTruncWeights M β) g₀ h =
        -(pSpinRandomFreeEnergy (pSpinTruncWeights M β) g₀ h - pSpinRandomFreeEnergy β g₀ h) by
          ring, eLpNorm_neg]
    have habs_lim : Tendsto (fun M ↦ ENNReal.ofReal
        |P₀[pSpinRandomFreeEnergy (pSpinTruncWeights M β) g₀ h] -
          P₀[pSpinRandomFreeEnergy β g₀ h]|) atTop (𝓝 0) := by
      have h0 : Tendsto (fun M ↦ |P₀[pSpinRandomFreeEnergy (pSpinTruncWeights M β) g₀ h] -
          P₀[pSpinRandomFreeEnergy β g₀ h]|) atTop (𝓝 0) := by
        simpa [integral_pSpinRandomFreeEnergy, P₀, g₀] using
          (hFE_lim.sub_const (pSpinFreeEnergy P₀ β g₀ h)).abs
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp h0
    simpa using (hL2_symm.add tendsto_const_nhds).add habs_lim
  have heLp_le :
      eLpNorm (fun ω ↦ pSpinRandomFreeEnergy β g₀ h ω - P₀[pSpinRandomFreeEnergy β g₀ h]) 2 P₀ ≤
        ENNReal.ofReal (Real.sqrt C) :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hrhs_lim (Eventually.of_forall hbound_eLp)
  have hev_le : evariance (pSpinRandomFreeEnergy β g₀ h) P₀ ≤ ENNReal.ofReal C := by
    rw [← heLp_var (pSpinRandomFreeEnergy β g₀ h) hF0_mem]
    calc (eLpNorm (fun ω ↦ pSpinRandomFreeEnergy β g₀ h ω -
            P₀[pSpinRandomFreeEnergy β g₀ h]) 2 P₀) ^ 2
        ≤ (ENNReal.ofReal (Real.sqrt C)) ^ 2 := by gcongr
      _ = ENNReal.ofReal C := by
        rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg C), Real.sq_sqrt hC_nn]
  change (evariance (pSpinRandomFreeEnergy β g₀ h) P₀).toReal ≤ C
  rw [← ENNReal.toReal_ofReal hC_nn]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hev_le

/-- $L^1(P)$ concentration bound for `pSpinRandomFreeEnergy`: for `N ≥ 1` and admissible `β`,
`E[|F_N - E[F_N]|] ≤ √(ξ(1) / N)`. -/
theorem integral_abs_pSpinRandomFreeEnergy_sub_le {N : ℕ} (hN : 1 ≤ N) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    {g : PSpinCouplingIndex N → Ω → ℝ} (hdis : IsStandardGaussianDisorder P g) (h : ℝ) :
    ∫ ω, |pSpinRandomFreeEnergy β g h ω - pSpinFreeEnergy P β g h| ∂P ≤
      Real.sqrt (pSpinCovSeries β 1 / (N : ℝ)) := by
  have := hdis.1
  have hF := memLp_pSpinRandomFreeEnergy hβ hdis h
  have hvar := variance_pSpinRandomFreeEnergy_le hN hβ hdis h
  let Y : Ω → ℝ := fun ω ↦ pSpinRandomFreeEnergy β g h ω - pSpinFreeEnergy P β g h
  have hYm : MemLp Y 2 P := hF.sub (memLp_const _)
  have hY_int : Integrable (fun ω ↦ |Y ω|) P := (hYm.integrable one_le_two).norm
  have hY2_int : Integrable (fun ω ↦ Y ω ^ 2) P := hYm.integrable_sq
  have hY2_eq : ∫ ω, Y ω ^ 2 ∂P = Var[pSpinRandomFreeEnergy β g h; P] := by
    rw [variance_eq_integral hF.aemeasurable, integral_pSpinRandomFreeEnergy]
  have hc_step : ∀ c : ℝ, 0 < c →
      ∫ ω, |Y ω| ∂P ≤ (Var[pSpinRandomFreeEnergy β g h; P] / c + c) / 2 := fun c hc ↦ by
    have hpw : ∀ ω, |Y ω| ≤ (Y ω ^ 2 / c + c) / 2 := fun ω ↦ by
      have hsq : 0 ≤ (|Y ω| - c) ^ 2 := sq_nonneg _
      have hsub : 2 * c * |Y ω| ≤ Y ω ^ 2 + c ^ 2 := by
        nlinarith [sq_abs (Y ω)]
      calc |Y ω| = (2 * c * |Y ω|) / (2 * c) := by field_simp [hc.ne']
        _ ≤ (Y ω ^ 2 + c ^ 2) / (2 * c) := div_le_div_of_nonneg_right hsub (by positivity)
        _ = (Y ω ^ 2 / c + c) / 2 := by field_simp [hc.ne']
    have hintR : Integrable (fun ω ↦ (Y ω ^ 2 / c + c) / 2) P :=
      ((hY2_int.div_const c).add (integrable_const c)).div_const 2
    have hle := integral_mono hY_int hintR hpw
    rw [integral_div, integral_add (hY2_int.div_const c) (integrable_const c), integral_div,
      integral_const, probReal_univ, one_smul, hY2_eq] at hle
    exact hle
  by_cases hpos : 0 < Real.sqrt (pSpinCovSeries β 1 / (N : ℝ))
  · refine (hc_step _ hpos).trans ?_
    have hsq : Real.sqrt (pSpinCovSeries β 1 / (N : ℝ)) ^ 2 = pSpinCovSeries β 1 / (N : ℝ) :=
      Real.sq_sqrt (div_nonneg (pSpinCovSeries_one_nonneg β) (Nat.cast_nonneg N))
    let r : ℝ := Real.sqrt (pSpinCovSeries β 1 / (N : ℝ))
    calc (Var[pSpinRandomFreeEnergy β g h; P] / r + r) / 2
        ≤ (r ^ 2 / r + r) / 2 := by
          gcongr
          exact hvar.trans_eq hsq.symm
      _ = r := by
          rw [sq, mul_div_cancel_right₀ _ hpos.ne']
          ring
  · have hzero : Real.sqrt (pSpinCovSeries β 1 / (N : ℝ)) = 0 :=
      le_antisymm (not_lt.mp hpos) (Real.sqrt_nonneg _)
    have hξ0 : pSpinCovSeries β 1 / (N : ℝ) = 0 := by
      rw [← Real.sq_sqrt (div_nonneg (pSpinCovSeries_one_nonneg β) (Nat.cast_nonneg N)), hzero,
        zero_pow two_ne_zero]
    have hvar0 : Var[pSpinRandomFreeEnergy β g h; P] = 0 :=
      le_antisymm (hvar.trans_eq hξ0) (variance_nonneg _ _)
    rw [hzero]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hle := hc_step (2 * ε) (by positivity)
    rw [hvar0, zero_div, zero_add] at hle
    linarith

end PoincareConcentration

section UniformTruncationBound

private abbrev TailCouplingIdx (N M M' : ℕ) : Type :=
  Σ k : Fin (M' - M), (Fin ((M + k.1) + 2) → Fin N)

private lemma map_head_tail_eq_prod (N : ℕ) {M M' : ℕ} (_hMM' : M ≤ M') :
    (Measure.infinitePi (fun _ : PSpinCouplingIndex N ↦ gaussianReal 0 1)).map
        (fun ω : PSpinCouplingIndex N → ℝ ↦
          ((fun p : TruncCouplingIdx N M ↦ ω ⟨p.1.1, p.2⟩),
           (fun q : TailCouplingIdx N M M' ↦ ω ⟨M + q.1.1, q.2⟩))) =
      (Measure.pi (fun _ : TruncCouplingIdx N M ↦ gaussianReal 0 1)).prod
        (Measure.pi (fun _ : TailCouplingIdx N M M' ↦ gaussianReal 0 1)) := by
  let P₀ := Measure.infinitePi (fun _ : PSpinCouplingIndex N ↦ gaussianReal 0 1)
  let ι := TruncCouplingIdx N M ⊕ TailCouplingIdx N M M'
  let emb : ι → PSpinCouplingIndex N :=
    Sum.elim (fun p ↦ ⟨p.1.1, p.2⟩) (fun q ↦ ⟨M + q.1.1, q.2⟩)
  have hemb : Function.Injective emb := by
    rintro (⟨⟨k₁, hk₁⟩, idx₁⟩ | ⟨⟨k₁, hk₁⟩, idx₁⟩)
      (⟨⟨k₂, hk₂⟩, idx₂⟩ | ⟨⟨k₂, hk₂⟩, idx₂⟩) h
    · obtain ⟨rfl, hidx⟩ := Sigma.mk.inj h; obtain rfl := eq_of_heq hidx; rfl
    · simp only [emb, Sum.elim_inl, Sum.elim_inr] at h
      exfalso; have := (Sigma.mk.inj h).1; omega
    · simp only [emb, Sum.elim_inr, Sum.elim_inl] at h
      exfalso; have := (Sigma.mk.inj h).1; omega
    · simp only [emb, Sum.elim_inr] at h
      obtain ⟨hk, hidx⟩ := Sigma.mk.inj h
      have hk12 : k₁ = k₂ := Nat.add_left_cancel hk
      subst hk12
      obtain rfl := eq_of_heq hidx
      rfl
  have hind : iIndepFun (fun (i : ι) (ω : PSpinCouplingIndex N → ℝ) ↦ ω (emb i)) P₀ :=
    (iIndepFun_infinitePi (X := fun (_ : PSpinCouplingIndex N) (x : ℝ) ↦ x)
      fun _ ↦ measurable_id).precomp hemb
  have hpi : P₀.map (fun ω i ↦ ω (emb i)) = Measure.pi (fun _ : ι ↦ gaussianReal 0 1) := by
    rw [hind.map_fun_eq_pi_map fun i ↦ (measurable_pi_apply (emb i)).aemeasurable]
    congr 1; funext i
    exact Measure.infinitePi_map_eval (fun _ : PSpinCouplingIndex N ↦ gaussianReal 0 1) (emb i)
  have hmp := measurePreserving_sumPiEquivProdPi (fun _ : ι ↦ gaussianReal 0 1)
  have heq_map : (fun ω : PSpinCouplingIndex N → ℝ ↦
      ((fun p : TruncCouplingIdx N M ↦ ω ⟨p.1.1, p.2⟩),
       (fun q : TailCouplingIdx N M M' ↦ ω ⟨M + q.1.1, q.2⟩))) =
      (MeasurableEquiv.sumPiEquivProdPi fun _ : ι ↦ ℝ) ∘ (fun ω i ↦ ω (emb i)) := by
    ext ω <;> rfl
  have hm1 : Measurable (fun ω : PSpinCouplingIndex N → ℝ ↦ fun i : ι ↦ ω (emb i)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (emb i)
  rw [heq_map, ← Measure.map_map (MeasurableEquiv.measurable _) hm1, hpi, hmp.map_eq]

private lemma integral_eval_pi_gaussianReal {ι : Type*} [Fintype ι] (q : ι) :
    ∫ v : ι → ℝ, v q ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) = 0 := by
  have hmp := measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) q
  have hm := integral_map (μ := Measure.pi fun _ : ι ↦ gaussianReal 0 1)
    (φ := fun v : ι → ℝ ↦ v q) (f := id)
    (measurable_pi_apply q).aemeasurable continuous_id.aestronglyMeasurable
  simp only [id_eq] at hm
  rw [← hm, hmp.map_eq, integral_id_gaussianReal]

private lemma integral_exp_linear_pi_gaussianReal {ι : Type*} [Fintype ι] (c : ι → ℝ) :
    Integrable (fun v : ι → ℝ ↦ Real.exp (∑ q : ι, c q * v q))
        (Measure.pi fun _ : ι ↦ gaussianReal 0 1) ∧
      ∫ v : ι → ℝ, Real.exp (∑ q : ι, c q * v q)
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) =
        Real.exp ((1 / 2 : ℝ) * ∑ q : ι, (c q) ^ 2) := by
  let μ := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  let f : ι → ℝ → ℝ := fun q x ↦ Real.exp (c q * x)
  have hf_int : ∀ q, Integrable (f q) (gaussianReal 0 1) := fun q ↦
    integrable_exp_mul_gaussianReal (c q)
  have heq : (fun v : ι → ℝ ↦ Real.exp (∑ q : ι, c q * v q)) =
      fun v ↦ ∏ q : ι, f q (v q) := by
    ext v; rw [Real.exp_sum]
  rw [heq]
  have hint_prod : Integrable (fun v : ι → ℝ ↦ ∏ q : ι, f q (v q)) μ :=
    Integrable.fintype_prod hf_int
  have hval : ∫ v : ι → ℝ, ∏ q : ι, f q (v q) ∂μ = ∏ q : ι, ∫ x, f q x ∂(gaussianReal 0 1) :=
    integral_fintype_prod_eq_prod f
  refine ⟨hint_prod, ?_⟩
  rw [hval]
  have hterm : ∀ q : ι,
      ∫ x, f q x ∂(gaussianReal 0 1) = Real.exp ((1 / 2 : ℝ) * (c q) ^ 2) := fun q ↦ by
    have hm := congr_fun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) (c q)
    simp only [mgf, zero_mul, zero_add, NNReal.coe_one, one_mul] at hm
    convert hm using 2; ring
  simp_rw [hterm, ← Real.exp_sum, ← Finset.mul_sum]

private lemma log_weighted_sum_exp_ge {S : Type*} [Fintype S] (w X : S → ℝ)
    (hw_nn : ∀ σ, 0 ≤ w σ) (hw_sum : ∑ σ : S, w σ = 1) :
    ∑ σ : S, w σ * X σ ≤ Real.log (∑ σ : S, w σ * Real.exp (X σ)) := by
  let m : ℝ := ∑ σ : S, w σ * X σ
  have hge : 1 ≤ ∑ σ : S, w σ * Real.exp (X σ - m) := by
    calc (1 : ℝ) = ∑ σ : S, w σ * (1 + (X σ - m)) := by
          simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            mul_one, hw_sum, ← Finset.sum_mul, hw_sum]
          dsimp only [m]
          ring
      _ ≤ ∑ σ : S, w σ * Real.exp (X σ - m) := by
          refine Finset.sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left ?_ (hw_nn σ)
          linarith [Real.add_one_le_exp (X σ - m)]
  have hexp_ge : Real.exp m ≤ ∑ σ : S, w σ * Real.exp (X σ) := by
    have hm := mul_le_mul_of_nonneg_left hge (Real.exp_pos m).le
    rw [mul_one, Finset.mul_sum] at hm
    refine hm.trans_eq (Finset.sum_congr rfl fun σ _ ↦ ?_)
    rw [mul_left_comm, ← Real.exp_add, add_sub_cancel]
  exact (Real.log_exp m).symm.trans_le (Real.log_le_log (Real.exp_pos m) hexp_ge)

private lemma pSpinFreeEnergy_trunc_le_of_le {N : ℕ} (hN : 1 ≤ N) {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β) (h : ℝ) {M M' : ℕ} (hMM' : M ≤ M') :
    pSpinFreeEnergy (Measure.infinitePi (fun _ : PSpinCouplingIndex N ↦ gaussianReal 0 1))
        (pSpinTruncWeights M β) (fun idx ω ↦ ω idx) h ≤
      pSpinFreeEnergy (Measure.infinitePi (fun _ : PSpinCouplingIndex N ↦ gaussianReal 0 1))
        (pSpinTruncWeights M' β) (fun idx ω ↦ ω idx) h ∧
    pSpinFreeEnergy (Measure.infinitePi (fun _ : PSpinCouplingIndex N ↦ gaussianReal 0 1))
        (pSpinTruncWeights M' β) (fun idx ω ↦ ω idx) h -
      pSpinFreeEnergy (Measure.infinitePi (fun _ : PSpinCouplingIndex N ↦ gaussianReal 0 1))
        (pSpinTruncWeights M β) (fun idx ω ↦ ω idx) h ≤
      (1 / 2 : ℝ) *
        (pSpinCovSeries (pSpinTruncWeights M' β) 1 - pSpinCovSeries (pSpinTruncWeights M β) 1) := by
  let P₀ := Measure.infinitePi (fun _ : PSpinCouplingIndex N ↦ gaussianReal 0 1)
  have hdis₀ := isStandardGaussianDisorder_infinitePi N
  let g₀ : PSpinCouplingIndex N → (PSpinCouplingIndex N → ℝ) → ℝ := fun idx ω ↦ ω idx
  let μ₁ := Measure.pi (fun _ : TruncCouplingIdx N M ↦ gaussianReal 0 1)
  let μ₂ := Measure.pi (fun _ : TailCouplingIdx N M M' ↦ gaussianReal 0 1)
  let H₁ : (TruncCouplingIdx N M → ℝ) → (Fin N → Bool) → ℝ := fun v₁ σ ↦
    ∑ k : Fin M, (β (k.1 + 2) / (N : ℝ) ^ (((k.1 + 1 : ℕ) : ℝ) / 2)) *
      ∑ idx : Fin (k.1 + 2) → Fin N, v₁ ⟨k, idx⟩ * ∏ r : Fin (k.1 + 2), isingSpin (σ (idx r))
  let c₂ : TailCouplingIdx N M M' → (Fin N → Bool) → ℝ := fun q σ ↦
    (β (M + q.1.1 + 2) / (N : ℝ) ^ (((M + q.1.1 + 1 : ℕ) : ℝ) / 2)) *
      ∏ r : Fin ((M + q.1.1) + 2), isingSpin (σ (q.2 r))
  let H₂ : (TailCouplingIdx N M M' → ℝ) → (Fin N → Bool) → ℝ := fun v₂ σ ↦
    ∑ q : TailCouplingIdx N M M', c₂ q σ * v₂ q
  let Φ₁ : (PSpinCouplingIndex N → ℝ) → (TruncCouplingIdx N M → ℝ) :=
    fun ω p ↦ ω ⟨p.1.1, p.2⟩
  let Φ₁₂ : (PSpinCouplingIndex N → ℝ) →
      (TruncCouplingIdx N M → ℝ) × (TailCouplingIdx N M M' → ℝ) :=
    fun ω ↦ (Φ₁ ω, fun q ↦ ω ⟨M + q.1.1, q.2⟩)
  have hΦ₁ : Measurable Φ₁ := measurable_pi_iff.mpr fun (p : TruncCouplingIdx N M) ↦
    measurable_pi_apply (⟨p.1.1, p.2⟩ : PSpinCouplingIndex N)
  have hΦ₁₂ : Measurable Φ₁₂ :=
    hΦ₁.prodMk (measurable_pi_iff.mpr fun (q : TailCouplingIdx N M M') ↦
      measurable_pi_apply (⟨M + q.1.1, q.2⟩ : PSpinCouplingIndex N))
  let mag : (Fin N → Bool) → ℝ := fun σ ↦ h * ∑ i : Fin N, isingSpin (σ i)
  let Z₁ : (TruncCouplingIdx N M → ℝ) → ℝ := fun v₁ ↦
    ∑ σ : Fin N → Bool, Real.exp (H₁ v₁ σ + mag σ)
  let Z₂ : (TruncCouplingIdx N M → ℝ) × (TailCouplingIdx N M M' → ℝ) → ℝ := fun p ↦
    ∑ σ : Fin N → Bool, Real.exp (H₁ p.1 σ + H₂ p.2 σ + mag σ)
  have hZ₁_pos (v₁ : TruncCouplingIdx N M → ℝ) : 0 < Z₁ v₁ :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hZ₂_pos (p : (TruncCouplingIdx N M → ℝ) × (TailCouplingIdx N M M' → ℝ)) : 0 < Z₂ p :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hH₁_cont : ∀ σ, Continuous (fun v₁ ↦ H₁ v₁ σ) := fun σ ↦
    continuous_finsetSum Finset.univ fun k _ ↦ continuous_const.mul
      (continuous_finsetSum Finset.univ fun idx _ ↦
        (continuous_apply (⟨k, idx⟩ : TruncCouplingIdx N M)).mul continuous_const)
  have hH₂_cont : ∀ σ, Continuous (fun v₂ ↦ H₂ v₂ σ) := fun σ ↦
    continuous_finsetSum Finset.univ fun q _ ↦ continuous_const.mul (continuous_apply q)
  have hZ₁_cont : Continuous Z₁ := continuous_finsetSum Finset.univ fun σ _ ↦
    Real.continuous_exp.comp ((hH₁_cont σ).add continuous_const)
  have hZ₂_cont : Continuous Z₂ := continuous_finsetSum Finset.univ fun σ _ ↦
    Real.continuous_exp.comp ((((hH₁_cont σ).comp continuous_fst).add
      ((hH₂_cont σ).comp continuous_snd)).add continuous_const)
  have hlog₁_cont : Continuous (fun v₁ ↦ Real.log (Z₁ v₁)) :=
    hZ₁_cont.log fun v₁ ↦ (hZ₁_pos v₁).ne'
  have hlog₂_cont : Continuous (fun p ↦ Real.log (Z₂ p)) :=
    hZ₂_cont.log fun p ↦ (hZ₂_pos p).ne'
  have hpart_M : ∀ ω, Real.log (pSpinPartition (pSpinTruncWeights M β) g₀ h ω) =
      Real.log (Z₁ (Φ₁ ω)) := fun ω ↦ by
    congr 1
    rw [pSpinPartition_def]
    refine Finset.sum_congr rfl fun σ _ ↦ congrArg Real.exp ?_
    rw [pSpinHamiltonian_pSpinTruncWeights_eq_partialSum, pSpinPartialSum_def,
      ← Fin.sum_univ_eq_sum_range]
    rfl
  have hpart_M' : ∀ ω, Real.log (pSpinPartition (pSpinTruncWeights M' β) g₀ h ω) =
      Real.log (Z₂ (Φ₁₂ ω)) := fun ω ↦ by
    congr 1
    rw [pSpinPartition_def]
    refine Finset.sum_congr rfl fun σ _ ↦ congrArg Real.exp ?_
    rw [pSpinHamiltonian_pSpinTruncWeights_eq_partialSum, pSpinPartialSum_def]
    have hsplit : ∑ k ∈ Finset.range M', pSpinTerm β g₀ k σ ω =
        (∑ k ∈ Finset.range M, pSpinTerm β g₀ k σ ω) +
          ∑ k ∈ Finset.Ico M M', pSpinTerm β g₀ k σ ω :=
      (Finset.sum_range_add_sum_Ico _ hMM').symm
    have hhead : ∑ k ∈ Finset.range M, pSpinTerm β g₀ k σ ω = H₁ (Φ₁ ω) σ := by
      rw [← Fin.sum_univ_eq_sum_range]; rfl
    have htail : ∑ k ∈ Finset.Ico M M', pSpinTerm β g₀ k σ ω = H₂ (Φ₁₂ ω).2 σ := by
      have heq_ico : ∑ k ∈ Finset.Ico M M', pSpinTerm β g₀ k σ ω =
          ∑ k ∈ Finset.range (M' - M), pSpinTerm β g₀ (M + k) σ ω := by
        rw [← Nat.Ico_zero_eq_range]
        calc ∑ k ∈ Finset.Ico M M', pSpinTerm β g₀ k σ ω
            = ∑ k ∈ Finset.Ico (0 + M) (M' - M + M), pSpinTerm β g₀ k σ ω := by
              rw [zero_add, Nat.sub_add_cancel hMM']
          _ = ∑ k ∈ Finset.Ico 0 (M' - M), pSpinTerm β g₀ (k + M) σ ω :=
              (Finset.sum_Ico_add' (fun k ↦ pSpinTerm β g₀ k σ ω) 0 (M' - M) M).symm
          _ = ∑ k ∈ Finset.Ico 0 (M' - M), pSpinTerm β g₀ (M + k) σ ω :=
              Finset.sum_congr rfl fun k _ ↦ by rw [add_comm]
      rw [heq_ico, ← Fin.sum_univ_eq_sum_range (fun k ↦ pSpinTerm β g₀ (M + k) σ ω)]
      dsimp only [H₂]
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pSpinTerm_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      dsimp only [c₂, Φ₁₂, g₀]; ring
    rw [hsplit, hhead, htail]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hF₁_P0 : Integrable (fun ω ↦ Real.log (Z₁ (Φ₁ ω))) P₀ := by
    have hmem := (memLp_pSpinRandomFreeEnergy (isAdmissiblePSpinWeights_pSpinTruncWeights M hβ)
      hdis₀ h).integrable one_le_two
    have heq : (fun ω ↦ (N : ℝ) * pSpinRandomFreeEnergy (pSpinTruncWeights M β) g₀ h ω) =
        fun ω ↦ Real.log (Z₁ (Φ₁ ω)) := by
      ext ω
      rw [pSpinRandomFreeEnergy_def, hpart_M]
      field_simp [hNpos.ne']
    rw [← heq]
    exact hmem.const_mul (N : ℝ)
  have hF₂_P0 : Integrable (fun ω ↦ Real.log (Z₂ (Φ₁₂ ω))) P₀ := by
    have hmem := (memLp_pSpinRandomFreeEnergy (isAdmissiblePSpinWeights_pSpinTruncWeights M' hβ)
      hdis₀ h).integrable one_le_two
    have heq : (fun ω ↦ (N : ℝ) * pSpinRandomFreeEnergy (pSpinTruncWeights M' β) g₀ h ω) =
        fun ω ↦ Real.log (Z₂ (Φ₁₂ ω)) := by
      ext ω
      rw [pSpinRandomFreeEnergy_def, hpart_M']
      field_simp [hNpos.ne']
    rw [← heq]
    exact hmem.const_mul (N : ℝ)
  have hmap₁ : P₀.map Φ₁ = μ₁ := map_truncCoupling_eq_pi N M
  have hmap₁₂ : P₀.map Φ₁₂ = μ₁.prod μ₂ := map_head_tail_eq_prod N hMM'
  have hF₁_int : Integrable (fun v₁ ↦ Real.log (Z₁ v₁)) μ₁ := by
    rw [← hmap₁]
    exact (integrable_map_measure (hmap₁.symm ▸ hlog₁_cont.aestronglyMeasurable)
      hΦ₁.aemeasurable).mpr hF₁_P0
  have hF₂_int : Integrable (fun p ↦ Real.log (Z₂ p)) (μ₁.prod μ₂) := by
    rw [← hmap₁₂]
    exact (integrable_map_measure (hmap₁₂.symm ▸ hlog₂_cont.aestronglyMeasurable)
      hΦ₁₂.aemeasurable).mpr hF₂_P0
  have hFE_M : (N : ℝ) * pSpinFreeEnergy P₀ (pSpinTruncWeights M β) g₀ h =
      ∫ v₁, Real.log (Z₁ v₁) ∂μ₁ := by
    rw [pSpinFreeEnergy_def, ← mul_assoc, mul_one_div_cancel hNpos.ne', one_mul]
    simp_rw [hpart_M]
    rw [← hmap₁, integral_map hΦ₁.aemeasurable (hmap₁.symm ▸ hlog₁_cont.aestronglyMeasurable)]
  have hFE_M' : (N : ℝ) * pSpinFreeEnergy P₀ (pSpinTruncWeights M' β) g₀ h =
      ∫ p, Real.log (Z₂ p) ∂(μ₁.prod μ₂) := by
    rw [pSpinFreeEnergy_def, ← mul_assoc, mul_one_div_cancel hNpos.ne', one_mul]
    simp_rw [hpart_M']
    rw [← hmap₁₂, integral_map hΦ₁₂.aemeasurable (hmap₁₂.symm ▸ hlog₂_cont.aestronglyMeasurable)]
  let Δξ : ℝ :=
    pSpinCovSeries (pSpinTruncWeights M' β) 1 - pSpinCovSeries (pSpinTruncWeights M β) 1
  have hc₂_sum : ∀ σ : Fin N → Bool,
      ∑ q : TailCouplingIdx N M M', (c₂ q σ) ^ 2 = (N : ℝ) * Δξ := fun σ ↦ by
    have hq_sq : ∀ q : TailCouplingIdx N M M',
        (c₂ q σ) ^ 2 = (β (M + q.1.1 + 2)) ^ 2 / (N : ℝ) ^ (M + q.1.1 + 1) := fun q ↦ by
      dsimp only [c₂]
      have hprod_sq : (∏ r : Fin ((M + q.1.1) + 2), isingSpin (σ (q.2 r))) ^ 2 = 1 := by
        rw [← Finset.prod_pow]; simp
      rw [mul_pow, hprod_sq, mul_one, div_pow]
      congr 1
      rw [← Real.rpow_two, ← Real.rpow_mul (Nat.cast_nonneg N), div_mul_cancel₀ _ two_ne_zero,
        Real.rpow_natCast]
    have hΔξ : Δξ = ∑ k ∈ Finset.Ico M M', (β (k + 2)) ^ 2 := by
      dsimp only [Δξ]
      rw [pSpinCovSeries_pSpinTruncWeights_eq, pSpinCovSeries_pSpinTruncWeights_eq]
      simp only [one_pow, mul_one]
      rw [← Finset.sum_range_add_sum_Ico (fun k ↦ (β (k + 2)) ^ 2) hMM']
      ring
    calc ∑ q : TailCouplingIdx N M M', (c₂ q σ) ^ 2
        = ∑ k : Fin (M' - M), ∑ idx : Fin ((M + k.1) + 2) → Fin N,
            (β (M + k.1 + 2)) ^ 2 / (N : ℝ) ^ (M + k.1 + 1) := by
          rw [Fintype.sum_sigma]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun idx _ ↦ hq_sq ⟨k, idx⟩
      _ = ∑ k : Fin (M' - M), (N : ℝ) ^ (M + k.1 + 2) *
            ((β (M + k.1 + 2)) ^ 2 / (N : ℝ) ^ (M + k.1 + 1)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ k : Fin (M' - M), (N : ℝ) * (β (M + k.1 + 2)) ^ 2 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [pow_succ' (N : ℝ) (M + k.1 + 1)]
          field_simp [pow_ne_zero _ hNpos.ne']
      _ = (N : ℝ) * ∑ k ∈ Finset.range (M' - M), (β (M + k + 2)) ^ 2 := by
          rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k ↦ (β (M + k + 2)) ^ 2)]
      _ = (N : ℝ) * Δξ := by
          congr 1
          rw [hΔξ, ← Nat.Ico_zero_eq_range]
          calc ∑ k ∈ Finset.Ico 0 (M' - M), β (M + k + 2) ^ 2
              = ∑ k ∈ Finset.Ico 0 (M' - M), β (k + M + 2) ^ 2 :=
                Finset.sum_congr rfl fun k _ ↦ by congr 2; ring
            _ = ∑ k ∈ Finset.Ico (0 + M) (M' - M + M), β (k + 2) ^ 2 :=
                Finset.sum_Ico_add' (fun k ↦ β (k + 2) ^ 2) 0 (M' - M) M
            _ = ∑ k ∈ Finset.Ico M M', β (k + 2) ^ 2 := by
                rw [zero_add, Nat.sub_add_cancel hMM']
  have hfiber_ae : ∀ᵐ v₁ ∂μ₁, Integrable (fun v₂ ↦ Real.log (Z₂ (v₁, v₂))) μ₂ :=
    hF₂_int.prod_right_ae
  have hbounds_ae : ∀ᵐ v₁ ∂μ₁,
      Real.log (Z₁ v₁) ≤ ∫ v₂, Real.log (Z₂ (v₁, v₂)) ∂μ₂ ∧
        ∫ v₂, Real.log (Z₂ (v₁, v₂)) ∂μ₂ ≤ Real.log (Z₁ v₁) + (1 / 2 : ℝ) * (N : ℝ) * Δξ := by
    filter_upwards [hfiber_ae] with v₁ hv₁_int
    refine ⟨?_, ?_⟩
    · let w : (Fin N → Bool) → ℝ := fun σ ↦ Real.exp (H₁ v₁ σ + mag σ) / Z₁ v₁
      have hw_nn : ∀ σ, 0 ≤ w σ := fun σ ↦ div_nonneg (Real.exp_pos _).le (hZ₁_pos v₁).le
      have hw_sum : ∑ σ : Fin N → Bool, w σ = 1 := by
        simp only [w, ← Finset.sum_div]; exact div_self (hZ₁_pos v₁).ne'
      have hpw_lo : ∀ v₂ : TailCouplingIdx N M M' → ℝ,
          Real.log (Z₁ v₁) + ∑ σ : Fin N → Bool, w σ * H₂ v₂ σ ≤ Real.log (Z₂ (v₁, v₂)) :=
        fun v₂ ↦ by
          have heqZ : Z₂ (v₁, v₂) = Z₁ v₁ * ∑ σ : Fin N → Bool, w σ * Real.exp (H₂ v₂ σ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun σ _ ↦ ?_
            dsimp only [w]
            rw [← mul_assoc, mul_div_cancel₀ _ (hZ₁_pos v₁).ne', ← Real.exp_add]
            congr 1; ring
          have hlogZ : Real.log (Z₂ (v₁, v₂)) =
              Real.log (Z₁ v₁) + Real.log (∑ σ : Fin N → Bool, w σ * Real.exp (H₂ v₂ σ)) := by
            have hsum_pos : 0 < ∑ σ : Fin N → Bool, w σ * Real.exp (H₂ v₂ σ) := by
              have hle : Z₂ (v₁, v₂) = Z₁ v₁ * ∑ σ, w σ * Real.exp (H₂ v₂ σ) := heqZ
              nlinarith [hZ₂_pos (v₁, v₂), hZ₁_pos v₁]
            rw [heqZ, Real.log_mul (hZ₁_pos v₁).ne' hsum_pos.ne']
          linarith [log_weighted_sum_exp_ge w (fun σ ↦ H₂ v₂ σ) hw_nn hw_sum]
      have hq_int (σ : Fin N → Bool) (q : TailCouplingIdx N M M') :
          Integrable (fun v₂ : TailCouplingIdx N M M' → ℝ ↦ c₂ q σ * v₂ q) μ₂ := by
        have h1 : Integrable (fun v₂ : TailCouplingIdx N M M' → ℝ ↦ v₂ q) μ₂ :=
          (measurePreserving_eval (fun _ : TailCouplingIdx N M M' ↦ gaussianReal 0 1) q
            ).integrable_comp_of_integrable ((memLp_id_gaussianReal 1).integrable le_rfl)
        exact h1.const_mul (c₂ q σ)
      have hH₂_int : ∀ σ : Fin N → Bool, Integrable (fun v₂ ↦ H₂ v₂ σ) μ₂ := fun σ ↦
        integrable_finsetSum Finset.univ fun q _ ↦ hq_int σ q
      have hH₂_mean : ∀ σ : Fin N → Bool, ∫ v₂, H₂ v₂ σ ∂μ₂ = 0 := fun σ ↦ by
        simp_rw [H₂]
        rw [integral_finsetSum Finset.univ fun q _ ↦ hq_int σ q]
        refine Finset.sum_eq_zero fun q _ ↦ ?_
        rw [integral_const_mul]
        have hq0 : (∫ v₂ : TailCouplingIdx N M M' → ℝ, v₂ q ∂μ₂) = 0 := by
          have hmp := measurePreserving_eval
            (fun _ : TailCouplingIdx N M M' ↦ gaussianReal 0 1) q
          have him := integral_map
            (μ := Measure.pi fun _ : TailCouplingIdx N M M' ↦ gaussianReal 0 1)
            (φ := Function.eval q) (f := fun x : ℝ ↦ x)
            (measurable_pi_apply q).aemeasurable continuous_id.aestronglyMeasurable
          dsimp only [μ₂]
          rw [← him, hmp.map_eq, integral_id_gaussianReal]
        rw [hq0, mul_zero]
      have hint_lo : Integrable
          (fun v₂ ↦ Real.log (Z₁ v₁) + ∑ σ : Fin N → Bool, w σ * H₂ v₂ σ) μ₂ :=
        (integrable_const _).add
          (integrable_finsetSum Finset.univ fun σ _ ↦ (hH₂_int σ).const_mul (w σ))
      have hmono := integral_mono hint_lo hv₁_int hpw_lo
      rw [integral_add (integrable_const _)
          (integrable_finsetSum Finset.univ fun σ _ ↦ (hH₂_int σ).const_mul (w σ)),
        integral_finsetSum Finset.univ fun σ _ ↦ (hH₂_int σ).const_mul (w σ),
        integral_const, probReal_univ, one_smul] at hmono
      simpa [integral_const_mul, hH₂_mean] using hmono
    · have hexp_int : ∀ σ, Integrable (fun v₂ ↦ Real.exp (H₂ v₂ σ)) μ₂ ∧
          ∫ v₂, Real.exp (H₂ v₂ σ) ∂μ₂ = Real.exp ((1 / 2 : ℝ) * (N : ℝ) * Δξ) := fun σ ↦ by
        have hres := integral_exp_linear_pi_gaussianReal (fun q ↦ c₂ q σ)
        refine ⟨hres.1, hres.2.trans ?_⟩
        rw [hc₂_sum σ]; ring_nf
      have hZ₂_int : Integrable (fun v₂ ↦ Z₂ (v₁, v₂)) μ₂ := by
        have heq : (fun v₂ ↦ Z₂ (v₁, v₂)) =
            fun v₂ ↦ ∑ σ : Fin N → Bool, Real.exp (H₁ v₁ σ + mag σ) * Real.exp (H₂ v₂ σ) := by
          ext v₂
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [← Real.exp_add]; congr 1; ring
        rw [heq]
        exact integrable_finsetSum Finset.univ fun σ _ ↦ (hexp_int σ).1.const_mul _
      let M_val : ℝ := Z₁ v₁ * Real.exp ((1 / 2 : ℝ) * (N : ℝ) * Δξ)
      have hM_pos : 0 < M_val := mul_pos (hZ₁_pos v₁) (Real.exp_pos _)
      have hZ₂_mean : ∫ v₂, Z₂ (v₁, v₂) ∂μ₂ = M_val := by
        have heq : (fun v₂ ↦ Z₂ (v₁, v₂)) =
            fun v₂ ↦ ∑ σ : Fin N → Bool, Real.exp (H₁ v₁ σ + mag σ) * Real.exp (H₂ v₂ σ) := by
          ext v₂
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [← Real.exp_add]; congr 1; ring
        rw [heq, integral_finsetSum Finset.univ fun σ _ ↦ (hexp_int σ).1.const_mul _]
        simp_rw [integral_const_mul, (hexp_int _).2, ← Finset.sum_mul]
        rfl
      have hpw_hi : ∀ v₂, Real.log (Z₂ (v₁, v₂)) ≤
          Real.log M_val + (Z₂ (v₁, v₂) / M_val - 1) := fun v₂ ↦ by
        have hpos := hZ₂_pos (v₁, v₂)
        have hle1 := Real.log_le_sub_one_of_pos (div_pos hpos hM_pos)
        rw [Real.log_div hpos.ne' hM_pos.ne'] at hle1
        linarith
      have hint_hi : Integrable (fun v₂ ↦ Real.log M_val + (Z₂ (v₁, v₂) / M_val - 1)) μ₂ :=
        (integrable_const _).add ((hZ₂_int.div_const M_val).sub (integrable_const 1))
      have hmono := integral_mono hv₁_int hint_hi hpw_hi
      have h_rhs_eq : (∫ v₂, Real.log M_val + (Z₂ (v₁, v₂) / M_val - 1) ∂μ₂) = Real.log M_val := by
        rw [integral_add (f := fun _ ↦ Real.log M_val)
            (g := fun v₂ ↦ Z₂ (v₁, v₂) / M_val - 1) (integrable_const _)
            ((hZ₂_int.div_const M_val).sub (integrable_const 1)),
          integral_sub (f := fun v₂ ↦ Z₂ (v₁, v₂) / M_val) (g := fun _ ↦ (1 : ℝ))
            (hZ₂_int.div_const M_val) (integrable_const 1),
          integral_div, hZ₂_mean, div_self hM_pos.ne', integral_const, integral_const,
          probReal_univ, one_smul, one_smul, sub_self, add_zero]
      have hlogM : Real.log M_val = Real.log (Z₁ v₁) + (1 / 2 : ℝ) * (N : ℝ) * Δξ := by
        dsimp only [M_val]
        rw [Real.log_mul (hZ₁_pos v₁).ne' (Real.exp_pos _).ne', Real.log_exp]
      linarith
  have hfubini : ∫ p, Real.log (Z₂ p) ∂(μ₁.prod μ₂) =
      ∫ v₁, (∫ v₂, Real.log (Z₂ (v₁, v₂)) ∂μ₂) ∂μ₁ := integral_prod _ hF₂_int
  have hfib_int : Integrable (fun v₁ ↦ ∫ v₂, Real.log (Z₂ (v₁, v₂)) ∂μ₂) μ₁ :=
    hF₂_int.integral_prod_left
  have h_lo_int : ∫ v₁, Real.log (Z₁ v₁) ∂μ₁ ≤ ∫ p, Real.log (Z₂ p) ∂(μ₁.prod μ₂) := by
    rw [hfubini]
    exact integral_mono_ae hF₁_int hfib_int (hbounds_ae.mono fun v₁ h ↦ h.1)
  have h_hi_int : ∫ p, Real.log (Z₂ p) ∂(μ₁.prod μ₂) ≤
      (∫ v₁, Real.log (Z₁ v₁) ∂μ₁) + (1 / 2 : ℝ) * (N : ℝ) * Δξ := by
    rw [hfubini]
    have h1 := integral_mono_ae hfib_int (hF₁_int.add (integrable_const _))
      (hbounds_ae.mono fun v₁ h ↦ h.2)
    have h2 : (∫ v₁, Real.log (Z₁ v₁) + (1 / 2 : ℝ) * (N : ℝ) * Δξ ∂μ₁) =
        (∫ v₁, Real.log (Z₁ v₁) ∂μ₁) + (1 / 2 : ℝ) * (N : ℝ) * Δξ := by
      rw [integral_add (f := fun v₁ ↦ Real.log (Z₁ v₁))
          (g := fun _ ↦ (1 / 2 : ℝ) * (N : ℝ) * Δξ) hF₁_int (integrable_const _),
        integral_const, probReal_univ, one_smul]
    exact h1.trans_eq h2
  rw [← hFE_M, ← hFE_M'] at h_lo_int h_hi_int
  refine ⟨?_, ?_⟩
  · exact (mul_le_mul_iff_right₀ hNpos).mp h_lo_int
  · have hsub : (N : ℝ) * (pSpinFreeEnergy P₀ (pSpinTruncWeights M' β) g₀ h -
        pSpinFreeEnergy P₀ (pSpinTruncWeights M β) g₀ h) ≤
        (N : ℝ) * ((1 / 2 : ℝ) * Δξ) := by linarith
    exact (mul_le_mul_iff_right₀ hNpos).mp hsub

/-- **Uniform-in-`N` Truncation Sandwich Bound**: for every `N ≥ 1`, admissible `β`, `h : ℝ`,
and truncation level `M`,
`0 ≤ F_N(β, h) - F_N(trunc M β, h) ≤ (1 / 2) * (ξ(1) - ξ_M(1))`. -/
theorem pSpinFreeEnergy_sub_trunc_le {N : ℕ} (hN : 1 ≤ N) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    {g : PSpinCouplingIndex N → Ω → ℝ} (hdis : IsStandardGaussianDisorder P g) (h : ℝ) (M : ℕ) :
    pSpinFreeEnergy P (pSpinTruncWeights M β) g h ≤ pSpinFreeEnergy P β g h ∧
      pSpinFreeEnergy P β g h - pSpinFreeEnergy P (pSpinTruncWeights M β) g h ≤
        (1 / 2 : ℝ) * (pSpinCovSeries β 1 - pSpinCovSeries (pSpinTruncWeights M β) 1) := by
  let P₀ := Measure.infinitePi (fun _ : PSpinCouplingIndex N ↦ gaussianReal 0 1)
  let g₀ : PSpinCouplingIndex N → (PSpinCouplingIndex N → ℝ) → ℝ := fun idx ω ↦ ω idx
  have hdis₀ := isStandardGaussianDisorder_infinitePi N
  rw [pSpinFreeEnergy_eq_infinitePi hβ hdis h,
    pSpinFreeEnergy_eq_infinitePi (isAdmissiblePSpinWeights_pSpinTruncWeights M hβ) hdis h]
  have hlim_FE : Tendsto (fun M' ↦ pSpinFreeEnergy P₀ (pSpinTruncWeights M' β) g₀ h) atTop
      (𝓝 (pSpinFreeEnergy P₀ β g₀ h)) := tendsto_pSpinFreeEnergy_trunc hβ hdis₀ h
  have hlim_cov : Tendsto (fun M' ↦ pSpinCovSeries (pSpinTruncWeights M' β) 1) atTop
      (𝓝 (pSpinCovSeries β 1)) :=
    tendsto_pSpinCovSeries_pSpinTruncWeights hβ (by norm_num)
  refine ⟨?_, ?_⟩
  · exact ge_of_tendsto hlim_FE
      (eventually_atTop.mpr ⟨M, fun M' hMM' ↦
        (pSpinFreeEnergy_trunc_le_of_le hN hβ h hMM').1⟩)
  · have hlim_lhs : Tendsto (fun M' ↦ pSpinFreeEnergy P₀ (pSpinTruncWeights M' β) g₀ h -
        pSpinFreeEnergy P₀ (pSpinTruncWeights M β) g₀ h) atTop
        (𝓝 (pSpinFreeEnergy P₀ β g₀ h -
          pSpinFreeEnergy P₀ (pSpinTruncWeights M β) g₀ h)) :=
      hlim_FE.sub tendsto_const_nhds
    have hlim_rhs : Tendsto (fun M' ↦ (1 / 2 : ℝ) *
        (pSpinCovSeries (pSpinTruncWeights M' β) 1 -
          pSpinCovSeries (pSpinTruncWeights M β) 1)) atTop
        (𝓝 ((1 / 2 : ℝ) * (pSpinCovSeries β 1 - pSpinCovSeries (pSpinTruncWeights M β) 1))) :=
      (hlim_cov.sub tendsto_const_nhds).const_mul (1 / 2 : ℝ)
    exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
      (eventually_atTop.mpr ⟨M, fun M' hMM' ↦
        (pSpinFreeEnergy_trunc_le_of_le hN hβ h hMM').2⟩)

end UniformTruncationBound

end ProbabilityTheory
