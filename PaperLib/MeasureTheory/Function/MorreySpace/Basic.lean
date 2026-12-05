module

public import PaperLib.MeasureTheory.Function.MorreySpace.Defs
public import PaperLib.Analysis.HarmonicAnalysis.MorreySpace.Basic

import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Generalized Morrey Embeddings, Algebra Pairings, Minkowski Inequality, and Banach Completeness

Building on `PaperLib.MeasureTheory.Function.MorreySpace.Defs`, this module establishes Minkowski
subadditivity, constructs the quotient Banach spaces `PaperLib.MeasureTheory.GenMorreySpace` and
`PaperLib.MeasureTheory.DomainMorreySpace` (with `NormedAddCommGroup`, `NormedSpace ℝ`, and
`CompleteSpace`), characterizes continuous embeddings $\mathcal{M}^{p_2,\phi_2}(\mu) \hookrightarrow
\mathcal{M}^{p_1,\phi_1}(\mu)$ via pointwise weight dominance $\phi_2 \lesssim \phi_1$, proves
the generalized Morrey Hölder inequalities, and bridges generalized and bounded-domain Morrey
seminorms to the classical closed-ball Morrey seminorm `MeasureTheory.eMorreySeminorm`.

## Main definitions

* `PaperLib.MeasureTheory.GenMorreySpace`, `PaperLib.MeasureTheory.MemGenMorrey.toGenMorrey`,
  `PaperLib.MeasureTheory.DomainMorreySpace`,
  `PaperLib.MeasureTheory.MemDomainMorrey.toDomainMorrey`: quotient generalized and bounded-domain
  Morrey Banach spaces (`NormedAddCommGroup`, `NormedSpace ℝ`, `CompleteSpace`).

## Main results

* `PaperLib.MeasureTheory.eGenMorreySeminorm_add_le`,
  `PaperLib.MeasureTheory.genMorreySeminorm_add_le`, `PaperLib.MeasureTheory.MemGenMorrey.add`,
  `PaperLib.MeasureTheory.MemGenMorrey.sub`,
  `PaperLib.MeasureTheory.eDomainMorreySeminorm_add_le`,
  `PaperLib.MeasureTheory.domainMorreySeminorm_add_le`: Minkowski subadditivity in generalized and
  bounded-domain Morrey spaces.
* `PaperLib.MeasureTheory.eGenMorreySeminorm_le_of_weight_le`,
  `PaperLib.MeasureTheory.genMorreySeminorm_le_of_weight_le`,
  `PaperLib.MeasureTheory.exists_weight_le_iff_genMorrey_embedding`: forward and `iff`
  characterization of continuous embeddings between generalized Morrey spaces.
* `PaperLib.MeasureTheory.eGenMorreySeminorm_mul_le`, `PaperLib.MeasureTheory.MemGenMorrey.mul`,
  `PaperLib.MeasureTheory.genMorreySeminorm_mul_le`,
  `PaperLib.MeasureTheory.eGenMorreySeminorm_mul_le_of_bddAbove`,
  `PaperLib.MeasureTheory.genMorreySeminorm_mul_le_of_bddAbove`: generalized Morrey Hölder
  inequalities and bounded-weight corollaries.
* `PaperLib.MeasureTheory.eGenMorreySeminorm_rpow_le_eMorreySeminorm`,
  `PaperLib.MeasureTheory.eMorreySeminorm_le_max_mul_eGenMorreySeminorm_rpow`,
  `PaperLib.MeasureTheory.memGenMorrey_rpow_iff_memMorrey`,
  `PaperLib.MeasureTheory.eDomainMorreySeminorm_le_eMorreySeminorm_indicator`,
  `PaperLib.MeasureTheory.memDomainMorrey_of_memMorrey_indicator`: bridges to
  `MeasureTheory.eMorreySeminorm` and `MeasureTheory.MemMorrey`.

## References

* C. B. Morrey, *On the Solutions of Quasi-Linear Elliptic Partial Differential Equations*, Trans.
  Amer. Math. Soc. 43 (1938), 126–166, `doi:10.1090/s0002-9947-1938-1501936-8`.
* T. Mizuhara, *Boundedness of some classical operators on generalized Morrey spaces*, in
  *Harmonic Analysis*, ICM-90 Satellite Conference Proceedings, Springer, 1991, 183–189,
  `doi:10.1007/978-4-431-68168-7_16`.
* E. Nakai, *Hardy–Littlewood Maximal Operator, Singular Integral Operators and the Riesz
  Potentials on Generalized Morrey Spaces*, Math. Nachr. 166 (1994), 95–103,
  `doi:10.1002/mana.19941660108`.
* Y. Sawano, G. Di Fazio, and D. I. Hakim, *Morrey Spaces*, CRC Press, 2020,
  `doi:10.1201/9780429085925`.
-/

public noncomputable section

open Filter Set Topology MeasureTheory
open scoped ENNReal NNReal

namespace PaperLib.MeasureTheory

/-! ### Minkowski subadditivity -/

section MinkowskiHelper

private lemma rpow_lintegral_add_le {X E : Type*} [MeasurableSpace X] [SeminormedAddCommGroup E]
    {ν : Measure X} {p : ℝ} (hp : 1 ≤ p) {f g : X → E} (hf : AEStronglyMeasurable f ν)
    (hg : AEStronglyMeasurable g ν) (w : ℝ≥0∞) :
    w * (∫⁻ x, ‖(f + g) x‖ₑ ^ p ∂ν) ^ (1 / p) ≤
      w * (∫⁻ x, ‖f x‖ₑ ^ p ∂ν) ^ (1 / p) + w * (∫⁻ x, ‖g x‖ₑ ^ p ∂ν) ^ (1 / p) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  rw [← mul_add]
  refine mul_le_mul_right ((ENNReal.rpow_le_rpow (lintegral_mono fun x ↦ ?_)
    (one_div_nonneg.mpr hp_pos.le)).trans (ENNReal.lintegral_Lp_add_le hf.eNorm hg.eNorm hp)) w
  exact ENNReal.rpow_le_rpow (eNorm_add_le (f x) (g x)) hp_pos.le

end MinkowskiHelper

section Minkowski

variable {X E : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [SeminormedAddCommGroup E]

/-- **Minkowski subadditivity of the extended generalized Morrey seminorm** (`1 ≤ p`). -/
theorem eGenMorreySeminorm_add_le {n p : ℝ} (hp : 1 ≤ p) {φ : ℝ → ℝ} {μ : Measure X} {f g : X → E}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    eGenMorreySeminorm n p φ μ (f + g) ≤
      eGenMorreySeminorm n p φ μ f + eGenMorreySeminorm n p φ μ g := by
  have hp0 : 0 ≤ 1 / p := one_div_nonneg.mpr (zero_le_one.trans hp)
  rw [eGenMorreySeminorm_def]
  refine iSup₂_le fun a r ↦ iSup_le fun hr ↦ ?_
  have h1 : (ENNReal.ofReal (φ r))⁻¹ * (ENNReal.ofReal (r ^ (-n))) ^ (1 / p) *
        (∫⁻ x in Metric.ball a r, ‖f x‖ₑ ^ p ∂μ) ^ (1 / p) ≤ eGenMorreySeminorm n p φ μ f := by
    rw [mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hp0, eGenMorreySeminorm_def]
    exact le_iSup₂_of_le a r (le_iSup_of_le hr le_rfl)
  have h2 : (ENNReal.ofReal (φ r))⁻¹ * (ENNReal.ofReal (r ^ (-n))) ^ (1 / p) *
        (∫⁻ x in Metric.ball a r, ‖g x‖ₑ ^ p ∂μ) ^ (1 / p) ≤ eGenMorreySeminorm n p φ μ g := by
    rw [mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hp0, eGenMorreySeminorm_def]
    exact le_iSup₂_of_le a r (le_iSup_of_le hr le_rfl)
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0, ← mul_assoc]
  exact (rpow_lintegral_add_le hp hf.restrict hg.restrict _).trans (add_le_add h1 h2)

/-- Addition preserves `MemGenMorrey` when `1 ≤ p`. -/
theorem MemGenMorrey.add {n p : ℝ} (hp : 1 ≤ p) {φ : ℝ → ℝ} {μ : Measure X} {f g : X → E}
    (hf : MemGenMorrey n p φ μ f) (hg : MemGenMorrey n p φ μ g) : MemGenMorrey n p φ μ (f + g) := by
  rw [memGenMorrey_iff] at hf hg ⊢
  exact ⟨hf.1.add hg.1,
    (eGenMorreySeminorm_add_le hp hf.1 hg.1).trans_lt (ENNReal.add_lt_top.mpr ⟨hf.2, hg.2⟩)⟩

/-- Subtraction preserves `MemGenMorrey` when `1 ≤ p`. -/
theorem MemGenMorrey.sub {n p : ℝ} (hp : 1 ≤ p) {φ : ℝ → ℝ} {μ : Measure X} {f g : X → E}
    (hf : MemGenMorrey n p φ μ f) (hg : MemGenMorrey n p φ μ g) : MemGenMorrey n p φ μ (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hp hg.neg

/-- **Minkowski subadditivity of the real generalized Morrey seminorm** (`1 ≤ p`). -/
theorem genMorreySeminorm_add_le {n p : ℝ} (hp : 1 ≤ p) {φ : ℝ → ℝ} {μ : Measure X} {f g : X → E}
    (hf : MemGenMorrey n p φ μ f) (hg : MemGenMorrey n p φ μ g) :
    genMorreySeminorm n p φ μ (f + g) ≤
      genMorreySeminorm n p φ μ f + genMorreySeminorm n p φ μ g := by
  rw [memGenMorrey_iff] at hf hg
  rw [genMorreySeminorm_def, genMorreySeminorm_def, genMorreySeminorm_def,
    ← ENNReal.toReal_add hf.2.ne hg.2.ne]
  exact ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨hf.2, hg.2⟩).ne
    (eGenMorreySeminorm_add_le hp hf.1 hg.1)

/-- **Minkowski subadditivity of the extended bounded-domain Morrey seminorm** (`1 ≤ p`). -/
theorem eDomainMorreySeminorm_add_le {p lam : ℝ} (hp : 1 ≤ p) {Ω : Set X} {μ : Measure X}
    {f g : X → E} (hf : AEStronglyMeasurable f (μ.restrict Ω))
    (hg : AEStronglyMeasurable g (μ.restrict Ω)) :
    eDomainMorreySeminorm p lam Ω μ (f + g) ≤
      eDomainMorreySeminorm p lam Ω μ f + eDomainMorreySeminorm p lam Ω μ g := by
  have hp0 : 0 ≤ 1 / p := one_div_nonneg.mpr (zero_le_one.trans hp)
  rw [eDomainMorreySeminorm_def]; refine iSup₂_le fun x hx ↦ iSup₂_le fun r hr ↦ ?_
  have hm := Measure.restrict_mono (Set.inter_subset_right : Metric.ball x r ∩ Ω ⊆ Ω) (le_refl μ)
  have h1 : (ENNReal.ofReal (r ^ (-lam))) ^ (1 / p) *
      (∫⁻ y in Metric.ball x r ∩ Ω, ‖f y‖ₑ ^ p ∂μ) ^ (1 / p) ≤
      eDomainMorreySeminorm p lam Ω μ f := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0, eDomainMorreySeminorm_def]
    exact le_iSup₂_of_le x hx (le_iSup₂_of_le r hr le_rfl)
  have h2 : (ENNReal.ofReal (r ^ (-lam))) ^ (1 / p) *
      (∫⁻ y in Metric.ball x r ∩ Ω, ‖g y‖ₑ ^ p ∂μ) ^ (1 / p) ≤
      eDomainMorreySeminorm p lam Ω μ g := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0, eDomainMorreySeminorm_def]
    exact le_iSup₂_of_le x hx (le_iSup₂_of_le r hr le_rfl)
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0]
  exact (rpow_lintegral_add_le hp (hf.mono_measure hm) (hg.mono_measure hm) _).trans
    (add_le_add h1 h2)

/-- **Minkowski subadditivity of the real bounded-domain Morrey seminorm** (`1 ≤ p`). -/
theorem domainMorreySeminorm_add_le {p lam : ℝ} (hp : 1 ≤ p) {Ω : Set X} {μ : Measure X}
    {f g : X → E} (hf : MemDomainMorrey p lam Ω μ f) (hg : MemDomainMorrey p lam Ω μ g) :
    domainMorreySeminorm p lam Ω μ (f + g) ≤
      domainMorreySeminorm p lam Ω μ f + domainMorreySeminorm p lam Ω μ g := by
  rw [memDomainMorrey_iff] at hf hg
  rw [domainMorreySeminorm_def, domainMorreySeminorm_def, domainMorreySeminorm_def,
    ← ENNReal.toReal_add hf.2.ne hg.2.ne]
  exact ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨hf.2, hg.2⟩).ne
    (eDomainMorreySeminorm_add_le hp hf.1 hg.1)
end Minkowski

/-! ### Shared weighted-family Banach space engine -/

section BanachEngine

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]

private lemma measure_restrict_eq_zero_of_cover {μ : Measure X} {D U : Set X} {S : ℕ → Set X}
    (hD : MeasurableSet D) (hcov : U ⊆ ⋃ k, S k) (hzero : ∀ k, μ.restrict (S k) D = 0) :
    μ.restrict U D = 0 := by
  rw [Measure.restrict_apply hD]
  have hsub : D ∩ U ⊆ ⋃ k : ℕ, D ∩ S k := fun x ⟨hxD, hxU⟩ ↦ by
    obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp (hcov hxU); exact Set.mem_iUnion.mpr ⟨k, hxD, hxk⟩
  refine measure_mono_null hsub (measure_iUnion_null fun k ↦ ?_)
  rw [← Measure.restrict_apply hD]; exact hzero k

private lemma aeeqf_eq_zero_of_cover {μ : Measure X} {p : ℝ} (hp : 0 < p) {ν : Measure X}
    {S : ℕ → Set X} (hnull : ∀ D, MeasurableSet D → (∀ k, μ.restrict (S k) D = 0) → ν D = 0)
    (f : X →ₘ[ν] E) (hint : ∀ k, ∫⁻ x in S k, ‖f x‖ₑ ^ p ∂μ = 0) : f = 0 := by
  refine AEEqFun.ext (EventuallyEq.trans ?_ AEEqFun.coeFn_zero.symm)
  let D : Set X := {x | f x ≠ 0}
  have hD : MeasurableSet D := by
    rw [show D = {x | ‖f x‖ ≠ 0} by ext; simp [D]]
    exact ((measurableSet_singleton 0).preimage f.stronglyMeasurable.norm.measurable).compl
  have hνD : ν {x | (f : X → E) x ≠ 0} = 0 := hnull D hD fun k ↦ by
    have hm : AEMeasurable (fun x : X ↦ ‖f x‖ₑ ^ p) (μ.restrict (S k)) :=
      (f.stronglyMeasurable.eNorm.pow_const p).aemeasurable
    have hsub : D ⊆ {x : X | ‖f x‖ₑ ^ p ≠ 0} := fun x hx h0 ↦
      hx (by simpa [ENNReal.rpow_eq_zero_iff, hp, hp.not_gt] using h0)
    exact measure_mono_null hsub ((lintegral_eq_zero_iff' hm).mp (hint k))
  exact ae_iff.mpr hνD

private lemma measurableSet_not_cauchySeq {u : ℕ → X → E} (hu : ∀ m, StronglyMeasurable (u m)) :
    MeasurableSet {x : X | ¬ CauchySeq (fun m ↦ u m x)} := by
  have hEq : {x : X | CauchySeq (fun m ↦ u m x)} =
      ⋂ k : ℕ, ⋃ N : ℕ, ⋂ m : ℕ, ⋂ (_ : N ≤ m), ⋂ n : ℕ, ⋂ (_ : N ≤ n),
        {x : X | ‖u m x - u n x‖ < 1 / ((k : ℝ) + 1)} := by
    ext x
    simp only [Set.mem_ofPred_eq, Metric.cauchySeq_iff, dist_eq_norm, Set.mem_iInter,
      Set.mem_iUnion]
    refine ⟨fun hc k ↦ hc _ (by positivity), fun hc ε hε ↦ ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := hc k
    exact ⟨N, fun m hm n hn ↦ (hN m hm n hn).trans hk⟩
  rw [show {x : X | ¬ CauchySeq (fun m ↦ u m x)} = {x : X | CauchySeq (fun m ↦ u m x)}ᶜ from rfl,
    hEq]
  refine (MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
    MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ ?_).compl
  exact measurableSet_lt ((hu m).sub (hu n)).norm.measurable measurable_const

private lemma completeSpace_of_weighted_balls [CompleteSpace E] {M ι : Type*} [MetricSpace M]
    {μ ν : Measure X} {p : ℝ} (hp : 1 ≤ p) {N : (X → E) → ℝ≥0∞} (valM : M → (X →ₘ[ν] E))
    (hval_lt : ∀ x : M, N (valM x) < ⊤) (mkM : ∀ f : X →ₘ[ν] E, N f < ⊤ → M)
    (hval_mk : ∀ f hf, valM (mkM f hf) = f) (hcongr : ∀ {f g : X → E}, f =ᵐ[ν] g → N f = N g)
    (hadd : ∀ {f g : X → E}, AEStronglyMeasurable f ν → AEStronglyMeasurable g ν →
      N (f + g) ≤ N f + N g) (hneg : ∀ f : X → E, N (-f) = N f) {A : ι → Set X} {c : ι → ℝ}
    (hc : ∀ i, 0 < c i) (hle_ν : ∀ i, μ.restrict (A i) ≤ ν)
    (hsup : ∀ f : X → E,
      N f = ⨆ i, (ENNReal.ofReal (c i))⁻¹ * (∫⁻ x in A i, ‖f x‖ₑ ^ p ∂μ) ^ (1 / p))
    {seq : ℕ → ι} (hnull : ∀ D, MeasurableSet D → (∀ k, μ.restrict (A (seq k)) D = 0) → ν D = 0)
    (hdist : ∀ x y : M, dist x y = (N (⇑(valM x) - ⇑(valM y))).toReal) : CompleteSpace M := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hball_le : ∀ (f : X → E) (i : ι),
      (∫⁻ x in A i, ‖f x‖ₑ ^ p ∂μ) ^ (1 / p) ≤ ENNReal.ofReal (c i) * N f := fun f i ↦ by
    have hle : (ENNReal.ofReal (c i))⁻¹ * (∫⁻ x in A i, ‖f x‖ₑ ^ p ∂μ) ^ (1 / p) ≤ N f := by
      rw [hsup f]; exact le_iSup_of_le i le_rfl
    calc (∫⁻ x in A i, ‖f x‖ₑ ^ p ∂μ) ^ (1 / p)
        = ENNReal.ofReal (c i) *
            ((ENNReal.ofReal (c i))⁻¹ * (∫⁻ x in A i, ‖f x‖ₑ ^ p ∂μ) ^ (1 / p)) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (hc i)).ne'
            ENNReal.ofReal_ne_top, one_mul]
      _ ≤ ENNReal.ofReal (c i) * N f := mul_le_mul_right hle _
  refine Metric.complete_of_convergent_controlled_sequences (fun m ↦ (1 / 2 : ℝ) ^ m)
    (fun _ ↦ by positivity) fun f hf ↦ ?_
  have he_lt : ∀ K m l : ℕ, K ≤ m → K ≤ l →
      N (⇑(valM (f m)) - ⇑(valM (f l))) < ENNReal.ofReal ((1 / 2 : ℝ) ^ K) :=
    fun K m l hm hl ↦ by
      have hfl : N (-⇑(valM (f l))) < ⊤ := by rw [hneg]; exact hval_lt (f l)
      have hfin : N (⇑(valM (f m)) - ⇑(valM (f l))) ≠ ⊤ := by
        rw [sub_eq_add_neg]
        exact ((hadd (valM (f m)).aestronglyMeasurable
          (valM (f l)).aestronglyMeasurable.neg).trans_lt
          (ENNReal.add_lt_top.mpr ⟨hval_lt (f m), hfl⟩)).ne
      exact (ENNReal.lt_ofReal_iff_toReal_lt hfin).mpr (by rw [← hdist]; exact hf K m l hm hl)
  have hD := measurableSet_not_cauchySeq (fun m ↦ (valM (f m)).stronglyMeasurable)
  have hzero : ∀ k, μ.restrict (A (seq k))
      {x : X | ¬ CauchySeq (fun m ↦ (valM (f m)) x)} = 0 := fun k ↦ by
    let C := c (seq k)
    have hC : 0 < C := hc (seq k)
    have hB : ∑' K : ℕ, ENNReal.ofReal (C * (1 / 2 : ℝ) ^ K) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
        (summable_geometric_two.mul_left C)]
      exact ENNReal.ofReal_ne_top
    have hae := Lp.ae_tendsto_of_cauchy_eLpNorm' (μ := μ.restrict (A (seq k)))
      (f := fun m x ↦ (valM (f m)) x)
      (fun m ↦ (valM (f m)).stronglyMeasurable.aestronglyMeasurable) hp hB
      fun K m l hm hl ↦ by
        rw [eLpNorm'_eq_lintegral_eNorm, ENNReal.ofReal_mul hC.le]
        exact (hball_le _ (seq k)).trans_lt
          (ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hC).ne' ENNReal.ofReal_ne_top
            (he_lt K m l hm hl))
    have hsub : {x : X | ¬ CauchySeq (fun m ↦ (valM (f m)) x)} ⊆
        {x : X | ¬ ∃ l : E, Tendsto (fun m ↦ (valM (f m)) x) atTop (𝓝 l)} :=
      fun _ hx ⟨_, hl⟩ ↦ hx hl.cauchySeq
    exact measure_mono_null hsub (ae_iff.mp hae)
  have hae_cau : ∀ᵐ x ∂ν, CauchySeq (fun m ↦ (valM (f m)) x) := ae_iff.mpr (hnull _ hD hzero)
  obtain ⟨g, hg_meas, hlim⟩ := exists_stronglyMeasurable_limit_of_tendsto_ae
    (fun m ↦ (valM (f m)).aestronglyMeasurable) (hae_cau.mono fun _ ↦ cauchySeq_tendsto_of_complete)
  have hbound : ∀ K m : ℕ, K ≤ m →
      N (⇑(valM (f m)) - g) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ K) := by
    intro K m hm; rw [hsup]
    refine iSup_le fun i ↦ ?_
    have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
    have hrew : ∀ h : X → E, AEStronglyMeasurable h (μ.restrict (A i)) →
        eLpNorm h (ENNReal.ofReal p) (μ.restrict (A i)) =
          (∫⁻ x in A i, ‖h x‖ₑ ^ p ∂μ) ^ (1 / p) := fun h hh ↦ by
      rw [eLpNorm_eq_eLpNorm' hp0 ENNReal.ofReal_ne_top hh, ENNReal.toReal_ofReal hp_pos.le,
        eLpNorm'_eq_lintegral_eNorm]
    have hfm : AEStronglyMeasurable (valM (f m)) (μ.restrict (A i)) :=
      (valM (f m)).stronglyMeasurable.aestronglyMeasurable
    have hint_le : (∫⁻ x in A i, ‖(⇑(valM (f m)) - g) x‖ₑ ^ p ∂μ) ^ (1 / p) ≤
        ENNReal.ofReal (c i) * ENNReal.ofReal ((1 / 2 : ℝ) ^ K) := by
      rw [← hrew _ (hfm.sub hg_meas.aestronglyMeasurable)]
      refine Lp.eLpNorm_le_of_ae_tendsto (u := atTop) ?_
        (fun l ↦ hfm.sub (valM (f l)).stronglyMeasurable.aestronglyMeasurable)
        (hfm.sub hg_meas.aestronglyMeasurable)
        ((hlim.filter_mono (ae_mono (hle_ν i))).mono fun _ hx ↦ tendsto_const_nhds.sub hx)
      filter_upwards [eventually_ge_atTop K] with l hl
      rw [hrew _ (hfm.sub (valM (f l)).stronglyMeasurable.aestronglyMeasurable)]
      exact (hball_le _ i).trans (mul_le_mul_right (he_lt K m l hm hl).le _)
    calc (ENNReal.ofReal (c i))⁻¹ * (∫⁻ x in A i, ‖(⇑(valM (f m)) - g) x‖ₑ ^ p ∂μ) ^ (1 / p)
        ≤ (ENNReal.ofReal (c i))⁻¹ * (ENNReal.ofReal (c i) * ENNReal.ofReal ((1 / 2 : ℝ) ^ K)) :=
          mul_le_mul_right hint_le _
      _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ K) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (hc i)).ne'
            ENNReal.ofReal_ne_top, one_mul]
  let gAE : X →ₘ[ν] E := AEEqFun.mk g hg_meas.aestronglyMeasurable
  have hg_ae : (gAE : X → E) =ᵐ[ν] g := AEEqFun.coeFn_mk g _
  have hg_lt : N gAE < ⊤ := by
    rw [hcongr hg_ae, show g = ⇑(valM (f 0)) + -(⇑(valM (f 0)) - g) by ext x; simp]
    refine (hadd (valM (f 0)).aestronglyMeasurable
      ((valM (f 0)).aestronglyMeasurable.sub hg_meas.aestronglyMeasurable).neg).trans_lt ?_
    rw [hneg]
    exact ENNReal.add_lt_top.mpr ⟨hval_lt (f 0), (hbound 0 0 le_rfl).trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨mkM gAE hg_lt, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨K, hK⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by positivity)
    (by norm_num)).eventually (gt_mem_nhds hε)).exists
  refine ⟨K, fun m hm ↦ ?_⟩
  rw [hdist, hval_mk, hcongr (EventuallyEq.rfl.sub hg_ae)]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbound K m hm)).trans_lt
    (by rwa [ENNReal.toReal_ofReal (by positivity)])

end BanachEngine

/-! ### The generalized Morrey Banach space `MorreySpace` -/

@[expose] section GenMorreySpace

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The *generalized Morrey space* $\mathcal{M}^{p,\phi}(\mu; E)$ as a subtype of `X →ₘ[μ] E`. -/
def GenMorreySpace (n p : ℝ) (φ : ℝ → ℝ) (μ : Measure X) (E : Type*) [NormedAddCommGroup E] :
    Type _ :=
  {f : X →ₘ[μ] E // eGenMorreySeminorm n p φ μ f < ⊤}

/-- Definitional unfolding of `PaperLib.MeasureTheory.GenMorreySpace`. -/
theorem genMorreySpace_def (n p : ℝ) (φ : ℝ → ℝ) (μ : Measure X) (E : Type*)
    [NormedAddCommGroup E] :
    GenMorreySpace n p φ μ E = {f : X →ₘ[μ] E // eGenMorreySeminorm n p φ μ f < ⊤} := (rfl)

/-- Construct an element of `GenMorreySpace n p φ μ E` from `MemGenMorrey`. -/
def MemGenMorrey.toGenMorrey {E : Type*} [NormedAddCommGroup E] {n p : ℝ} {φ : ℝ → ℝ}
    {μ : Measure X} {f : X → E} (hf : MemGenMorrey n p φ μ f) : GenMorreySpace n p φ μ E :=
  ⟨AEEqFun.mk f (memGenMorrey_iff.mp hf).1, by simpa using (memGenMorrey_iff.mp hf).2⟩

namespace GenMorreySpace

variable {n p : ℝ} {φ : ℝ → ℝ} {μ : Measure X} {E : Type*} [NormedAddCommGroup E]

/-- Underlying `AEEqFun` equivalence class of an element of `GenMorreySpace`. -/
def toAEEqFun (f : GenMorreySpace n p φ μ E) : X →ₘ[μ] E := f.1

/-- Coercion from `GenMorreySpace` to `X →ₘ[μ] E`. -/
instance instCoeOutAEEqFun : CoeOut (GenMorreySpace n p φ μ E) (X →ₘ[μ] E) := ⟨toAEEqFun⟩

/-- Function coercion of an element of `GenMorreySpace` via its `AEEqFun` representative. -/
instance instCoeFun : CoeFun (GenMorreySpace n p φ μ E) (fun _ ↦ X → E) :=
  ⟨fun f ↦ (toAEEqFun f : X → E)⟩

/-- Extensionality in `GenMorreySpace` up to `μ`-a.e. equality. -/
@[ext] theorem ext {f g : GenMorreySpace n p φ μ E} (h : (f : X → E) =ᵐ[μ] (g : X → E)) : f = g :=
  Subtype.ext (AEEqFun.ext h)

/-- Every element of `GenMorreySpace` satisfies `eGenMorreySeminorm n p φ μ f < ⊤`. -/
theorem eGenMorreySeminorm_lt_top (f : GenMorreySpace n p φ μ E) :
    eGenMorreySeminorm n p φ μ f < ⊤ := f.2

/-- Every element of `GenMorreySpace` satisfies `MemGenMorrey`. -/
theorem memGenMorrey (f : GenMorreySpace n p φ μ E) : MemGenMorrey n p φ μ f :=
  memGenMorrey_iff.mpr ⟨(toAEEqFun f).aestronglyMeasurable, f.2⟩

/-- Real generalized Morrey norm on `GenMorreySpace n p φ μ E`. -/
instance instNorm : Norm (GenMorreySpace n p φ μ E) := ⟨fun f ↦ genMorreySeminorm n p φ μ f⟩

/-- Definitional unfolding of the norm on `GenMorreySpace`. -/
theorem norm_def (f : GenMorreySpace n p φ μ E) : ‖f‖ = genMorreySeminorm n p φ μ f := (rfl)

@[simp, grind =] theorem norm_toGenMorrey {f : X → E} (hf : MemGenMorrey n p φ μ f) :
    ‖hf.toGenMorrey‖ = genMorreySeminorm n p φ μ f := by
  rw [norm_def]; exact genMorreySeminorm_congr_ae (AEEqFun.coeFn_mk f (memGenMorrey_iff.mp hf).1)

/-- Additive subgroup of `X →ₘ[μ] E` cut out by `eGenMorreySeminorm n p φ μ f < ⊤`. -/
def addSubgroup [hp : Fact (1 ≤ p)] : AddSubgroup (X →ₘ[μ] E) where
  carrier := {f | eGenMorreySeminorm n p φ μ f < ⊤}
  add_mem' {f g} hf hg := by
    rw [Set.mem_ofPred_eq, eGenMorreySeminorm_congr_ae (AEEqFun.coeFn_add f g)]
    exact (eGenMorreySeminorm_add_le hp.out f.aestronglyMeasurable
      g.aestronglyMeasurable).trans_lt (ENNReal.add_lt_top.mpr ⟨hf, hg⟩)
  zero_mem' := by
    rw [Set.mem_ofPred_eq, eGenMorreySeminorm_congr_ae AEEqFun.coeFn_zero,
      eGenMorreySeminorm_zero (zero_lt_one.trans_le hp.out)]
    exact ENNReal.zero_lt_top
  neg_mem' {f} hf := by
    rwa [Set.mem_ofPred_eq, eGenMorreySeminorm_congr_ae (AEEqFun.coeFn_neg f),
      eGenMorreySeminorm_neg]

/-- Additive commutative group structure on `GenMorreySpace n p φ μ E` (`1 ≤ p`). -/
instance instAddCommGroup [Fact (1 ≤ p)] : AddCommGroup (GenMorreySpace n p φ μ E) :=
  (addSubgroup (n := n) (p := p) (φ := φ) (μ := μ) (E := E)).toAddCommGroup

@[simp] theorem toAEEqFun_zero [Fact (1 ≤ p)] :
    toAEEqFun (0 : GenMorreySpace n p φ μ E) = 0 := (rfl)

@[simp] theorem toAEEqFun_add [Fact (1 ≤ p)] (f g : GenMorreySpace n p φ μ E) :
    toAEEqFun (f + g) = toAEEqFun f + toAEEqFun g := (rfl)

@[simp] theorem toAEEqFun_neg [Fact (1 ≤ p)] (f : GenMorreySpace n p φ μ E) :
    toAEEqFun (-f) = -toAEEqFun f := (rfl)

@[simp] theorem toAEEqFun_sub [Fact (1 ≤ p)] (f g : GenMorreySpace n p φ μ E) :
    toAEEqFun (f - g) = toAEEqFun f - toAEEqFun g := (rfl)

/-- `ℝ`-submodule of `X →ₘ[μ] E` cut out by `eGenMorreySeminorm n p φ μ f < ⊤`. -/
def submodule [NormedSpace ℝ E] [hp : Fact (1 ≤ p)] : Submodule ℝ (X →ₘ[μ] E) :=
  { addSubgroup (n := n) (p := p) (φ := φ) (μ := μ) (E := E) with
    smul_mem' := fun c f hf ↦ by
      change eGenMorreySeminorm n p φ μ (c • f) < ⊤
      rw [eGenMorreySeminorm_congr_ae (AEEqFun.coeFn_smul c f),
        eGenMorreySeminorm_const_smul (zero_lt_one.trans_le hp.out)]
      exact ENNReal.mul_lt_top eNorm_lt_top hf }

/-- `ℝ`-module structure on `GenMorreySpace n p φ μ E` (`1 ≤ p`). -/
instance instModule [NormedSpace ℝ E] [Fact (1 ≤ p)] : Module ℝ (GenMorreySpace n p φ μ E) :=
  (submodule (n := n) (p := p) (φ := φ) (μ := μ) (E := E)).module

@[simp] theorem toAEEqFun_smul [NormedSpace ℝ E] [Fact (1 ≤ p)] (c : ℝ)
    (f : GenMorreySpace n p φ μ E) : toAEEqFun (c • f) = c • toAEEqFun f := (rfl)

end GenMorreySpace
end GenMorreySpace

section MorreySpaceNormed

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
  {n p : ℝ} {φ : ℝ → ℝ} {μ : Measure X} {E : Type*} [NormedAddCommGroup E]

namespace GenMorreySpace

private lemma eGenMorreySeminorm_eq_iSup_subtype [IsPosOnIoi φ] (hp : 0 < p) (f : X → E) :
    eGenMorreySeminorm n p φ μ f =
      ⨆ i : {ar : X × ℝ // 0 < ar.2},
        (ENNReal.ofReal (i.1.2 ^ (n / p) * φ i.1.2))⁻¹ *
          (∫⁻ x in Metric.ball i.1.1 i.1.2, ‖f x‖ₑ ^ p ∂μ) ^ (1 / p) := by
  rw [eGenMorreySeminorm_def, iSup_subtype, iSup_prod]
  refine iSup_congr fun a ↦ iSup_congr fun r ↦ iSup_congr fun hr ↦ ?_
  have hφr : 0 < φ r := IsPosOnIoi.pos hr
  have hrp : 0 < r ^ (n / p) := Real.rpow_pos_of_pos hr _
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp.le), ← mul_assoc,
    ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hr _), ← Real.rpow_mul hr.le,
    show -n * (1 / p) = -(n / p) by ring, Real.rpow_neg hr.le,
    ENNReal.ofReal_inv_of_pos hrp, ENNReal.ofReal_mul hrp.le, mul_comm (ENNReal.ofReal (r ^ _)),
    ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr hφr).ne') (Or.inl ENNReal.ofReal_ne_top)]

private lemma univ_ball_null (x₀ : X) (D : Set X) (hD : MeasurableSet D)
    (hz : ∀ k : ℕ, μ.restrict (Metric.ball x₀ ((k : ℝ) + 1)) D = 0) : μ D = 0 := by
  rw [← Measure.restrict_univ (μ := μ)]
  refine measure_restrict_eq_zero_of_cover hD (fun x _ ↦ ?_) hz
  obtain ⟨k, hk⟩ := exists_nat_gt (dist x x₀)
  exact Set.mem_iUnion.mpr ⟨k, Metric.mem_ball.mpr (by linarith)⟩

/-- Normed additive commutative group structure on `GenMorreySpace n p φ μ E`. -/
instance instNormedAddCommGroup [Nonempty X] [hp : Fact (1 ≤ p)] [IsPosOnIoi φ] :
    NormedAddCommGroup (GenMorreySpace n p φ μ E) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := Norm.norm
      map_zero' := by
        rw [norm_def, toAEEqFun_zero, genMorreySeminorm_congr_ae AEEqFun.coeFn_zero,
          genMorreySeminorm_zero (zero_lt_one.trans_le hp.out)]
      add_le' := fun f g ↦ by
        rw [norm_def, norm_def, norm_def, toAEEqFun_add,
          genMorreySeminorm_congr_ae (AEEqFun.coeFn_add _ _)]
        exact genMorreySeminorm_add_le hp.out f.memGenMorrey g.memGenMorrey
      neg' := fun f ↦ by
        rw [norm_def, norm_def, toAEEqFun_neg, genMorreySeminorm_congr_ae (AEEqFun.coeFn_neg _),
          genMorreySeminorm_neg]
      eq_zero_of_map_eq_zero' := fun f hf0 ↦ by
        have hp_pos : 0 < p := zero_lt_one.trans_le hp.out
        have he0 : eGenMorreySeminorm n p φ μ f = 0 := by
          rw [norm_def, genMorreySeminorm_def] at hf0
          exact ((ENNReal.toReal_eq_zero_iff _).mp hf0).resolve_right f.2.ne
        obtain ⟨x₀⟩ := ‹Nonempty X›
        refine Subtype.ext (aeeqf_eq_zero_of_cover hp_pos (univ_ball_null x₀) f.1 fun k ↦ ?_)
        have hrk : 0 < (k : ℝ) + 1 := by positivity
        rw [← nonpos_iff_eq_zero]
        refine (setLIntegral_enorm_rpow_ball_le_eGenMorreySeminorm (n := n) (φ := φ) (μ := μ)
          hp_pos (f : X → E) x₀ hrk (IsPosOnIoi.pos hrk)).trans ?_
        simp [he0, ENNReal.zero_rpow_of_pos hp_pos] }

/-- Normed `ℝ`-vector space structure on `GenMorreySpace n p φ μ E`. -/
instance instNormedSpace [NormedSpace ℝ E] [Nonempty X] [hp : Fact (1 ≤ p)] [IsPosOnIoi φ] :
    NormedSpace ℝ (GenMorreySpace n p φ μ E) where
  norm_smul_le c f := by
    rw [norm_def, norm_def, toAEEqFun_smul, genMorreySeminorm_congr_ae (AEEqFun.coeFn_smul c _),
      genMorreySeminorm_const_smul (zero_lt_one.trans_le hp.out)]

/-- **Banach completeness of `GenMorreySpace n p φ μ E`** whenever `E` is complete. -/
instance instCompleteSpace [CompleteSpace E] [Nonempty X] [hp : Fact (1 ≤ p)] [IsPosOnIoi φ] :
    CompleteSpace (GenMorreySpace n p φ μ E) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact completeSpace_of_weighted_balls hp.out toAEEqFun (fun x ↦ x.2) (fun f hf ↦ ⟨f, hf⟩)
    (fun _ _ ↦ rfl) (fun hfg ↦ eGenMorreySeminorm_congr_ae hfg)
    (fun hf hg ↦ eGenMorreySeminorm_add_le hp.out hf hg) (eGenMorreySeminorm_neg n p φ μ)
    (fun i ↦ mul_pos (Real.rpow_pos_of_pos i.2 _) (IsPosOnIoi.pos i.2))
    (fun _ ↦ Measure.restrict_le_self)
    (eGenMorreySeminorm_eq_iSup_subtype (zero_lt_one.trans_le hp.out))
    (seq := fun k ↦ ⟨(x₀, (k : ℝ) + 1), by positivity⟩) (univ_ball_null x₀) fun x y ↦ by
      rw [dist_eq_norm, norm_def, genMorreySeminorm_def, toAEEqFun_sub,
        eGenMorreySeminorm_congr_ae (AEEqFun.coeFn_sub _ _)]

end GenMorreySpace
end MorreySpaceNormed

/-! ### The bounded-domain classical Morrey Banach space `DomainMorreySpace` -/

@[expose] section DomainMorreySpace

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The *bounded-domain classical Morrey space* $\mathcal{M}^{p,\lambda}(\Omega, \mu; E)$. -/
def DomainMorreySpace (p lam : ℝ) (Ω : Set X) (μ : Measure X) (E : Type*)
    [NormedAddCommGroup E] : Type _ :=
  {f : X →ₘ[μ.restrict Ω] E // eDomainMorreySeminorm p lam Ω μ f < ⊤}

/-- Definitional unfolding of `PaperLib.MeasureTheory.DomainMorreySpace`. -/
theorem domainMorreySpace_def (p lam : ℝ) (Ω : Set X) (μ : Measure X) (E : Type*)
    [NormedAddCommGroup E] : DomainMorreySpace p lam Ω μ E =
      {f : X →ₘ[μ.restrict Ω] E // eDomainMorreySeminorm p lam Ω μ f < ⊤} := (rfl)

/-- Construct an element of `DomainMorreySpace` from `MemDomainMorrey`. -/
def MemDomainMorrey.toDomainMorrey {E : Type*} [NormedAddCommGroup E] {p lam : ℝ} {Ω : Set X}
    {μ : Measure X} {f : X → E} (hf : MemDomainMorrey p lam Ω μ f) :
    DomainMorreySpace p lam Ω μ E :=
  ⟨AEEqFun.mk f (memDomainMorrey_iff.mp hf).1, by
    rw [eDomainMorreySeminorm_congr_ae (AEEqFun.coeFn_mk f (memDomainMorrey_iff.mp hf).1)]
    exact (memDomainMorrey_iff.mp hf).2⟩

namespace DomainMorreySpace

variable {p lam : ℝ} {Ω : Set X} {μ : Measure X} {E : Type*} [NormedAddCommGroup E]

/-- Underlying `AEEqFun` equivalence class of an element of `DomainMorreySpace`. -/
def toAEEqFun (f : DomainMorreySpace p lam Ω μ E) : X →ₘ[μ.restrict Ω] E := f.1

/-- Coercion from `DomainMorreySpace` to `X →ₘ[μ.restrict Ω] E`. -/
instance instCoeOutAEEqFun : CoeOut (DomainMorreySpace p lam Ω μ E) (X →ₘ[μ.restrict Ω] E) :=
  ⟨toAEEqFun⟩

/-- Function coercion of an element of `DomainMorreySpace` via its `AEEqFun` representative. -/
instance instCoeFun : CoeFun (DomainMorreySpace p lam Ω μ E) (fun _ ↦ X → E) :=
  ⟨fun f ↦ (toAEEqFun f : X → E)⟩

/-- Extensionality in `DomainMorreySpace` up to `(μ.restrict Ω)`-a.e. equality. -/
@[ext] theorem ext {f g : DomainMorreySpace p lam Ω μ E}
    (h : (f : X → E) =ᵐ[μ.restrict Ω] (g : X → E)) : f = g := Subtype.ext (AEEqFun.ext h)

/-- Every element of `DomainMorreySpace` satisfies `MemDomainMorrey`. -/
theorem memDomainMorrey (f : DomainMorreySpace p lam Ω μ E) : MemDomainMorrey p lam Ω μ f :=
  memDomainMorrey_iff.mpr ⟨(toAEEqFun f).aestronglyMeasurable, f.2⟩

/-- Real domain Morrey norm on `DomainMorreySpace p lam Ω μ E`. -/
instance instNorm : Norm (DomainMorreySpace p lam Ω μ E) :=
  ⟨fun f ↦ domainMorreySeminorm p lam Ω μ f⟩

/-- Definitional unfolding of the norm on `DomainMorreySpace`. -/
theorem norm_def (f : DomainMorreySpace p lam Ω μ E) :
    ‖f‖ = domainMorreySeminorm p lam Ω μ f := (rfl)

/-- Additive subgroup of `X →ₘ[μ.restrict Ω] E` cut out by `eDomainMorreySeminorm p lam Ω μ f < ⊤`.
-/
def addSubgroup [hp : Fact (1 ≤ p)] : AddSubgroup (X →ₘ[μ.restrict Ω] E) where
  carrier := {f | eDomainMorreySeminorm p lam Ω μ f < ⊤}
  add_mem' {f g} hf hg := by
    rw [Set.mem_ofPred_eq, eDomainMorreySeminorm_congr_ae (AEEqFun.coeFn_add f g)]
    exact (eDomainMorreySeminorm_add_le hp.out f.aestronglyMeasurable
      g.aestronglyMeasurable).trans_lt (ENNReal.add_lt_top.mpr ⟨hf, hg⟩)
  zero_mem' := by
    rw [Set.mem_ofPred_eq, eDomainMorreySeminorm_congr_ae AEEqFun.coeFn_zero,
      eDomainMorreySeminorm_zero (zero_lt_one.trans_le hp.out)]
    exact ENNReal.zero_lt_top
  neg_mem' {f} hf := by
    rwa [Set.mem_ofPred_eq, eDomainMorreySeminorm_congr_ae (AEEqFun.coeFn_neg f),
      eDomainMorreySeminorm_neg]

/-- Additive commutative group structure on `DomainMorreySpace p lam Ω μ E` (`1 ≤ p`). -/
instance instAddCommGroup [Fact (1 ≤ p)] : AddCommGroup (DomainMorreySpace p lam Ω μ E) :=
  (addSubgroup (p := p) (lam := lam) (Ω := Ω) (μ := μ) (E := E)).toAddCommGroup

@[simp] theorem toAEEqFun_zero [Fact (1 ≤ p)] :
    toAEEqFun (0 : DomainMorreySpace p lam Ω μ E) = 0 := (rfl)

@[simp] theorem toAEEqFun_add [Fact (1 ≤ p)] (f g : DomainMorreySpace p lam Ω μ E) :
    toAEEqFun (f + g) = toAEEqFun f + toAEEqFun g := (rfl)

@[simp] theorem toAEEqFun_neg [Fact (1 ≤ p)] (f : DomainMorreySpace p lam Ω μ E) :
    toAEEqFun (-f) = -toAEEqFun f := (rfl)

@[simp] theorem toAEEqFun_sub [Fact (1 ≤ p)] (f g : DomainMorreySpace p lam Ω μ E) :
    toAEEqFun (f - g) = toAEEqFun f - toAEEqFun g := (rfl)

/-- `ℝ`-submodule of `X →ₘ[μ.restrict Ω] E` cut out by `eDomainMorreySeminorm p lam Ω μ f < ⊤`. -/
def submodule [NormedSpace ℝ E] [hp : Fact (1 ≤ p)] : Submodule ℝ (X →ₘ[μ.restrict Ω] E) :=
  { addSubgroup (p := p) (lam := lam) (Ω := Ω) (μ := μ) (E := E) with
    smul_mem' := fun c f hf ↦ by
      change eDomainMorreySeminorm p lam Ω μ (c • f) < ⊤
      rw [eDomainMorreySeminorm_congr_ae (AEEqFun.coeFn_smul c f),
        eDomainMorreySeminorm_const_smul (zero_lt_one.trans_le hp.out)]
      exact ENNReal.mul_lt_top eNorm_lt_top hf }

/-- `ℝ`-module structure on `DomainMorreySpace p lam Ω μ E` (`1 ≤ p`). -/
instance instModule [NormedSpace ℝ E] [Fact (1 ≤ p)] :
    Module ℝ (DomainMorreySpace p lam Ω μ E) :=
  (submodule (p := p) (lam := lam) (Ω := Ω) (μ := μ) (E := E)).module

@[simp] theorem toAEEqFun_smul [NormedSpace ℝ E] [Fact (1 ≤ p)] (c : ℝ)
    (f : DomainMorreySpace p lam Ω μ E) : toAEEqFun (c • f) = c • toAEEqFun f := (rfl)

end DomainMorreySpace
end DomainMorreySpace

section DomainMorreySpaceNormed

private lemma exists_countable_ball_cover_of_diam_pos {X : Type*} [PseudoMetricSpace X]
    [SecondCountableTopology X] {Ω : Set X} (hdiam : 0 < Metric.diam Ω) :
    ∃ x : ℕ → Ω, Ω ⊆ ⋃ k, Metric.ball (x k).1 (Metric.diam Ω / 2) ∩ Ω := by
  have hne : Ω.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty.mp hempty, Metric.diam_empty] at hdiam
    exact lt_irrefl 0 hdiam
  have _ : Nonempty Ω := hne.to_subtype
  obtain ⟨s, hs_cnt, hs_dense⟩ := TopologicalSpace.exists_countable_dense Ω
  obtain ⟨x, hx_eq⟩ := hs_cnt.exists_eq_range hs_dense.nonempty
  refine ⟨x, fun y hy ↦ ?_⟩
  obtain ⟨z, hzs, hdist⟩ := Metric.mem_closure_iff.mp (hs_dense ⟨y, hy⟩) _ (half_pos hdiam)
  rw [hx_eq] at hzs
  obtain ⟨k, rfl⟩ := hzs
  exact Set.mem_iUnion.mpr ⟨k, Metric.mem_ball.mpr (by simpa [Subtype.dist_eq] using hdist), hy⟩

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
  {p lam : ℝ} {Ω : Set X} {μ : Measure X} {E : Type*} [NormedAddCommGroup E]

namespace DomainMorreySpace

private lemma eDomainMorreySeminorm_eq_iSup_subtype (hp : 0 < p) (f : X → E) :
    eDomainMorreySeminorm p lam Ω μ f =
      ⨆ i : {xr : X × ℝ // xr.1 ∈ Ω ∧ xr.2 ∈ Set.Ioo 0 (Metric.diam Ω)},
        (ENNReal.ofReal (i.1.2 ^ (lam / p)))⁻¹ *
          (∫⁻ y in Metric.ball i.1.1 i.1.2 ∩ Ω, ‖f y‖ₑ ^ p ∂μ) ^ (1 / p) := by
  have hterm : ∀ x (r : ℝ), 0 < r →
      (ENNReal.ofReal (r ^ (-lam)) * ∫⁻ y in Metric.ball x r ∩ Ω, ‖f y‖ₑ ^ p ∂μ) ^ (1 / p) =
        (ENNReal.ofReal (r ^ (lam / p)))⁻¹ *
          (∫⁻ y in Metric.ball x r ∩ Ω, ‖f y‖ₑ ^ p ∂μ) ^ (1 / p) := fun x r hr ↦ by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp.le),
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hr _), ← Real.rpow_mul hr.le,
      show -lam * (1 / p) = -(lam / p) by ring, Real.rpow_neg hr.le,
      ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hr _)]
  rw [eDomainMorreySeminorm_def]
  refine le_antisymm
    (iSup₂_le fun x hx ↦ iSup₂_le fun r hr ↦
      (hterm x r hr.1).trans_le (le_iSup (fun i : {xr : X × ℝ // _} ↦
        (ENNReal.ofReal (i.1.2 ^ (lam / p)))⁻¹ *
          (∫⁻ y in Metric.ball i.1.1 i.1.2 ∩ Ω, ‖f y‖ₑ ^ p ∂μ) ^ (1 / p)) ⟨(x, r), hx, hr⟩))
    (iSup_le fun ⟨⟨x, r⟩, hx, hr⟩ ↦
      (hterm x r hr.1).symm.trans_le (le_iSup₂_of_le x hx (le_iSup₂_of_le r hr le_rfl)))

/-- Normed additive commutative group structure on `DomainMorreySpace p lam Ω μ E`. -/
instance instNormedAddCommGroup [SecondCountableTopology X] [hp : Fact (1 ≤ p)]
    [hdiam : Fact (0 < Metric.diam Ω)] :
    NormedAddCommGroup (DomainMorreySpace p lam Ω μ E) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := Norm.norm
      map_zero' := by
        rw [norm_def, domainMorreySeminorm_def, toAEEqFun_zero,
          eDomainMorreySeminorm_congr_ae AEEqFun.coeFn_zero,
          eDomainMorreySeminorm_zero (zero_lt_one.trans_le hp.out), ENNReal.toReal_zero]
      add_le' := fun f g ↦ by
        rw [norm_def, norm_def, norm_def, domainMorreySeminorm_def, toAEEqFun_add,
          eDomainMorreySeminorm_congr_ae (AEEqFun.coeFn_add _ _), ← domainMorreySeminorm_def]
        exact domainMorreySeminorm_add_le hp.out f.memDomainMorrey g.memDomainMorrey
      neg' := fun f ↦ by
        rw [norm_def, norm_def, domainMorreySeminorm_def, toAEEqFun_neg,
          eDomainMorreySeminorm_congr_ae (AEEqFun.coeFn_neg _),
          eDomainMorreySeminorm_neg, ← domainMorreySeminorm_def]
      eq_zero_of_map_eq_zero' := fun f hf0 ↦ by
        have hp_pos : 0 < p := zero_lt_one.trans_le hp.out
        have he0 : eDomainMorreySeminorm p lam Ω μ f = 0 := by
          rw [norm_def, domainMorreySeminorm_def] at hf0
          exact ((ENNReal.toReal_eq_zero_iff _).mp hf0).resolve_right f.2.ne
        obtain ⟨xk, hcov⟩ := exists_countable_ball_cover_of_diam_pos hdiam.out
        let r₀ := Metric.diam Ω / 2
        have hr₀ : r₀ ∈ Set.Ioo 0 (Metric.diam Ω) := ⟨half_pos hdiam.out, half_lt_self hdiam.out⟩
        refine Subtype.ext (aeeqf_eq_zero_of_cover hp_pos
          (fun D hD hz ↦ measure_restrict_eq_zero_of_cover hD hcov hz) f.1 fun k ↦ ?_)
        have hle : (ENNReal.ofReal (r₀ ^ (-lam)) *
            ∫⁻ y in Metric.ball (xk k).1 r₀ ∩ Ω, ‖f y‖ₑ ^ p ∂μ) ^ (1 / p) ≤ 0 := by
          rw [← he0, eDomainMorreySeminorm_def]
          exact le_iSup₂_of_le (xk k).1 (xk k).2 (le_iSup₂_of_le r₀ hr₀ le_rfl)
        have hpow := ENNReal.rpow_le_rpow hle hp_pos.le
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one,
          ENNReal.zero_rpow_of_pos hp_pos, nonpos_iff_eq_zero] at hpow
        exact (mul_eq_zero.mp hpow).resolve_left
          (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr₀.1 _)).ne' }

/-- Normed `ℝ`-vector space structure on `DomainMorreySpace p lam Ω μ E`. -/
instance instNormedSpace [NormedSpace ℝ E] [SecondCountableTopology X] [hp : Fact (1 ≤ p)]
    [Fact (0 < Metric.diam Ω)] : NormedSpace ℝ (DomainMorreySpace p lam Ω μ E) where
  norm_smul_le c f := by
    rw [norm_def, norm_def, domainMorreySeminorm_def, toAEEqFun_smul,
      eDomainMorreySeminorm_congr_ae (AEEqFun.coeFn_smul c _),
      eDomainMorreySeminorm_const_smul (zero_lt_one.trans_le hp.out), ENNReal.toReal_mul,
      toReal_eNorm, ← domainMorreySeminorm_def]

/-- **Banach completeness of `DomainMorreySpace p lam Ω μ E`** whenever `E` is complete. -/
instance instCompleteSpace [CompleteSpace E] [SecondCountableTopology X] [hp : Fact (1 ≤ p)]
    [hdiam : Fact (0 < Metric.diam Ω)] : CompleteSpace (DomainMorreySpace p lam Ω μ E) := by
  obtain ⟨xk, hcov⟩ := exists_countable_ball_cover_of_diam_pos hdiam.out
  have hr₀ : Metric.diam Ω / 2 ∈ Set.Ioo 0 (Metric.diam Ω) :=
    ⟨half_pos hdiam.out, half_lt_self hdiam.out⟩
  exact completeSpace_of_weighted_balls hp.out toAEEqFun (fun x ↦ x.2) (fun f hf ↦ ⟨f, hf⟩)
    (fun _ _ ↦ rfl) (fun hfg ↦ eDomainMorreySeminorm_congr_ae hfg)
    (fun hf hg ↦ eDomainMorreySeminorm_add_le hp.out hf hg) (eDomainMorreySeminorm_neg p lam Ω μ)
    (fun i ↦ Real.rpow_pos_of_pos i.2.2.1 _)
    (fun _ ↦ Measure.restrict_mono Set.inter_subset_right (le_refl μ))
    (eDomainMorreySeminorm_eq_iSup_subtype (zero_lt_one.trans_le hp.out))
    (seq := fun k ↦ ⟨((xk k).1, Metric.diam Ω / 2), (xk k).2, hr₀⟩)
    (fun D hD hz ↦ measure_restrict_eq_zero_of_cover hD hcov hz) fun x y ↦ by
      rw [dist_eq_norm, norm_def, domainMorreySeminorm_def, toAEEqFun_sub,
        eDomainMorreySeminorm_congr_ae (AEEqFun.coeFn_sub _ _)]

end DomainMorreySpace
end DomainMorreySpaceNormed

/-! ### Continuous embeddings between generalized Morrey spaces -/

section Embedding

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- **Forward generalized Morrey embedding** for extended seminorms under `HasBallGrowth μ n`,
`1 ≤ p₁ ≤ p₂`, and `φ₂ r ≤ C * φ₁ r`. -/
theorem eGenMorreySeminorm_le_of_weight_le (E : Type*) [SeminormedAddCommGroup E] {μ : Measure X}
    {n p₁ p₂ : ℝ} {φ₁ φ₂ : ℝ → ℝ} (hμ : HasBallGrowth μ n) (hp₁ : 1 ≤ p₁) (hp : p₁ ≤ p₂)
    (hφ₁ : ∀ r > 0, 0 < φ₁ r) (hφ₂ : ∀ r > 0, 0 < φ₂ r)
    (hdom : ∃ C > 0, ∀ r > 0, φ₂ r ≤ C * φ₁ r) :
    ∃ C' > 0, ∀ f : X → E,
      eGenMorreySeminorm n p₁ φ₁ μ f ≤ ENNReal.ofReal C' * eGenMorreySeminorm n p₂ φ₂ μ f := by
  obtain ⟨C, hC_pos, hC⟩ := hdom
  obtain ⟨Cμ, hCμ, hball⟩ := hμ.exists_bound
  have hp₁_pos : 0 < p₁ := zero_lt_one.trans_le hp₁
  have hp₂_pos : 0 < p₂ := hp₁_pos.trans_le hp
  let C' : ℝ := C * Cμ ^ (1 / p₁ - 1 / p₂)
  have hC' : 0 < C' := mul_pos hC_pos (Real.rpow_pos_of_pos hCμ _)
  refine ⟨C', hC', fun f ↦ ?_⟩
  rw [eGenMorreySeminorm_def]; refine iSup₂_le fun a r ↦ iSup_le fun hr ↦ ?_
  let ν := μ.restrict (Metric.ball a r)
  have hexp_nonneg : 0 ≤ 1 / p₁ - 1 / p₂ := sub_nonneg.mpr (one_div_le_one_div_of_le hp₁_pos hp)
  have hholder_ball : (∫⁻ x, ‖f x‖ₑ ^ p₁ ∂ν) ^ (1 / p₁) ≤
      (ENNReal.ofReal (Cμ * r ^ n)) ^ (1 / p₁ - 1 / p₂) * (∫⁻ x, ‖f x‖ₑ ^ p₂ ∂ν) ^ (1 / p₂) := by
    rcases hp.eq_or_lt with rfl | hlt
    · simp
    · let s : ℝ := p₂ / p₁
      have hs : 1 < s := (one_lt_div hp₁_pos).mpr hlt
      let q : ℝ := Real.conjExponent s
      have hsq : s.HolderConjugate q := Real.HolderConjugate.conjExponent hs
      have h1q : 1 / q = 1 - p₁ / p₂ := by
        have h := hsq.inv_add_inv_eq_one
        have hs_inv : s⁻¹ = p₁ / p₂ := by simp [s, inv_div]
        linarith [one_div q]
      have h_int : ∫⁻ x, ‖f x‖ₑ ^ p₁ ∂ν ≤
          (∫⁻ x, ‖f x‖ₑ ^ p₂ ∂ν) ^ (p₁ / p₂) * (ν Set.univ) ^ (1 - p₁ / p₂) := by
        rw [lintegral_def]; refine iSup₂_le fun u hu ↦ ?_
        let u1 : X → ℝ≥0∞ := fun x ↦ u x
        let c1 : X → ℝ≥0∞ := fun _ ↦ 1
        rw [← SimpleFunc.lintegral_eq_lintegral,
          show (∫⁻ x, u x ∂ν) = ∫⁻ x, (u1 * c1) x ∂ν by simp [u1, c1]]
        refine (ENNReal.lintegral_mul_le_Lp_mul_Lq ν hsq u.measurable.aemeasurable
          aemeasurable_const).trans ?_
        have hu_le : ∀ x, u1 x ^ s ≤ ‖f x‖ₑ ^ p₂ := fun x ↦
          (ENNReal.rpow_le_rpow (hu x) (by positivity)).trans_eq
            (by rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hp₁_pos.ne'])
        rw [one_div_div p₂ p₁, h1q, show (∫⁻ x, c1 x ^ q ∂ν) = ν Set.univ by simp [c1]]
        exact mul_le_mul' (ENNReal.rpow_le_rpow (lintegral_mono hu_le) (by positivity)) le_rfl
      calc (∫⁻ x, ‖f x‖ₑ ^ p₁ ∂ν) ^ (1 / p₁)
          ≤ ((∫⁻ x, ‖f x‖ₑ ^ p₂ ∂ν) ^ (p₁ / p₂) * (ν Set.univ) ^ (1 - p₁ / p₂)) ^ (1 / p₁) :=
            ENNReal.rpow_le_rpow h_int (one_div_nonneg.mpr hp₁_pos.le)
        _ = (ν Set.univ) ^ (1 / p₁ - 1 / p₂) * (∫⁻ x, ‖f x‖ₑ ^ p₂ ∂ν) ^ (1 / p₂) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp₁_pos.le),
              ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
              show p₁ / p₂ * (1 / p₁) = 1 / p₂ by field_simp,
              show (1 - p₁ / p₂) * (1 / p₁) = 1 / p₁ - 1 / p₂ by field_simp, mul_comm]
        _ ≤ (ENNReal.ofReal (Cμ * r ^ n)) ^ (1 / p₁ - 1 / p₂) *
              (∫⁻ x, ‖f x‖ₑ ^ p₂ ∂ν) ^ (1 / p₂) := by
            rw [Measure.restrict_apply_univ]
            exact mul_le_mul' (ENNReal.rpow_le_rpow (hball a hr) hexp_nonneg) le_rfl
  have hφ_inv : (ENNReal.ofReal (φ₁ r))⁻¹ ≤ ENNReal.ofReal C * (ENNReal.ofReal (φ₂ r))⁻¹ := by
    rw [← ENNReal.ofReal_inv_of_pos (hφ₁ r hr), ← ENNReal.ofReal_inv_of_pos (hφ₂ r hr),
      ← ENNReal.ofReal_mul hC_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ (hφ₁ r hr) (hφ₂ r hr), one_mul]
    exact hC r hr
  have hscale : ENNReal.ofReal C * ((ENNReal.ofReal (r ^ (-n))) ^ (1 / p₁) *
        (ENNReal.ofReal (Cμ * r ^ n)) ^ (1 / p₁ - 1 / p₂)) =
      ENNReal.ofReal C' * (ENNReal.ofReal (r ^ (-n))) ^ (1 / p₂) := by
    rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hr _),
      ENNReal.ofReal_rpow_of_pos (mul_pos hCμ (Real.rpow_pos_of_pos hr _)),
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hr _),
      ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hr _) _).le,
      ← ENNReal.ofReal_mul hC_pos.le, ← ENNReal.ofReal_mul hC'.le]
    congr 1
    rw [Real.mul_rpow hCμ.le (Real.rpow_pos_of_pos hr _).le, ← Real.rpow_mul hr.le,
      ← Real.rpow_mul hr.le, ← Real.rpow_mul hr.le]
    calc C * (r ^ (-n * (1 / p₁)) * (Cμ ^ (1 / p₁ - 1 / p₂) * r ^ (n * (1 / p₁ - 1 / p₂))))
        = C' * (r ^ (-n * (1 / p₁)) * r ^ (n * (1 / p₁ - 1 / p₂))) := by simp [C']; ring
      _ = C' * r ^ (-n * (1 / p₂)) := by rw [← Real.rpow_add hr]; congr 2; ring
  have hsup₂ : (ENNReal.ofReal (φ₂ r))⁻¹ *
      (ENNReal.ofReal (r ^ (-n)) * ∫⁻ x, ‖f x‖ₑ ^ p₂ ∂ν) ^ (1 / p₂) ≤
      eGenMorreySeminorm n p₂ φ₂ μ f := by
    rw [eGenMorreySeminorm_def]; exact le_iSup₂_of_le a r (le_iSup_of_le hr le_rfl)
  calc (ENNReal.ofReal (φ₁ r))⁻¹ * (ENNReal.ofReal (r ^ (-n)) * ∫⁻ x, ‖f x‖ₑ ^ p₁ ∂ν) ^ (1 / p₁)
      = (ENNReal.ofReal (φ₁ r))⁻¹ * (ENNReal.ofReal (r ^ (-n))) ^ (1 / p₁) *
          (∫⁻ x, ‖f x‖ₑ ^ p₁ ∂ν) ^ (1 / p₁) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp₁_pos.le), mul_assoc]
    _ ≤ (ENNReal.ofReal C * (ENNReal.ofReal (φ₂ r))⁻¹) * (ENNReal.ofReal (r ^ (-n))) ^ (1 / p₁) *
          ((ENNReal.ofReal (Cμ * r ^ n)) ^ (1 / p₁ - 1 / p₂) *
            (∫⁻ x, ‖f x‖ₑ ^ p₂ ∂ν) ^ (1 / p₂)) :=
        mul_le_mul' (mul_le_mul' hφ_inv le_rfl) hholder_ball
    _ = (ENNReal.ofReal (φ₂ r))⁻¹ * ((ENNReal.ofReal C * ((ENNReal.ofReal (r ^ (-n))) ^ (1 / p₁) *
            (ENNReal.ofReal (Cμ * r ^ n)) ^ (1 / p₁ - 1 / p₂))) *
          (∫⁻ x, ‖f x‖ₑ ^ p₂ ∂ν) ^ (1 / p₂)) := by ring
    _ = ENNReal.ofReal C' * ((ENNReal.ofReal (φ₂ r))⁻¹ *
          (ENNReal.ofReal (r ^ (-n)) * ∫⁻ x, ‖f x‖ₑ ^ p₂ ∂ν) ^ (1 / p₂)) := by
        rw [hscale, ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp₂_pos.le)]; ring
    _ ≤ ENNReal.ofReal C' * eGenMorreySeminorm n p₂ φ₂ μ f := mul_le_mul_right hsup₂ _

/-- Forward generalized Morrey embedding for `MemGenMorrey` and real-valued seminorms. -/
theorem genMorreySeminorm_le_of_weight_le (E : Type*) [SeminormedAddCommGroup E] {μ : Measure X}
    {n p₁ p₂ : ℝ} {φ₁ φ₂ : ℝ → ℝ} (hμ : HasBallGrowth μ n) (hp₁ : 1 ≤ p₁) (hp : p₁ ≤ p₂)
    (hφ₁ : ∀ r > 0, 0 < φ₁ r) (hφ₂ : ∀ r > 0, 0 < φ₂ r)
    (hdom : ∃ C > 0, ∀ r > 0, φ₂ r ≤ C * φ₁ r) :
    ∃ C' > 0, ∀ f : X → E, MemGenMorrey n p₂ φ₂ μ f →
      MemGenMorrey n p₁ φ₁ μ f ∧
        genMorreySeminorm n p₁ φ₁ μ f ≤ C' * genMorreySeminorm n p₂ φ₂ μ f := by
  obtain ⟨C', hC', hbound⟩ := eGenMorreySeminorm_le_of_weight_le E hμ hp₁ hp hφ₁ hφ₂ hdom
  refine ⟨C', hC', fun f hf ↦ ?_⟩
  rw [memGenMorrey_iff] at hf ⊢
  refine ⟨⟨hf.1, (hbound f).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2)⟩, ?_⟩
  have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.2.ne) (hbound f)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC'.le, ← genMorreySeminorm_def,
    ← genMorreySeminorm_def] at hle

/-- **Sharp weight characterization of continuous generalized Morrey embeddings**. -/
theorem exists_weight_le_iff_genMorrey_embedding [OpensMeasurableSpace X] {μ : Measure X} {a₀ : X}
    {n p₁ p₂ : ℝ} {φ₁ φ₂ : ℝ → ℝ} (hμ : HasBallGrowth μ n) (hlow : HasLowerBallGrowthAt μ n a₀)
    (hφ₁ : IsMorreyWeight n p₁ φ₁) (hφ₂ : IsMorreyWeight n p₂ φ₂) (hp : p₁ ≤ p₂) :
    (∃ C > 0, ∀ r > 0, φ₂ r ≤ C * φ₁ r) ↔
      (∃ C' > 0, ∀ f : X → ℝ, MemGenMorrey n p₂ φ₂ μ f →
        MemGenMorrey n p₁ φ₁ μ f ∧
          genMorreySeminorm n p₁ φ₁ μ f ≤ C' * genMorreySeminorm n p₂ φ₂ μ f) := by
  refine ⟨genMorreySeminorm_le_of_weight_le ℝ hμ hφ₁.one_le_p hp hφ₁.pos hφ₂.pos, ?_⟩
  rintro ⟨C', hC', hemb⟩
  obtain ⟨cμ, hcμ, hball_low⟩ := hasLowerBallGrowthAt_iff.mp hlow
  obtain ⟨C₂, hC₂, hup₂⟩ := eGenMorreySeminorm_indicator_ball_le hμ hφ₂
  have hp₁_pos : 0 < p₁ := zero_lt_one.trans_le hφ₁.one_le_p
  have hcμ_pow : 0 < cμ ^ (1 / p₁) := Real.rpow_pos_of_pos hcμ _
  have hC₂_pos : 0 < C₂ := zero_lt_one.trans hC₂
  refine ⟨C' * C₂ / cμ ^ (1 / p₁), div_pos (mul_pos hC' hC₂_pos) hcμ_pow, fun r hr ↦ ?_⟩
  let fr := (Metric.ball a₀ r).indicator (fun _ ↦ (1 : ℝ))
  obtain ⟨hmem₁, hineq⟩ := hemb fr (memGenMorrey_iff.mpr
    ⟨aestronglyMeasurable_const.indicator measurableSet_ball,
      (hup₂ a₀ hr).trans_lt ENNReal.ofReal_lt_top⟩)
  have hφ₁r : 0 < φ₁ r := hφ₁.pos hr
  have hφ₂r : 0 < φ₂ r := hφ₂.pos hr
  have hlow₁ : cμ ^ (1 / p₁) / φ₁ r ≤ genMorreySeminorm n p₁ φ₁ μ fr := by
    have hle : ENNReal.ofReal (cμ ^ (1 / p₁) / φ₁ r) ≤ eGenMorreySeminorm n p₁ φ₁ μ fr := by
      refine le_trans ?_ (le_eGenMorreySeminorm_indicator_ball a₀ hr)
      have hprod : ENNReal.ofReal cμ ≤ ENNReal.ofReal (r ^ (-n)) * μ (Metric.ball a₀ r) := by
        refine le_of_eq_of_le ?_ (mul_le_mul_right (hball_low hr) _)
        rw [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hr _).le]; congr 1
        rw [show r ^ (-n) * (cμ * r ^ n) = cμ * (r ^ (-n) * r ^ n) by ring,
          ← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero, mul_one]
      rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_pos.mpr hφ₁r).le,
        ENNReal.ofReal_inv_of_pos hφ₁r, ← ENNReal.ofReal_rpow_of_pos hcμ]
      exact mul_le_mul_right (ENNReal.rpow_le_rpow hprod (one_div_nonneg.mpr hp₁_pos.le)) _
    have h := ENNReal.toReal_mono (memGenMorrey_iff.mp hmem₁).2.ne hle
    rwa [ENNReal.toReal_ofReal (div_pos hcμ_pow hφ₁r).le, ← genMorreySeminorm_def] at h
  have hup₂_real : genMorreySeminorm n p₂ φ₂ μ fr ≤ C₂ / φ₂ r := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hup₂ a₀ hr)
    rwa [ENNReal.toReal_ofReal (div_pos hC₂_pos hφ₂r).le, ← genMorreySeminorm_def] at h
  have hcomb : cμ ^ (1 / p₁) / φ₁ r ≤ C' * C₂ / φ₂ r :=
    hlow₁.trans (hineq.trans ((mul_le_mul_of_nonneg_left hup₂_real hC'.le).trans_eq
      (mul_div_assoc' C' C₂ (φ₂ r))))
  rw [div_le_div_iff₀ hφ₁r hφ₂r] at hcomb
  rw [div_mul_eq_mul_div, le_div_iff₀ hcμ_pow]; linarith
end Embedding

/-! ### Generalized Morrey Hölder inequalities -/

section Holder

variable {X R : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [SeminormedRing R]

/-- **Generalized Morrey Hölder inequality** for extended seminorms (`1 < p`, `1 / p + 1 / q = 1`).
-/
theorem eGenMorreySeminorm_mul_le {μ : Measure X} {n p q : ℝ} (hp : 1 < p)
    (hpq : 1 / p + 1 / q = 1) {φ₁ φ₂ : ℝ → ℝ} (hφ₁ : ∀ r > 0, 0 < φ₁ r)
    (hφ₂ : ∀ r > 0, 0 < φ₂ r) {f g : X → R} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) :
    eGenMorreySeminorm n 1 (fun r ↦ φ₁ r * φ₂ r) μ (fun x ↦ f x * g x) ≤
      eGenMorreySeminorm n p φ₁ μ f * eGenMorreySeminorm n q φ₂ μ g := by
  have hconj : p.HolderConjugate q :=
    Real.holderConjugate_iff.mpr ⟨hp, by simpa [one_div] using hpq⟩
  have hp0 : 0 ≤ 1 / p := one_div_nonneg.mpr hconj.pos.le
  have hq0 : 0 ≤ 1 / q := one_div_nonneg.mpr hconj.symm.pos.le
  rw [eGenMorreySeminorm_def]
  refine iSup₂_le fun a r ↦ iSup_le fun hr ↦ ?_
  let ν := μ.restrict (Metric.ball a r)
  have h_int : ∫⁻ x, ‖f x * g x‖ₑ ^ (1 : ℝ) ∂ν ≤
      (∫⁻ x, ‖f x‖ₑ ^ p ∂ν) ^ (1 / p) * (∫⁻ x, ‖g x‖ₑ ^ q ∂ν) ^ (1 / q) := by
    refine (lintegral_mono fun x ↦ ?_).trans
      (ENNReal.lintegral_mul_le_Lp_mul_Lq ν hconj hf.restrict.eNorm hg.restrict.eNorm)
    rw [ENNReal.rpow_one, Pi.mul_apply]
    simp only [eNorm_eq_nnNorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe, nnNorm_mul_le]
  have hφ_inv : (ENNReal.ofReal (φ₁ r * φ₂ r))⁻¹ =
      (ENNReal.ofReal (φ₁ r))⁻¹ * (ENNReal.ofReal (φ₂ r))⁻¹ := by
    rw [← ENNReal.ofReal_inv_of_pos (mul_pos (hφ₁ r hr) (hφ₂ r hr)), mul_inv,
      ENNReal.ofReal_mul (inv_pos.mpr (hφ₁ r hr)).le, ENNReal.ofReal_inv_of_pos (hφ₁ r hr),
      ENNReal.ofReal_inv_of_pos (hφ₂ r hr)]
  have hr_split : ENNReal.ofReal (r ^ (-n)) =
      (ENNReal.ofReal (r ^ (-n))) ^ (1 / p) * (ENNReal.ofReal (r ^ (-n))) ^ (1 / q) := by
    rw [← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr _)).ne'
      ENNReal.ofReal_ne_top, hpq, ENNReal.rpow_one]
  have hsup_f : (ENNReal.ofReal (φ₁ r))⁻¹ *
      (ENNReal.ofReal (r ^ (-n)) * ∫⁻ x, ‖f x‖ₑ ^ p ∂ν) ^ (1 / p) ≤
      eGenMorreySeminorm n p φ₁ μ f := by
    rw [eGenMorreySeminorm_def]; exact le_iSup₂_of_le a r (le_iSup_of_le hr le_rfl)
  have hsup_g : (ENNReal.ofReal (φ₂ r))⁻¹ *
      (ENNReal.ofReal (r ^ (-n)) * ∫⁻ x, ‖g x‖ₑ ^ q ∂ν) ^ (1 / q) ≤
      eGenMorreySeminorm n q φ₂ μ g := by
    rw [eGenMorreySeminorm_def]; exact le_iSup₂_of_le a r (le_iSup_of_le hr le_rfl)
  rw [div_one, ENNReal.rpow_one, hφ_inv, hr_split]
  calc ((ENNReal.ofReal (φ₁ r))⁻¹ * (ENNReal.ofReal (φ₂ r))⁻¹) *
        (((ENNReal.ofReal (r ^ (-n))) ^ (1 / p) * (ENNReal.ofReal (r ^ (-n))) ^ (1 / q)) *
          ∫⁻ x, ‖f x * g x‖ₑ ^ (1 : ℝ) ∂ν)
      ≤ ((ENNReal.ofReal (φ₁ r))⁻¹ * (ENNReal.ofReal (φ₂ r))⁻¹) *
          (((ENNReal.ofReal (r ^ (-n))) ^ (1 / p) * (ENNReal.ofReal (r ^ (-n))) ^ (1 / q)) *
            ((∫⁻ x, ‖f x‖ₑ ^ p ∂ν) ^ (1 / p) * (∫⁻ x, ‖g x‖ₑ ^ q ∂ν) ^ (1 / q))) :=
        mul_le_mul_right (mul_le_mul_right h_int _) _
    _ = ((ENNReal.ofReal (φ₁ r))⁻¹ *
          (ENNReal.ofReal (r ^ (-n)) * ∫⁻ x, ‖f x‖ₑ ^ p ∂ν) ^ (1 / p)) *
        ((ENNReal.ofReal (φ₂ r))⁻¹ *
          (ENNReal.ofReal (r ^ (-n)) * ∫⁻ x, ‖g x‖ₑ ^ q ∂ν) ^ (1 / q)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0, ENNReal.mul_rpow_of_nonneg _ _ hq0]; ring
    _ ≤ eGenMorreySeminorm n p φ₁ μ f * eGenMorreySeminorm n q φ₂ μ g := mul_le_mul' hsup_f hsup_g

/-- Pointwise multiplication maps `MemGenMorrey n p φ₁ μ × MemGenMorrey n q φ₂ μ` into
`MemGenMorrey n 1 (φ₁ * φ₂) μ` for conjugate exponents `1 / p + 1 / q = 1`. -/
theorem MemGenMorrey.mul {μ : Measure X} {n p q : ℝ} (hp : 1 < p) (hpq : 1 / p + 1 / q = 1)
    {φ₁ φ₂ : ℝ → ℝ} (hφ₁ : ∀ r > 0, 0 < φ₁ r) (hφ₂ : ∀ r > 0, 0 < φ₂ r) {f g : X → R}
    (hf : MemGenMorrey n p φ₁ μ f) (hg : MemGenMorrey n q φ₂ μ g) :
    MemGenMorrey n 1 (fun r ↦ φ₁ r * φ₂ r) μ (fun x ↦ f x * g x) := by
  rw [memGenMorrey_iff] at hf hg ⊢
  exact ⟨hf.1.mul hg.1,
    (eGenMorreySeminorm_mul_le hp hpq hφ₁ hφ₂ hf.1 hg.1).trans_lt (ENNReal.mul_lt_top hf.2 hg.2)⟩

/-- **Generalized Morrey Hölder inequality** for real-valued seminorms. -/
theorem genMorreySeminorm_mul_le {μ : Measure X} {n p q : ℝ} (hp : 1 < p)
    (hpq : 1 / p + 1 / q = 1) {φ₁ φ₂ : ℝ → ℝ} (hφ₁ : ∀ r > 0, 0 < φ₁ r)
    (hφ₂ : ∀ r > 0, 0 < φ₂ r) {f g : X → R} (hf : MemGenMorrey n p φ₁ μ f)
    (hg : MemGenMorrey n q φ₂ μ g) :
    genMorreySeminorm n 1 (fun r ↦ φ₁ r * φ₂ r) μ (fun x ↦ f x * g x) ≤
      genMorreySeminorm n p φ₁ μ f * genMorreySeminorm n q φ₂ μ g := by
  rw [memGenMorrey_iff] at hf hg
  have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top hf.2.ne hg.2.ne)
    (eGenMorreySeminorm_mul_le hp hpq hφ₁ hφ₂ hf.1 hg.1)
  rwa [ENNReal.toReal_mul, ← genMorreySeminorm_def, ← genMorreySeminorm_def,
    ← genMorreySeminorm_def] at hle

/-- Bounded-weight generalized Morrey Hölder inequality for extended seminorms (`ψ r ≤ M`). -/
theorem eGenMorreySeminorm_mul_le_of_bddAbove {μ : Measure X} {n p q M : ℝ} (hp : 1 < p)
    (hpq : 1 / p + 1 / q = 1) {φ ψ : ℝ → ℝ} (hφ : ∀ r > 0, 0 < φ r) (hψ : ∀ r > 0, 0 < ψ r)
    (hM : ∀ r > 0, ψ r ≤ M) {f g : X → R} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) :
    eGenMorreySeminorm n 1 φ μ (fun x ↦ f x * g x) ≤
      ENNReal.ofReal M * (eGenMorreySeminorm n p φ μ f * eGenMorreySeminorm n q ψ μ g) := by
  have hM_pos : 0 < M := (hψ 1 zero_lt_one).trans_le (hM 1 zero_lt_one)
  refine le_trans ?_ (mul_le_mul_right (eGenMorreySeminorm_mul_le (n := n) hp hpq hφ hψ hf hg) _)
  rw [eGenMorreySeminorm_def]; refine iSup₂_le fun a r ↦ iSup_le fun hr ↦ ?_
  have hinv : (ENNReal.ofReal (φ r))⁻¹ ≤ ENNReal.ofReal M * (ENNReal.ofReal (φ r * ψ r))⁻¹ := by
    have hpos_prod : 0 < φ r * ψ r := mul_pos (hφ r hr) (hψ r hr)
    rw [← ENNReal.ofReal_inv_of_pos (hφ r hr), ← ENNReal.ofReal_inv_of_pos hpos_prod,
      ← ENNReal.ofReal_mul hM_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ (hφ r hr) hpos_prod, one_mul,
      mul_comm M]; exact mul_le_mul_of_nonneg_left (hM r hr) (hφ r hr).le
  have hsup : (ENNReal.ofReal (φ r * ψ r))⁻¹ *
      (ENNReal.ofReal (r ^ (-n)) * ∫⁻ x in Metric.ball a r, ‖f x * g x‖ₑ ^ (1 : ℝ) ∂μ) ^
        ((1 : ℝ) / 1) ≤ eGenMorreySeminorm n 1 (fun r ↦ φ r * ψ r) μ (fun x ↦ f x * g x) := by
    rw [eGenMorreySeminorm_def]; exact le_iSup₂_of_le a r (le_iSup_of_le hr le_rfl)
  exact (mul_le_mul' hinv le_rfl).trans_eq (mul_assoc _ _ _) |>.trans (mul_le_mul_right hsup _)

/-- **Bounded-weight generalized Morrey Hölder corollary** (`∀ r > 0, ψ r ≤ M`). -/
theorem genMorreySeminorm_mul_le_of_bddAbove {μ : Measure X} {n p q M : ℝ} (hp : 1 < p)
    (hpq : 1 / p + 1 / q = 1) {φ ψ : ℝ → ℝ} (hφ : ∀ r > 0, 0 < φ r) (hψ : ∀ r > 0, 0 < ψ r)
    (hM : ∀ r > 0, ψ r ≤ M) {f g : X → R} (hf : MemGenMorrey n p φ μ f)
    (hg : MemGenMorrey n q ψ μ g) :
    MemGenMorrey n 1 φ μ (fun x ↦ f x * g x) ∧ genMorreySeminorm n 1 φ μ (fun x ↦ f x * g x) ≤
      M * genMorreySeminorm n p φ μ f * genMorreySeminorm n q ψ μ g := by
  rw [memGenMorrey_iff] at hf hg
  have hM_pos : 0 < M := (hψ 1 zero_lt_one).trans_le (hM 1 zero_lt_one)
  have he := eGenMorreySeminorm_mul_le_of_bddAbove (n := n) hp hpq hφ hψ hM hf.1 hg.1
  have hfin := ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := M)) (ENNReal.mul_lt_top hf.2 hg.2)
  refine ⟨memGenMorrey_iff.mpr ⟨hf.1.mul hg.1, he.trans_lt hfin⟩, ?_⟩
  have hle := ENNReal.toReal_mono hfin.ne he
  rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hM_pos.le,
    ← genMorreySeminorm_def, ← genMorreySeminorm_def, ← genMorreySeminorm_def, ← mul_assoc] at hle
end Holder

/-! ### Bridge to classical closed-ball Morrey seminorms -/

section ClassicalMorreyBridge

private lemma rpow_morrey_weight_factor {X E : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [SeminormedAddCommGroup E] (μ : Measure X) (n : ℝ) {p : ℝ} (hp : 0 < p) (lam : ℝ)
    (f : X → E) (a : X) {r : ℝ} (hr : 0 < r) :
    (ENNReal.ofReal (r ^ ((lam - n) / p)))⁻¹ *
      (ENNReal.ofReal (r ^ (-n)) * ∫⁻ y in Metric.ball a r, ‖f y‖ₑ ^ p ∂μ) ^ (1 / p) =
      (ENNReal.ofReal (r ^ (-lam)) * ∫⁻ y in Metric.ball a r, ‖f y‖ₑ ^ p ∂μ) ^ (1 / p) := by
  have hrp : 0 < r ^ ((lam - n) / p) := Real.rpow_pos_of_pos hr _
  rw [← ENNReal.ofReal_inv_of_pos hrp, ← Real.rpow_neg hr.le,
    show -((lam - n) / p) = (n - lam) * (1 / p) by ring,
    Real.rpow_mul hr.le, ← ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hr _),
    ← ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp.le), ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hr _).le, ← Real.rpow_add hr,
    show n - lam + -n = -lam by ring]

/-- **Open-ball power-weight upper bound by classical closed-ball `eMorreySeminorm`**:
for `0 < p` and any `n, lam : ℝ`, the generalized Morrey seminorm with weight
`r ↦ r ^ ((lam - n) / p)` is bounded above by `eMorreySeminorm μ p lam f`. -/
theorem eGenMorreySeminorm_rpow_le_eMorreySeminorm {X E : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [SeminormedAddCommGroup E] (μ : Measure X) (n : ℝ) {p : ℝ} (hp : 0 < p)
    (lam : ℝ) (f : X → E) :
    eGenMorreySeminorm n p (fun r ↦ r ^ ((lam - n) / p)) μ f ≤ eMorreySeminorm μ p lam f := by
  rw [eGenMorreySeminorm_def, eMorreySeminorm_def]
  refine iSup₂_le fun a r ↦ iSup_le fun hr ↦ ?_
  rw [rpow_morrey_weight_factor μ n hp lam f a hr]
  refine ENNReal.rpow_le_rpow ?_ (one_div_nonneg.mpr hp.le)
  exact (mul_le_mul_right (lintegral_mono_set Metric.ball_subset_closedBall) _).trans
    (le_eMorreySeminormPow a hr)

/-- **Classical closed-ball `eMorreySeminorm` bound by open-ball power-weight seminorm**:
for `0 < p` and any `n, lam : ℝ`, `eMorreySeminorm μ p lam f` is at most
`ENNReal.ofReal (max 1 (2 ^ lam)) ^ (1 / p)` times
`eGenMorreySeminorm n p (fun r ↦ r ^ ((lam - n) / p)) μ f`. -/
theorem eMorreySeminorm_le_max_mul_eGenMorreySeminorm_rpow {X E : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [SeminormedAddCommGroup E] (μ : Measure X) (n : ℝ) {p : ℝ} (hp : 0 < p)
    (lam : ℝ) (f : X → E) :
    eMorreySeminorm μ p lam f ≤
      ENNReal.ofReal (max 1 (2 ^ lam)) ^ (1 / p) *
        eGenMorreySeminorm n p (fun r ↦ r ^ ((lam - n) / p)) μ f := by
  rw [eMorreySeminorm_def]
  refine (ENNReal.rpow_le_rpow (eMorreySeminormPow_le_max_mul_iSup_openBall μ p lam f)
    (one_div_nonneg.mpr hp.le)).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp.le)]
  refine mul_le_mul_right ?_ _
  rw [← ENNReal.rpow_le_rpow_iff hp, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne',
    ENNReal.rpow_one]
  refine iSup₂_le fun a r ↦ iSup_le fun hr ↦ ?_
  have h1 := rpow_morrey_weight_factor μ n hp lam f a hr
  have h2 : (ENNReal.ofReal (r ^ ((lam - n) / p)))⁻¹ *
      (ENNReal.ofReal (r ^ (-n)) * ∫⁻ y in Metric.ball a r, ‖f y‖ₑ ^ p ∂μ) ^ (1 / p) ≤
      eGenMorreySeminorm n p (fun r ↦ r ^ ((lam - n) / p)) μ f := by
    rw [eGenMorreySeminorm_def]
    exact le_iSup₂_of_le a r (le_iSup_of_le hr le_rfl)
  rw [h1] at h2
  have h3 := ENNReal.rpow_le_rpow h2 hp.le
  rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one] at h3

/-- **Equivalence of power-weight `MemGenMorrey` and classical `MemMorrey`** (`0 < p`). -/
theorem memGenMorrey_rpow_iff_memMorrey {X E : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [NormedAddCommGroup E] (μ : Measure X) (n : ℝ) {p : ℝ} (hp : 0 < p) (lam : ℝ)
    (f : X → E) :
    MemGenMorrey n p (fun r ↦ r ^ ((lam - n) / p)) μ f ↔ MemMorrey μ p lam f := by
  rw [memGenMorrey_iff, memMorrey_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact (eMorreySeminorm_le_max_mul_eGenMorreySeminorm_rpow μ n hp lam f).trans_lt
      (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp.le)
        ENNReal.ofReal_ne_top) h)
  · exact (eGenMorreySeminorm_rpow_le_eMorreySeminorm μ n hp lam f).trans_lt h

/-- **Bounded-domain Morrey seminorm bound via zero-extension indicator**:
for `0 < p` and any measurable set `Ω : Set X`, `eDomainMorreySeminorm p lam Ω μ f` is bounded
above by `eMorreySeminorm μ p lam (Ω.indicator f)`. -/
theorem eDomainMorreySeminorm_le_eMorreySeminorm_indicator {X E : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup E] {p : ℝ} (hp : 0 < p)
    (lam : ℝ) {Ω : Set X} (hΩ : MeasurableSet Ω) (μ : Measure X) (f : X → E) :
    eDomainMorreySeminorm p lam Ω μ f ≤ eMorreySeminorm μ p lam (Ω.indicator f) := by
  rw [eDomainMorreySeminorm_def, eMorreySeminorm_def]
  refine iSup₂_le fun x _ ↦ iSup₂_le fun r hr ↦ ?_
  refine ENNReal.rpow_le_rpow ?_ (one_div_nonneg.mpr hp.le)
  have hint : ∫⁻ y in Metric.ball x r ∩ Ω, ‖f y‖ₑ ^ p ∂μ ≤
      ∫⁻ y in Metric.closedBall x r, ‖Ω.indicator f y‖ₑ ^ p ∂μ := by
    calc ∫⁻ y in Metric.ball x r ∩ Ω, ‖f y‖ₑ ^ p ∂μ
      _ = ∫⁻ y in Metric.ball x r ∩ Ω, ‖Ω.indicator f y‖ₑ ^ p ∂μ :=
            setLIntegral_congr_fun (measurableSet_ball.inter hΩ) fun y hy ↦ by
              simp [Set.indicator_of_mem hy.2]
      _ ≤ ∫⁻ y in Metric.closedBall x r, ‖Ω.indicator f y‖ₑ ^ p ∂μ :=
            lintegral_mono_set (Set.inter_subset_left.trans Metric.ball_subset_closedBall)
  exact (mul_le_mul_right hint _).trans (le_eMorreySeminormPow x hr.1)

/-- **Domain Morrey membership from classical Morrey membership of the zero extension**
(`0 < p`, `MeasurableSet Ω`). -/
theorem memDomainMorrey_of_memMorrey_indicator {X E : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup E] {p : ℝ} (hp : 0 < p)
    (lam : ℝ) {Ω : Set X} (hΩ : MeasurableSet Ω) {μ : Measure X} {f : X → E}
    (hf : MemMorrey μ p lam (Ω.indicator f)) :
    MemDomainMorrey p lam Ω μ f := by
  rw [memMorrey_iff] at hf
  rw [memDomainMorrey_iff]
  refine ⟨?_, (eDomainMorreySeminorm_le_eMorreySeminorm_indicator hp lam hΩ μ f).trans_lt hf.2⟩
  refine hf.1.restrict.congr ?_
  filter_upwards [ae_restrict_mem hΩ] with y hy
  exact Set.indicator_of_mem hy f

end ClassicalMorreyBridge
end PaperLib.MeasureTheory
