/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.QuantitativeRectifiability.CalderonZygmundKernel
public import PaperLib.Analysis.QuantitativeRectifiability.LipschitzExtension
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Analysis.QuantitativeRectifiability.SmearingError
import PaperLib.Analysis.QuantitativeRectifiability.BiLipschitzCZ

/-!
# Smearing Weak-`L¹` Estimate on a Bi-Lipschitz Piece

This module proves the David–Semmes smearing weak-`(1, 1)` estimate
`PaperLib.Analysis.QuantitativeRectifiability.bilipschitz_piece_smearing_weak11`: given a
$d$-Ahlfors–David regular set $E \subseteq \mathbb{R}^m$, a compact piece
$K \subseteq E \cap B(x_0, r)$ whose isometric image `euclidEmbedLeft '' K` lies inside a global
bi-Lipschitz image $\Gamma = \mathrm{range}\, g \subseteq \mathbb{R}^{m + d}$ of $\mathbb{R}^d$,
a smooth compactly supported odd wavelet $\psi$, a finite set of dyadic scales
$S : \mathrm{Finset}\;\mathbb{Z}$, and any function $f \in L^2(\mathcal{H}^d \llcorner_E)$,
the finite-scale discrete square function
$$
  x \mapsto \Bigl(\sum_{k \in S}
    \bigl(\int_E \psi_{d,k}(x - y)\, f(y)\, d\mathcal{H}^d(y)\bigr)^2\Bigr)^{1/2}
$$
satisfies a weak-`(1, 1)` estimate on $K$ with a constant depending only on
$(m, d, C, C_\Gamma, L_1, L_2, \psi)$ and independent of $S$, $E$, $K$, $x_0$, $r$, and $f$.
All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `PaperLib.Analysis.QuantitativeRectifiability.bilipschitz_piece_smearing_weak11`: weak-`(1, 1)`
  estimate on $K$ for the finite-scale discrete Littlewood–Paley square function of
  $f \in L^2(\mathcal{H}^d \llcorner_E)$.

## References

- G. David and S. Semmes, *Analysis of and on Uniformly Rectifiable Sets*, Math. Surveys Monogr. 38,
  AMS, 1993. DOI: `10.1090/surv/038`.
- G. David, *Morceaux de graphes lipschitziens et intégrales singulières sur une surface*,
  Rev. Mat. Iberoam. 4 (1988), 73–114. DOI: `10.4171/rmi/64`.
- G. David, *Wavelets and Singular Integrals on Curves and Surfaces*, Lecture Notes in Math. 1465,
  Springer, 1991. DOI: `10.1007/bfb0091544`.
-/

namespace PaperLib.Analysis.QuantitativeRectifiability

open MeasureTheory Filter
open scoped ENNReal NNReal

section SmearingWeakOneOne

private noncomputable def smearKernel {m d : ℕ}
    (Γ : Set (EuclideanSpace ℝ (Fin (m + d))))
    (p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (ρ : EuclideanSpace ℝ (Fin m) → ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin (m + d))) : ℝ :=
  (Γ ∩ Metric.ball (euclidEmbedLeft (d := d) (p y)) (ρ y)).indicator
    (fun _ ↦ ((μH[d] (Γ ∩ Metric.ball (euclidEmbedLeft (d := d) (p y)) (ρ y))).toReal)⁻¹) z

private lemma smearKernel_vol_bounds {m d : ℕ} {C_Γ ε₀ : ℝ} (hC_Γ : 0 < C_Γ) (hε₀ : 0 < ε₀)
    {Γ : Set (EuclideanSpace ℝ (Fin (m + d)))}
    (hΓ_adr : IsADRegularSetWith d C_Γ Γ) (hΓ_diam : Metric.ediam Γ = ⊤)
    {p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hp_emb : ∀ y, euclidEmbedLeft (d := d) (p y) ∈ Γ)
    {ρ : EuclideanSpace ℝ (Fin m) → ℝ} (hρ_ge : ∀ y, ε₀ ≤ ρ y) (y : EuclideanSpace ℝ (Fin m)) :
    let By := Γ ∩ Metric.ball (euclidEmbedLeft (d := d) (p y)) (ρ y)
    μH[d] By ≠ ⊤ ∧ 0 < (μH[d] By).toReal ∧ ((μH[d] By).toReal)⁻¹ ≤ C_Γ * (ε₀ ^ d)⁻¹ := by
  intro By
  have hρ_pos : 0 < ρ y := lt_of_lt_of_le hε₀ (hρ_ge y)
  have hlo := hΓ_adr.lower_bound (hp_emb y) hρ_pos (hΓ_diam ▸ le_top)
  have hhi := hΓ_adr.upper_bound (hp_emb y) hρ_pos (hΓ_diam ▸ le_top)
  have hne : μH[d] By ≠ ⊤ := (hhi.trans_lt ENNReal.ofReal_lt_top).ne
  have hvol_lo : C_Γ⁻¹ * ρ y ^ d ≤ (μH[d] By).toReal := by
    rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hne]
    exact hlo
  have hvol_pos : 0 < (μH[d] By).toReal :=
    lt_of_lt_of_le (by positivity) hvol_lo
  have hinv_le : ((μH[d] By).toReal)⁻¹ ≤ C_Γ * (ε₀ ^ d)⁻¹ := by
    rw [← inv_inv C_Γ, ← mul_inv]
    refine inv_anti₀ (by positivity) ?_
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε₀.le (hρ_ge y) d)
      (by positivity)).trans hvol_lo
  exact ⟨hne, hvol_pos, hinv_le⟩

private theorem smearKernel_measurable {m d : ℕ} {C_Γ : ℝ}
    {Γ : Set (EuclideanSpace ℝ (Fin (m + d)))} (hΓ_adr : IsADRegularSetWith d C_Γ Γ)
    {p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} (hp_meas : Measurable p)
    {ρ : EuclideanSpace ℝ (Fin m) → ℝ} (hρ_meas : Measurable ρ) :
    Measurable (fun q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (m + d)) ↦
      smearKernel (d := d) Γ p ρ q.1 q.2) := by
  have hloc_Γ : IsLocallyFiniteMeasure (μH[d].restrict Γ) := hΓ_adr.isLocallyFiniteMeasure_restrict
  have : SigmaFinite (μH[d].restrict Γ) := inferInstance
  have hBall_joint_meas : MeasurableSet
      {q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (m + d)) |
        dist q.2 (euclidEmbedLeft (d := d) (p q.1)) < ρ q.1} := by
    refine measurableSet_lt ?_ (hρ_meas.comp measurable_fst)
    exact continuous_dist.measurable.comp
      (measurable_snd.prodMk (isometry_euclidEmbedLeft.continuous.measurable.comp
        (hp_meas.comp measurable_fst)))
  let volB : EuclideanSpace ℝ (Fin m) → ℝ := fun y ↦
    (μH[d] (Γ ∩ Metric.ball (euclidEmbedLeft (d := d) (p y)) (ρ y))).toReal
  have hvolB_meas : Measurable volB := by
    have heq : volB = fun y ↦ (∫⁻ z in Γ,
        ({q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (m + d)) |
          dist q.2 (euclidEmbedLeft (d := d) (p q.1)) < ρ q.1}).indicator (fun _ ↦ 1) (y, z)
          ∂μH[d]).toReal := by
      ext y
      dsimp only [volB]
      congr 1
      have hind : (fun z ↦ ({q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (m + d)) |
            dist q.2 (euclidEmbedLeft (d := d) (p q.1)) < ρ q.1}).indicator (fun _ ↦ (1 : ℝ≥0∞))
            (y, z)) =
          (Metric.ball (euclidEmbedLeft (d := d) (p y)) (ρ y)).indicator
            (1 : EuclideanSpace ℝ (Fin (m + d)) → ℝ≥0∞) := by
        ext z
        by_cases hz : dist z (euclidEmbedLeft (d := d) (p y)) < ρ y
        · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (Metric.mem_ball.mpr hz)]; rfl
        · rw [Set.indicator_of_notMem hz,
            Set.indicator_of_notMem (by rwa [Metric.mem_ball])]
      rw [hind, lintegral_indicator_one Metric.isOpen_ball.measurableSet,
        Measure.restrict_apply Metric.isOpen_ball.measurableSet, Set.inter_comm]
    rw [heq]
    exact ENNReal.measurable_toReal.comp
      ((measurable_const.indicator hBall_joint_meas).lintegral_prod_right')
  let Sjoint : Set (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (m + d))) :=
    {q | q.2 ∈ Γ ∧ dist q.2 (euclidEmbedLeft (d := d) (p q.1)) < ρ q.1}
  have hS_meas : MeasurableSet Sjoint :=
    (measurable_snd hΓ_adr.isClosed.measurableSet).inter hBall_joint_meas
  have heq : (fun q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (m + d)) ↦
      smearKernel (d := d) Γ p ρ q.1 q.2) = Sjoint.indicator (fun q ↦ (volB q.1)⁻¹) := by
    ext ⟨y, z⟩
    dsimp only [smearKernel, volB]
    by_cases hz : z ∈ Γ ∧ dist z (euclidEmbedLeft (d := d) (p y)) < ρ y
    · have hz1 : z ∈ Γ ∩ Metric.ball (euclidEmbedLeft (d := d) (p y)) (ρ y) :=
        ⟨hz.1, Metric.mem_ball.mpr hz.2⟩
      rw [Set.indicator_of_mem hz1, Set.indicator_of_mem (show (y, z) ∈ Sjoint from hz)]
    · have hz1 : z ∉ Γ ∩ Metric.ball (euclidEmbedLeft (d := d) (p y)) (ρ y) :=
        fun h ↦ hz ⟨h.1, Metric.mem_ball.mp h.2⟩
      rw [Set.indicator_of_notMem hz1, Set.indicator_of_notMem (show (y, z) ∉ Sjoint from hz)]
  rw [heq]
  exact ((hvolB_meas.comp measurable_fst).inv).indicator hS_meas

private theorem smearKernel_nonneg {m d : ℕ}
    (Γ : Set (EuclideanSpace ℝ (Fin (m + d))))
    (p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (ρ : EuclideanSpace ℝ (Fin m) → ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin (m + d))) :
    0 ≤ smearKernel (d := d) Γ p ρ y z :=
  Set.indicator_nonneg (fun _ _ ↦ inv_nonneg.mpr ENNReal.toReal_nonneg) z

private theorem smearKernel_le {m d : ℕ} {C_Γ ε₀ : ℝ} (hC_Γ : 0 < C_Γ) (hε₀ : 0 < ε₀)
    {Γ : Set (EuclideanSpace ℝ (Fin (m + d)))}
    (hΓ_adr : IsADRegularSetWith d C_Γ Γ) (hΓ_diam : Metric.ediam Γ = ⊤)
    {p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hp_emb : ∀ y, euclidEmbedLeft (d := d) (p y) ∈ Γ)
    {ρ : EuclideanSpace ℝ (Fin m) → ℝ} (hρ_ge : ∀ y, ε₀ ≤ ρ y)
    (y : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin (m + d))) :
    smearKernel (d := d) Γ p ρ y z ≤ C_Γ * (ε₀ ^ d)⁻¹ := by
  have ⟨_, _, hinv_le⟩ := smearKernel_vol_bounds hC_Γ hε₀ hΓ_adr hΓ_diam hp_emb hρ_ge y
  dsimp only [smearKernel]
  by_cases hz : z ∈ Γ ∩ Metric.ball (euclidEmbedLeft (d := d) (p y)) (ρ y)
  · rw [Set.indicator_of_mem hz]; exact hinv_le
  · rw [Set.indicator_of_notMem hz]; positivity

private theorem smearKernel_integrable {m d : ℕ} {C_Γ ε₀ : ℝ} (hC_Γ : 0 < C_Γ) (hε₀ : 0 < ε₀)
    {Γ : Set (EuclideanSpace ℝ (Fin (m + d)))}
    (hΓ_adr : IsADRegularSetWith d C_Γ Γ) (hΓ_diam : Metric.ediam Γ = ⊤)
    {p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hp_emb : ∀ y, euclidEmbedLeft (d := d) (p y) ∈ Γ)
    {ρ : EuclideanSpace ℝ (Fin m) → ℝ} (hρ_ge : ∀ y, ε₀ ≤ ρ y)
    (y : EuclideanSpace ℝ (Fin m)) :
    Integrable (smearKernel (d := d) Γ p ρ y) (μH[d].restrict Γ) := by
  let By := Γ ∩ Metric.ball (euclidEmbedLeft (d := d) (p y)) (ρ y)
  have hBy_m : MeasurableSet By :=
    hΓ_adr.isClosed.measurableSet.inter Metric.isOpen_ball.measurableSet
  have ⟨hBy_fin, _, _⟩ := smearKernel_vol_bounds hC_Γ hε₀ hΓ_adr hΓ_diam hp_emb hρ_ge y
  change Integrable (By.indicator (fun _ ↦ ((μH[d] By).toReal)⁻¹)) (μH[d].restrict Γ)
  rw [integrable_indicator_iff hBy_m]
  exact integrableOn_const (by
    rw [Measure.restrict_apply hBy_m, Set.inter_eq_left.mpr Set.inter_subset_left]
    exact hBy_fin)

private theorem integral_smearKernel {m d : ℕ} {C_Γ ε₀ : ℝ} (hC_Γ : 0 < C_Γ) (hε₀ : 0 < ε₀)
    {Γ : Set (EuclideanSpace ℝ (Fin (m + d)))}
    (hΓ_adr : IsADRegularSetWith d C_Γ Γ) (hΓ_diam : Metric.ediam Γ = ⊤)
    {p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hp_emb : ∀ y, euclidEmbedLeft (d := d) (p y) ∈ Γ)
    {ρ : EuclideanSpace ℝ (Fin m) → ℝ} (hρ_ge : ∀ y, ε₀ ≤ ρ y)
    (y : EuclideanSpace ℝ (Fin m)) :
    ∫ z in Γ, smearKernel (d := d) Γ p ρ y z ∂μH[d] = 1 := by
  let By := Γ ∩ Metric.ball (euclidEmbedLeft (d := d) (p y)) (ρ y)
  have hBy_meas : MeasurableSet By :=
    hΓ_adr.isClosed.measurableSet.inter Metric.isOpen_ball.measurableSet
  have ⟨_, hvol_pos, _⟩ := smearKernel_vol_bounds hC_Γ hε₀ hΓ_adr hΓ_diam hp_emb hρ_ge y
  dsimp only [smearKernel]
  rw [integral_indicator hBy_meas, Measure.restrict_restrict hBy_meas,
    Set.inter_eq_left.mpr Set.inter_subset_left, setIntegral_const, smul_eq_mul,
    Measure.real_def]
  exact mul_inv_cancel₀ hvol_pos.ne'

private theorem lintegral_smearKernel {m d : ℕ} {C_Γ ε₀ : ℝ} (hC_Γ : 0 < C_Γ) (hε₀ : 0 < ε₀)
    {Γ : Set (EuclideanSpace ℝ (Fin (m + d)))}
    (hΓ_adr : IsADRegularSetWith d C_Γ Γ) (hΓ_diam : Metric.ediam Γ = ⊤)
    {p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hp_emb : ∀ y, euclidEmbedLeft (d := d) (p y) ∈ Γ)
    {ρ : EuclideanSpace ℝ (Fin m) → ℝ} (hρ_ge : ∀ y, ε₀ ≤ ρ y)
    (y : EuclideanSpace ℝ (Fin m)) :
    ∫⁻ z in Γ, ENNReal.ofReal (smearKernel (d := d) Γ p ρ y z) ∂μH[d] = 1 := by
  let By := Γ ∩ Metric.ball (euclidEmbedLeft (d := d) (p y)) (ρ y)
  have hBy_meas : MeasurableSet By :=
    hΓ_adr.isClosed.measurableSet.inter Metric.isOpen_ball.measurableSet
  have ⟨hBy_ne_top, hvol_pos, _⟩ := smearKernel_vol_bounds hC_Γ hε₀ hΓ_adr hΓ_diam hp_emb hρ_ge y
  have heq : (fun z ↦ ENNReal.ofReal (smearKernel (d := d) Γ p ρ y z)) =
      By.indicator (fun _ ↦ ENNReal.ofReal ((μH[d] By).toReal)⁻¹) := by
    ext z; dsimp only [smearKernel, By]
    by_cases hz : z ∈ Γ ∩ Metric.ball (euclidEmbedLeft (d := d) (p y)) (ρ y)
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, ENNReal.ofReal_zero]
  rw [heq, lintegral_indicator hBy_meas, Measure.restrict_restrict hBy_meas,
    Set.inter_eq_left.mpr Set.inter_subset_left, setLIntegral_const]
  have hmul : ENNReal.ofReal ((μH[d] By).toReal)⁻¹ * μH[d] By =
      ENNReal.ofReal (((μH[d] By).toReal)⁻¹ * (μH[d] By).toReal) := by
    conv_lhs => arg 2; rw [← ENNReal.ofReal_toReal hBy_ne_top]
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hvol_pos.le)]
  rw [hmul, inv_mul_cancel₀ hvol_pos.ne', ENNReal.ofReal_one]

private theorem smearKernel_eq_zero_of_le {m d : ℕ}
    {Γ : Set (EuclideanSpace ℝ (Fin (m + d)))}
    {p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {ρ : EuclideanSpace ℝ (Fin m) → ℝ}
    {y : EuclideanSpace ℝ (Fin m)} {z : EuclideanSpace ℝ (Fin (m + d))}
    (hfar : ρ y ≤ dist z (euclidEmbedLeft (d := d) (p y))) :
    smearKernel (d := d) Γ p ρ y z = 0 := by
  dsimp only [smearKernel]
  apply Set.indicator_of_notMem
  intro h
  exact not_lt_of_ge hfar (Metric.mem_ball.mp h.2)

private theorem smearPart1_memLp {m d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin m))} {Γ : Set (EuclideanSpace ℝ (Fin (m + d)))}
    {K : Set (EuclideanSpace ℝ (Fin m))} (hK_cpt : IsCompact K)
    (hK_sub : K ⊆ E) (hK_emb : euclidEmbedLeft (d := d) '' K ⊆ Γ)
    {fm : EuclideanSpace ℝ (Fin m) → ℝ} (hfm_meas : Measurable fm)
    (hfm_memLp : MemLp fm 2 (μH[d].restrict E)) :
    MemLp ((euclidEmbedLeft (d := d) '' K).indicator (fun z ↦ fm (euclidProjLeft z)))
      2 (μH[d].restrict Γ) := by
  have hKemb_meas : MeasurableSet (euclidEmbedLeft (d := d) '' K) :=
    (hK_cpt.image isometry_euclidEmbedLeft.continuous).isClosed.measurableSet
  have hH1_meas : Measurable ((euclidEmbedLeft (d := d) '' K).indicator
      (fun z ↦ fm (euclidProjLeft z))) :=
    (hfm_meas.comp (euclidProjLeftCLM m d).continuous.measurable).indicator hKemb_meas
  refine memLp_two_of_lintegral_ofReal_sq_lt_top hH1_meas.aestronglyMeasurable ?_
  have hsq : ∫⁻ z in Γ, ENNReal.ofReal
        (((euclidEmbedLeft (d := d) '' K).indicator (fun z ↦ fm (euclidProjLeft z)) z) ^ 2)
        ∂μH[d] = ∫⁻ x in K, ENNReal.ofReal (fm x ^ 2) ∂μH[d] := by
    have hind : (fun z ↦ ENNReal.ofReal
          (((euclidEmbedLeft (d := d) '' K).indicator (fun z ↦ fm (euclidProjLeft z)) z) ^ 2)) =
        (euclidEmbedLeft (d := d) '' K).indicator
          (fun z ↦ ENNReal.ofReal (fm (euclidProjLeft z) ^ 2)) := by
      ext z
      by_cases hz : z ∈ euclidEmbedLeft (d := d) '' K
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
      · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]; simp
    have hmeas_sq : Measurable (fun z : EuclideanSpace ℝ (Fin (m + d)) ↦
        ENNReal.ofReal (fm (euclidProjLeft z) ^ 2)) :=
      ENNReal.measurable_ofReal.comp
        ((hfm_meas.comp (euclidProjLeftCLM m d).continuous.measurable).pow_const 2)
    rw [hind, lintegral_indicator hKemb_meas, Measure.restrict_restrict hKemb_meas,
      Set.inter_eq_left.mpr hK_emb, ← map_euclidEmbedLeft_hausdorff,
      lintegral_map hmeas_sq isometry_euclidEmbedLeft.continuous.measurable]
    exact lintegral_congr fun x ↦ by rw [euclidProjLeft_euclidEmbedLeft]
  rw [hsq]
  refine (lintegral_mono_set hK_sub).trans_lt ?_
  rw [lintegral_ofReal_sq_eq_ofReal_integral_sq hfm_memLp]
  exact ENNReal.ofReal_lt_top

private theorem sigmaFinite_restrict_subset {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {E A : Set α} [SigmaFinite (μ.restrict E)]
    (hA_meas : MeasurableSet A) (hA_sub : A ⊆ E) : SigmaFinite (μ.restrict A) := by
  have : μ.restrict A = (μ.restrict E).restrict A := by
    rw [Measure.restrict_restrict hA_meas, Set.inter_eq_left.mpr hA_sub]
  rw [this]; exact inferInstance

private theorem smearRest_memLp {m d : ℕ} {C C_Γ ε₀ r R : ℝ}
    (hC_Γ : 0 < C_Γ) (hε₀ : 0 < ε₀) (hr : 0 < r) (hrR : r ≤ R)
    {E : Set (EuclideanSpace ℝ (Fin m))} (hE : IsADRegularSetWith d C E)
    {Γ : Set (EuclideanSpace ℝ (Fin (m + d)))}
    (hΓ_adr : IsADRegularSetWith d C_Γ Γ) (hΓ_diam : Metric.ediam Γ = ⊤)
    {x₀ : EuclideanSpace ℝ (Fin m)}
    {K : Set (EuclideanSpace ℝ (Fin m))} (hK_cpt : IsCompact K) (hK_ne : K.Nonempty)
    (hK_sub : K ⊆ E ∩ Metric.ball x₀ r) (hK_emb : euclidEmbedLeft (d := d) '' K ⊆ Γ)
    {p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} (hp_mem : ∀ y, p y ∈ K)
    {ρ : EuclideanSpace ℝ (Fin m) → ℝ} (hρ_eq : ∀ y, ρ y = max ε₀ (dist y (p y) / 4))
    {Kker : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (m + d)) → ℝ}
    (hHker_meas : Measurable (fun q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (m + d)) ↦
      Kker q.1 q.2))
    (hHker_nn : ∀ y z, 0 ≤ Kker y z)
    (hHker_le : ∀ y z, Kker y z ≤ C_Γ * (ε₀ ^ d)⁻¹)
    (hHker_supp : ∀ y z, ρ y ≤ dist z (euclidEmbedLeft (d := d) (p y)) → Kker y z = 0)
    {fm : EuclideanSpace ℝ (Fin m) → ℝ}
    (hfm_meas : Measurable fm) (hfm_int : Integrable fm (μH[d].restrict E)) :
    MemLp (fun z ↦ ∫ y in (E ∩ Metric.ball x₀ R) \ K, fm y * Kker y z ∂μH[d])
      2 (μH[d].restrict Γ) := by
  let B_loc : Set (EuclideanSpace ℝ (Fin m)) := E ∩ Metric.ball x₀ R
  let extSet : Set (EuclideanSpace ℝ (Fin m)) := B_loc \ K
  let H_smear : EuclideanSpace ℝ (Fin (m + d)) → ℝ := fun z ↦
    ∫ y in extSet, fm y * Kker y z ∂μH[d]
  have hext_meas : MeasurableSet extSet :=
    (hE.isClosed.measurableSet.inter Metric.isOpen_ball.measurableSet).diff
      hK_cpt.isClosed.measurableSet
  have hloc_E : IsLocallyFiniteMeasure (μH[d].restrict E) := hE.isLocallyFiniteMeasure_restrict
  have : SigmaFinite (μH[d].restrict E) := inferInstance
  have hsf_ext : SigmaFinite (μH[d].restrict extSet) :=
    sigmaFinite_restrict_subset hext_meas (Set.sdiff_subset.trans Set.inter_subset_left)
  have hHker_swap : Measurable (fun q : EuclideanSpace ℝ (Fin (m + d)) ×
      EuclideanSpace ℝ (Fin m) ↦ Kker q.2 q.1) :=
    hHker_meas.comp measurable_swap
  have hHsm_meas : Measurable H_smear :=
    ((hfm_meas.comp measurable_snd).mul hHker_swap).stronglyMeasurable
      |>.integral_prod_right'.measurable
  refine memLp_two_of_lintegral_ofReal_sq_lt_top hHsm_meas.aestronglyMeasurable ?_
  let R_sm : ℝ := ε₀ + (R + r) / 4 + r
  let B_sm : Set (EuclideanSpace ℝ (Fin (m + d))) :=
    Γ ∩ Metric.ball (euclidEmbedLeft (d := d) x₀) R_sm
  have hBsm_meas : MeasurableSet B_sm :=
    hΓ_adr.isClosed.measurableSet.inter Metric.isOpen_ball.measurableSet
  have hBsm_fin : μH[d] B_sm < ⊤ := by
    obtain ⟨k₀, hk₀⟩ := hK_ne
    have hsub : B_sm ⊆ Γ ∩ Metric.ball (euclidEmbedLeft (d := d) k₀) (R_sm + r) := by
      intro z hz
      refine ⟨hz.1, Metric.mem_ball.mpr ?_⟩
      have hz0 : dist z (euclidEmbedLeft (d := d) x₀) < R_sm := Metric.mem_ball.mp hz.2
      have hk0 : dist (euclidEmbedLeft (d := d) x₀) (euclidEmbedLeft (d := d) k₀) < r := by
        rw [isometry_euclidEmbedLeft.dist_eq, dist_comm]; exact Metric.mem_ball.mp (hK_sub hk₀).2
      linarith [dist_triangle z (euclidEmbedLeft (d := d) x₀) (euclidEmbedLeft (d := d) k₀)]
    exact (measure_mono hsub).trans_lt
      ((hΓ_adr.upper_bound (hK_emb ⟨k₀, hk₀, rfl⟩) (by dsimp [R_sm]; linarith)
        (hΓ_diam ▸ le_top)).trans_lt ENNReal.ofReal_lt_top)
  let M_sm : ℝ := C_Γ * (ε₀ ^ d)⁻¹ * ∫ y in E, |fm y| ∂μH[d]
  have hHsm_bdd : ∀ z ∈ Γ, |H_smear z| ≤ M_sm := fun z _ ↦ by
    have hHker_y : Measurable (fun y ↦ Kker y z) :=
      hHker_meas.comp (measurable_id.prodMk measurable_const)
    have hi1 : Integrable (fun y ↦ |fm y| * Kker y z) (μH[d].restrict extSet) := by
      have hmeas : AEStronglyMeasurable (fun y ↦ |fm y| * Kker y z) (μH[d].restrict extSet) :=
        ((continuous_abs.measurable.comp hfm_meas).mul hHker_y).aestronglyMeasurable
      have hf_ext : Integrable (fun y ↦ |fm y|) (μH[d].restrict extSet) :=
        hfm_int.norm.mono_measure
          (Measure.restrict_mono (Set.sdiff_subset.trans Set.inter_subset_left) le_rfl)
      exact (hf_ext.const_mul (C_Γ * (ε₀ ^ d)⁻¹)).mono' hmeas (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (hHker_nn y z), mul_comm]
        exact mul_le_mul_of_nonneg_right (hHker_le y z) (abs_nonneg _))
    have hf_ext_c : Integrable (fun y ↦ (C_Γ * (ε₀ ^ d)⁻¹) * |fm y|) (μH[d].restrict extSet) :=
      (hfm_int.norm.mono_measure (Measure.restrict_mono
        (Set.sdiff_subset.trans Set.inter_subset_left) le_rfl)).const_mul _
    calc |H_smear z|
        ≤ ∫ y in extSet, |fm y * Kker y z| ∂μH[d] :=
          abs_integral_le_integral_abs
      _ = ∫ y in extSet, |fm y| * Kker y z ∂μH[d] :=
          integral_congr_ae (ae_of_all _ fun y ↦ by
            dsimp only; rw [abs_mul, abs_of_nonneg (hHker_nn y z)])
      _ ≤ ∫ y in extSet, (C_Γ * (ε₀ ^ d)⁻¹) * |fm y| ∂μH[d] :=
          integral_mono hi1 hf_ext_c fun y ↦ by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hHker_le y z) (abs_nonneg _)
      _ = C_Γ * (ε₀ ^ d)⁻¹ * ∫ y in extSet, |fm y| ∂μH[d] := integral_const_mul _ _
      _ ≤ M_sm := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact setIntegral_mono_set hfm_int.norm
            (ae_of_all _ fun _ ↦ abs_nonneg _)
            (Eventually.of_forall (Set.sdiff_subset.trans Set.inter_subset_left))
  have hHsm_zero : ∀ z ∈ Γ, z ∉ B_sm → H_smear z = 0 := fun z hzΓ hzB ↦ by
    have hfar : R_sm ≤ dist z (euclidEmbedLeft (d := d) x₀) := by
      by_contra hlt; exact hzB ⟨hzΓ, Metric.mem_ball.mpr (lt_of_not_ge hlt)⟩
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
    have hyB : y ∈ Metric.ball x₀ R := hy.1.2
    have hpyB : p y ∈ Metric.ball x₀ r := (hK_sub (hp_mem y)).2
    have hdist_ypy : dist y (p y) < R + r := by
      have htri := dist_triangle y x₀ (p y)
      rw [dist_comm x₀ (p y)] at htri
      linarith [Metric.mem_ball.mp hyB, Metric.mem_ball.mp hpyB]
    have hρ_le : ρ y ≤ ε₀ + (R + r) / 4 := by
      rw [hρ_eq y]; exact max_le (by linarith) (by linarith)
    have hz_far : ρ y ≤ dist z (euclidEmbedLeft (d := d) (p y)) := by
      have htri := dist_triangle z (euclidEmbedLeft (d := d) (p y)) (euclidEmbedLeft (d := d) x₀)
      have hpy0 : dist (euclidEmbedLeft (d := d) (p y)) (euclidEmbedLeft (d := d) x₀) < r := by
        rw [isometry_euclidEmbedLeft.dist_eq]; exact Metric.mem_ball.mp hpyB
      dsimp only [R_sm] at hfar
      linarith
    rw [hHker_supp y z hz_far, mul_zero]
  calc ∫⁻ z in Γ, ENNReal.ofReal (H_smear z ^ 2) ∂μH[d]
      ≤ ∫⁻ z in Γ, B_sm.indicator (fun _ ↦ ENNReal.ofReal (M_sm ^ 2)) z ∂μH[d] := by
        refine setLIntegral_mono' hΓ_adr.isClosed.measurableSet fun z hzΓ ↦ ?_
        by_cases hzB : z ∈ B_sm
        · rw [Set.indicator_of_mem hzB]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hHsm_bdd z hzΓ) 2
        · rw [Set.indicator_of_notMem hzB, hHsm_zero z hzΓ hzB]; simp
    _ = ENNReal.ofReal (M_sm ^ 2) * μH[d] B_sm := by
        rw [lintegral_indicator hBsm_meas, Measure.restrict_restrict hBsm_meas,
          Set.inter_eq_left.mpr Set.inter_subset_left, setLIntegral_const]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hBsm_fin

private theorem smearTot_L1_le {m d : ℕ} {C C_Γ r R : ℝ} (hrR : r ≤ R)
    {E : Set (EuclideanSpace ℝ (Fin m))} (hE : IsADRegularSetWith d C E)
    {Γ : Set (EuclideanSpace ℝ (Fin (m + d)))} (hΓ_adr : IsADRegularSetWith d C_Γ Γ)
    {x₀ : EuclideanSpace ℝ (Fin m)}
    {K : Set (EuclideanSpace ℝ (Fin m))} (hK_cpt : IsCompact K)
    (hK_sub : K ⊆ E ∩ Metric.ball x₀ r) (hK_emb : euclidEmbedLeft (d := d) '' K ⊆ Γ)
    {Kker : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (m + d)) → ℝ}
    (hHker_meas : Measurable (fun q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (m + d)) ↦
      Kker q.1 q.2))
    (hHker_nn : ∀ y z, 0 ≤ Kker y z)
    (hHker_lint1 : ∀ y, ∫⁻ z in Γ, ENNReal.ofReal (Kker y z) ∂μH[d] = 1)
    {f fm : EuclideanSpace ℝ (Fin m) → ℝ}
    (hfm_meas : Measurable fm) (hfm_ae : f =ᵐ[μH[d].restrict E] fm) :
    ∫⁻ z in Γ, ENNReal.ofReal
        |(euclidEmbedLeft (d := d) '' K).indicator (fun z ↦ fm (euclidProjLeft z)) z +
          ∫ y in (E ∩ Metric.ball x₀ R) \ K, fm y * Kker y z ∂μH[d]| ∂μH[d] ≤
      ∫⁻ y in E, ENNReal.ofReal |f y| ∂μH[d] := by
  let B_loc : Set (EuclideanSpace ℝ (Fin m)) := E ∩ Metric.ball x₀ R
  let extSet : Set (EuclideanSpace ℝ (Fin m)) := B_loc \ K
  let H_part1 : EuclideanSpace ℝ (Fin (m + d)) → ℝ :=
    (euclidEmbedLeft (d := d) '' K).indicator (fun z ↦ fm (euclidProjLeft z))
  let H_smear : EuclideanSpace ℝ (Fin (m + d)) → ℝ := fun z ↦
    ∫ y in extSet, fm y * Kker y z ∂μH[d]
  have hK_sub_Bloc : K ⊆ B_loc := fun y hy ↦
    ⟨(hK_sub hy).1, Metric.ball_subset_ball hrR (hK_sub hy).2⟩
  have hext_meas : MeasurableSet extSet :=
    (hE.isClosed.measurableSet.inter Metric.isOpen_ball.measurableSet).diff
      hK_cpt.isClosed.measurableSet
  have hKemb_meas : MeasurableSet (euclidEmbedLeft (d := d) '' K) :=
    (hK_cpt.image isometry_euclidEmbedLeft.continuous).isClosed.measurableSet
  have hloc_E : IsLocallyFiniteMeasure (μH[d].restrict E) := hE.isLocallyFiniteMeasure_restrict
  have : SigmaFinite (μH[d].restrict E) := inferInstance
  have hloc_Γ : IsLocallyFiniteMeasure (μH[d].restrict Γ) := hΓ_adr.isLocallyFiniteMeasure_restrict
  have : SigmaFinite (μH[d].restrict Γ) := inferInstance
  have hsf_ext : SigmaFinite (μH[d].restrict extSet) :=
    sigmaFinite_restrict_subset hext_meas (Set.sdiff_subset.trans Set.inter_subset_left)
  have hH1_meas : Measurable H_part1 :=
    (hfm_meas.comp (euclidProjLeftCLM m d).continuous.measurable).indicator hKemb_meas
  have hH1_L1 : ∫⁻ z in Γ, ENNReal.ofReal |H_part1 z| ∂μH[d] =
      ∫⁻ x in K, ENNReal.ofReal |fm x| ∂μH[d] := by
    have hind : (fun z ↦ ENNReal.ofReal |H_part1 z|) =
        (euclidEmbedLeft (d := d) '' K).indicator
          (fun z ↦ ENNReal.ofReal |fm (euclidProjLeft z)|) := by
      ext z; dsimp only [H_part1]
      by_cases hz : z ∈ euclidEmbedLeft (d := d) '' K
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
      · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, abs_zero, ENNReal.ofReal_zero]
    have hmeas_abs : Measurable (fun z : EuclideanSpace ℝ (Fin (m + d)) ↦
        ENNReal.ofReal |fm (euclidProjLeft z)|) :=
      ENNReal.measurable_ofReal.comp
        (continuous_abs.measurable.comp
          (hfm_meas.comp (euclidProjLeftCLM m d).continuous.measurable))
    rw [hind, lintegral_indicator hKemb_meas, Measure.restrict_restrict hKemb_meas,
      Set.inter_eq_left.mpr hK_emb, ← map_euclidEmbedLeft_hausdorff,
      lintegral_map hmeas_abs isometry_euclidEmbedLeft.continuous.measurable]
    exact lintegral_congr fun x ↦ by rw [euclidProjLeft_euclidEmbedLeft]
  have hHsm_L1 : ∫⁻ z in Γ, ENNReal.ofReal |H_smear z| ∂μH[d] ≤
      ∫⁻ y in extSet, ENNReal.ofReal |fm y| ∂μH[d] := by
    have hpt : ∀ z, ENNReal.ofReal |H_smear z| ≤
        ∫⁻ y in extSet, ENNReal.ofReal |fm y| * ENNReal.ofReal (Kker y z) ∂μH[d] := fun z ↦ by
      calc ENNReal.ofReal |H_smear z|
          ≤ ∫⁻ y in extSet, ‖fm y * Kker y z‖ₑ ∂μH[d] := by
            rw [← Real.eNorm_eq_ofReal_abs]; exact eNorm_integral_le_lintegral_eNorm _
        _ = ∫⁻ y in extSet, ENNReal.ofReal |fm y| * ENNReal.ofReal (Kker y z) ∂μH[d] := by
            refine lintegral_congr fun y ↦ ?_
            rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (hHker_nn y z),
              ENNReal.ofReal_mul (abs_nonneg _)]
    have hHker_swap : Measurable (fun q : EuclideanSpace ℝ (Fin (m + d)) ×
        EuclideanSpace ℝ (Fin m) ↦ Kker q.2 q.1) :=
      hHker_meas.comp measurable_swap
    have hmeas_prod : Measurable (fun q : EuclideanSpace ℝ (Fin (m + d)) ×
        EuclideanSpace ℝ (Fin m) ↦
        ENNReal.ofReal |fm q.2| * ENNReal.ofReal (Kker q.2 q.1)) :=
      (ENNReal.measurable_ofReal.comp
        (continuous_abs.measurable.comp (hfm_meas.comp measurable_snd))).mul
        (ENNReal.measurable_ofReal.comp hHker_swap)
    calc ∫⁻ z in Γ, ENNReal.ofReal |H_smear z| ∂μH[d]
        ≤ ∫⁻ z in Γ, ∫⁻ y in extSet,
            ENNReal.ofReal |fm y| * ENNReal.ofReal (Kker y z) ∂μH[d] ∂μH[d] :=
          lintegral_mono hpt
      _ = ∫⁻ y in extSet, ∫⁻ z in Γ,
            ENNReal.ofReal |fm y| * ENNReal.ofReal (Kker y z) ∂μH[d] ∂μH[d] :=
          lintegral_lintegral_swap hmeas_prod.aemeasurable
      _ = ∫⁻ y in extSet, ENNReal.ofReal |fm y| *
            (∫⁻ z in Γ, ENNReal.ofReal (Kker y z) ∂μH[d]) ∂μH[d] := by
          refine lintegral_congr fun y ↦ lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ∫⁻ y in extSet, ENNReal.ofReal |fm y| ∂μH[d] := by
          refine lintegral_congr fun y ↦ by rw [hHker_lint1 y, mul_one]
  have hf_eq : ∫⁻ y in E, ENNReal.ofReal |fm y| ∂μH[d] =
      ∫⁻ y in E, ENNReal.ofReal |f y| ∂μH[d] :=
    lintegral_congr_ae (hfm_ae.symm.mono fun y hy ↦ by dsimp only; rw [hy])
  calc ∫⁻ z in Γ, ENNReal.ofReal |H_part1 z + H_smear z| ∂μH[d]
      ≤ ∫⁻ z in Γ, (ENNReal.ofReal |H_part1 z| + ENNReal.ofReal |H_smear z|) ∂μH[d] := by
        refine lintegral_mono fun z ↦ ?_
        rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (abs_add_le _ _)
    _ = ∫⁻ z in Γ, ENNReal.ofReal |H_part1 z| ∂μH[d] +
          ∫⁻ z in Γ, ENNReal.ofReal |H_smear z| ∂μH[d] :=
        lintegral_add_left
          (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hH1_meas)) _
    _ ≤ ∫⁻ x in K, ENNReal.ofReal |fm x| ∂μH[d] +
          ∫⁻ y in extSet, ENNReal.ofReal |fm y| ∂μH[d] :=
        add_le_add (le_of_eq hH1_L1) hHsm_L1
    _ = ∫⁻ y in B_loc, ENNReal.ofReal |fm y| ∂μH[d] := by
        rw [← Set.union_sdiff_cancel hK_sub_Bloc,
          lintegral_union hext_meas disjoint_sdiff_self_right]
    _ ≤ ∫⁻ y in E, ENNReal.ofReal |fm y| ∂μH[d] :=
        lintegral_mono_set Set.inter_subset_left
    _ = ∫⁻ y in E, ENNReal.ofReal |f y| ∂μH[d] := hf_eq

private theorem smearDiff_eq {m d : ℕ} {C C_Γ R_ext M_ext r R : ℝ}
    (hR_ge : 1 ≤ R_ext) (hrR : r ≤ R)
    {ψ : EuclideanSpace ℝ (Fin m) → ℝ} (hψ : IsSmoothCompactOddKernel ψ)
    (hψ_ext_supp : ∀ x, R_ext ≤ ‖x‖ → liftSmoothCompactOddKernel d ψ x = 0)
    (hψ_ext_sup : ∀ x, |liftSmoothCompactOddKernel d ψ x| ≤ M_ext)
    {E : Set (EuclideanSpace ℝ (Fin m))} (hE : IsADRegularSetWith d C E)
    {Γ : Set (EuclideanSpace ℝ (Fin (m + d)))}
    (hΓ_adr : IsADRegularSetWith d C_Γ Γ) (hΓ_diam : Metric.ediam Γ = ⊤)
    {x₀ : EuclideanSpace ℝ (Fin m)}
    {K : Set (EuclideanSpace ℝ (Fin m))} (hK_cpt : IsCompact K) (hK_ne : K.Nonempty)
    (hK_sub : K ⊆ E ∩ Metric.ball x₀ r) (hK_emb : euclidEmbedLeft (d := d) '' K ⊆ Γ)
    {Kker : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (m + d)) → ℝ}
    (hHker_meas : Measurable (fun q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (m + d)) ↦
      Kker q.1 q.2))
    (hHker_nn : ∀ y z, 0 ≤ Kker y z)
    (hHker_int : ∀ y, Integrable (Kker y) (μH[d].restrict Γ))
    (hHker_int1 : ∀ y, ∫ z in Γ, Kker y z ∂μH[d] = 1)
    (hHker_lint1 : ∀ y, ∫⁻ z in Γ, ENNReal.ofReal (Kker y z) ∂μH[d] = 1)
    {f fm : EuclideanSpace ℝ (Fin m) → ℝ}
    (hfm_meas : Measurable fm) (hfm_ae : f =ᵐ[μH[d].restrict E] fm)
    (hfm_zero : ∀ y, y ∉ E ∩ Metric.ball x₀ R → fm y = 0)
    (hfm_int : Integrable fm (μH[d].restrict E))
    (hH1_memLp : MemLp ((euclidEmbedLeft (d := d) '' K).indicator (fun z ↦ fm (euclidProjLeft z)))
      2 (μH[d].restrict Γ))
    (hHsm_memLp : MemLp (fun z ↦ ∫ y in (E ∩ Metric.ball x₀ R) \ K,
      fm y * Kker y z ∂μH[d]) 2 (μH[d].restrict Γ))
    (k : ℤ) (x : EuclideanSpace ℝ (Fin m)) :
    (∫ y in E, dyadicScaledKernel d ψ k (x - y) * f y ∂μH[d]) -
      (∫ w in Γ, dyadicScaledKernel d (liftSmoothCompactOddKernel d ψ) k
          (euclidEmbedLeft (d := d) x - w) *
        ((euclidEmbedLeft (d := d) '' K).indicator (fun z ↦ fm (euclidProjLeft z)) w +
          ∫ y in (E ∩ Metric.ball x₀ R) \ K, fm y * Kker y w ∂μH[d]) ∂μH[d]) =
      ∫ y in (E ∩ Metric.ball x₀ R) \ K, fm y *
        (dyadicScaledKernel d ψ k (x - y) -
          ∫ z in Γ, dyadicScaledKernel d (liftSmoothCompactOddKernel d ψ) k
            (euclidEmbedLeft (d := d) x - z) * Kker y z ∂μH[d]) ∂μH[d] := by
  let ψ_ext := liftSmoothCompactOddKernel d ψ
  have hψ_ext : IsSmoothCompactOddKernel ψ_ext := isSmoothCompactOddKernel_lift d hψ
  have hR_pos : 0 < R_ext := by linarith
  let B_loc : Set (EuclideanSpace ℝ (Fin m)) := E ∩ Metric.ball x₀ R
  let extSet : Set (EuclideanSpace ℝ (Fin m)) := B_loc \ K
  let H_part1 : EuclideanSpace ℝ (Fin (m + d)) → ℝ :=
    (euclidEmbedLeft (d := d) '' K).indicator (fun z ↦ fm (euclidProjLeft z))
  let H_smear : EuclideanSpace ℝ (Fin (m + d)) → ℝ := fun z ↦
    ∫ y in extSet, fm y * Kker y z ∂μH[d]
  have hBloc_meas : MeasurableSet B_loc :=
    hE.isClosed.measurableSet.inter Metric.isOpen_ball.measurableSet
  have hK_meas : MeasurableSet K := hK_cpt.isClosed.measurableSet
  have hext_meas : MeasurableSet extSet := hBloc_meas.diff hK_meas
  have hK_sub_Bloc : K ⊆ B_loc := fun y hy ↦
    ⟨(hK_sub hy).1, Metric.ball_subset_ball hrR (hK_sub hy).2⟩
  have hKemb_meas : MeasurableSet (euclidEmbedLeft (d := d) '' K) :=
    (hK_cpt.image isometry_euclidEmbedLeft.continuous).isClosed.measurableSet
  have hloc_E : IsLocallyFiniteMeasure (μH[d].restrict E) := hE.isLocallyFiniteMeasure_restrict
  have : SigmaFinite (μH[d].restrict E) := inferInstance
  have hloc_Γ : IsLocallyFiniteMeasure (μH[d].restrict Γ) := hΓ_adr.isLocallyFiniteMeasure_restrict
  have : SigmaFinite (μH[d].restrict Γ) := inferInstance
  have hsf_ext : SigmaFinite (μH[d].restrict extSet) :=
    sigmaFinite_restrict_subset hext_meas (Set.sdiff_subset.trans Set.inter_subset_left)
  have hψk_cont : Continuous (dyadicScaledKernel d ψ_ext k) :=
    continuous_const.mul (hψ_ext.contDiff.continuous.comp (continuous_const_smul ((2 : ℝ) ^ (-k))))
  have hψk_x_meas : Measurable (fun w : EuclideanSpace ℝ (Fin (m + d)) ↦
      dyadicScaledKernel d ψ_ext k (euclidEmbedLeft (d := d) x - w)) :=
    (hψk_cont.comp (continuous_const.sub continuous_id)).measurable
  have hψk_sup : ∀ z : EuclideanSpace ℝ (Fin (m + d)),
      |dyadicScaledKernel d ψ_ext k z| ≤ M_ext * ((2 : ℝ) ^ (-k)) ^ d := fun z ↦ by
    rw [dyadicScaledKernel_apply, abs_mul, abs_of_nonneg (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right (hψ_ext_sup _) (by positivity)
  have hQE_split : (∫ y in E, dyadicScaledKernel d ψ k (x - y) * f y ∂μH[d]) =
      (∫ y in K, dyadicScaledKernel d ψ k (x - y) * fm y ∂μH[d]) +
      (∫ y in extSet, dyadicScaledKernel d ψ k (x - y) * fm y ∂μH[d]) := by
    have h1 : (∫ y in E, dyadicScaledKernel d ψ k (x - y) * f y ∂μH[d]) =
        ∫ y in E, dyadicScaledKernel d ψ k (x - y) * fm y ∂μH[d] :=
      integral_congr_ae (hfm_ae.mono fun y hy ↦ by dsimp only; rw [hy])
    have h2 : ∫ y in E, dyadicScaledKernel d ψ k (x - y) * fm y ∂μH[d] =
        ∫ y in B_loc, dyadicScaledKernel d ψ k (x - y) * fm y ∂μH[d] := by
      have hrhs : ∫ y in B_loc, dyadicScaledKernel d ψ k (x - y) * fm y ∂μH[d] =
          ∫ y in E, B_loc.indicator (fun y ↦ dyadicScaledKernel d ψ k (x - y) * fm y) y
            ∂μH[d] := by
        rw [integral_indicator hBloc_meas, Measure.restrict_restrict hBloc_meas,
          Set.inter_eq_left.mpr Set.inter_subset_left]
      rw [hrhs]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only
      by_cases hy : y ∈ B_loc
      · rw [Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem hy, hfm_zero y hy, mul_zero]
    have hint_ker_f : Integrable (fun y ↦ dyadicScaledKernel d ψ k (x - y) * fm y)
        (μH[d].restrict E) := by
      have hmeas : AEStronglyMeasurable (fun y ↦ dyadicScaledKernel d ψ k (x - y) * fm y)
          (μH[d].restrict E) :=
        (((continuous_const.mul (hψ.contDiff.continuous.comp
          (continuous_const_smul ((2 : ℝ) ^ (-k))))).comp
          (continuous_const.sub continuous_id)).measurable.mul hfm_meas).aestronglyMeasurable
      refine (hfm_int.norm.const_mul (M_ext * ((2 : ℝ) ^ (-k)) ^ d)).mono' hmeas
        (ae_of_all _ fun y ↦ ?_)
      rw [norm_mul, Real.norm_eq_abs, ← dyadicScaledKernel_lift_embedLeft d ψ k x y]
      exact mul_le_mul_of_nonneg_right (hψk_sup _) (norm_nonneg _)
    rw [h1, h2, ← Set.union_sdiff_cancel hK_sub_Bloc,
      setIntegral_union disjoint_sdiff_self_right hext_meas
        (hint_ker_f.mono_measure (Measure.restrict_mono (fun y hy ↦ (hK_sub hy).1) le_rfl))
        (hint_ker_f.mono_measure (Measure.restrict_mono
          (Set.sdiff_subset.trans Set.inter_subset_left) le_rfl))]
  have hQΓ_part1 : ∫ w in Γ, dyadicScaledKernel d ψ_ext k
        (euclidEmbedLeft (d := d) x - w) * H_part1 w ∂μH[d] =
      ∫ y in K, dyadicScaledKernel d ψ k (x - y) * fm y ∂μH[d] := by
    have hind : (fun w ↦ dyadicScaledKernel d ψ_ext k (euclidEmbedLeft (d := d) x - w) *
          H_part1 w) =
        (euclidEmbedLeft (d := d) '' K).indicator (fun w ↦
          dyadicScaledKernel d ψ_ext k (euclidEmbedLeft (d := d) x - w) *
            fm (euclidProjLeft w)) := by
      ext w; dsimp only [H_part1]
      by_cases hw : w ∈ euclidEmbedLeft (d := d) '' K
      · rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw]
      · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw, mul_zero]
    have hmeas_g : AEStronglyMeasurable (fun w : EuclideanSpace ℝ (Fin (m + d)) ↦
        dyadicScaledKernel d ψ_ext k (euclidEmbedLeft (d := d) x - w) *
          fm (euclidProjLeft w))
        (Measure.map (euclidEmbedLeft (d := d)) (μH[d].restrict K)) :=
      (hψk_x_meas.mul
        (hfm_meas.comp (euclidProjLeftCLM m d).continuous.measurable)).aestronglyMeasurable
    rw [hind, integral_indicator hKemb_meas, Measure.restrict_restrict hKemb_meas,
      Set.inter_eq_left.mpr hK_emb, ← map_euclidEmbedLeft_hausdorff,
      integral_map isometry_euclidEmbedLeft.continuous.aemeasurable hmeas_g]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [euclidProjLeft_euclidEmbedLeft, dyadicScaledKernel_lift_embedLeft]
  have hQΓ_fubini : ∫ w in Γ, dyadicScaledKernel d ψ_ext k
        (euclidEmbedLeft (d := d) x - w) * H_smear w ∂μH[d] =
      ∫ y in extSet, fm y * (∫ w in Γ, dyadicScaledKernel d ψ_ext k
        (euclidEmbedLeft (d := d) x - w) * Kker y w ∂μH[d]) ∂μH[d] := by
    let Fcur : EuclideanSpace ℝ (Fin (m + d)) → EuclideanSpace ℝ (Fin m) → ℝ := fun w y ↦
      dyadicScaledKernel d ψ_ext k (euclidEmbedLeft (d := d) x - w) * (fm y * Kker y w)
    have hHker_swap : Measurable (fun q : EuclideanSpace ℝ (Fin (m + d)) ×
        EuclideanSpace ℝ (Fin m) ↦ Kker q.2 q.1) :=
      hHker_meas.comp measurable_swap
    have hF_meas : Measurable (Function.uncurry Fcur) :=
      (hψk_x_meas.comp measurable_fst).mul ((hfm_meas.comp measurable_snd).mul hHker_swap)
    have hF_int : Integrable (Function.uncurry Fcur)
        ((μH[d].restrict Γ).prod (μH[d].restrict extSet)) := by
      refine ⟨hF_meas.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm, lintegral_prod_symm _ hF_meas.eNorm.aemeasurable]
      have hinner : ∀ y, ∫⁻ w in Γ, ‖Function.uncurry Fcur (w, y)‖ₑ ∂μH[d] ≤
          ENNReal.ofReal (M_ext * ((2 : ℝ) ^ (-k)) ^ d) * ENNReal.ofReal |fm y| := fun y ↦ by
        calc ∫⁻ w in Γ, ‖Function.uncurry Fcur (w, y)‖ₑ ∂μH[d]
            ≤ ∫⁻ w in Γ, (ENNReal.ofReal (M_ext * ((2 : ℝ) ^ (-k)) ^ d) *
                ENNReal.ofReal |fm y|) * ENNReal.ofReal (Kker y w) ∂μH[d] := by
              refine lintegral_mono fun w ↦ ?_
              dsimp only [Function.uncurry, Fcur]
              rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_mul, abs_of_nonneg (hHker_nn y w),
                ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_mul (abs_nonneg _), ← mul_assoc]
              exact mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal (hψk_sup _)) _) _
          _ = ENNReal.ofReal (M_ext * ((2 : ℝ) ^ (-k)) ^ d) * ENNReal.ofReal |fm y| *
                ∫⁻ w in Γ, ENNReal.ofReal (Kker y w) ∂μH[d] :=
              lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
                ENNReal.ofReal_ne_top)
          _ = ENNReal.ofReal (M_ext * ((2 : ℝ) ^ (-k)) ^ d) * ENNReal.ofReal |fm y| := by
              rw [hHker_lint1 y, mul_one]
      calc ∫⁻ y in extSet, ∫⁻ w in Γ, ‖Function.uncurry Fcur (w, y)‖ₑ ∂μH[d] ∂μH[d]
          ≤ ∫⁻ y in extSet, ENNReal.ofReal (M_ext * ((2 : ℝ) ^ (-k)) ^ d) *
              ENNReal.ofReal |fm y| ∂μH[d] := lintegral_mono hinner
        _ = ENNReal.ofReal (M_ext * ((2 : ℝ) ^ (-k)) ^ d) *
              ∫⁻ y in extSet, ENNReal.ofReal |fm y| ∂μH[d] :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (M_ext * ((2 : ℝ) ^ (-k)) ^ d) *
              ∫⁻ y in E, ENNReal.ofReal |fm y| ∂μH[d] :=
            mul_le_mul_right
              (lintegral_mono_set (Set.sdiff_subset.trans Set.inter_subset_left)) _
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by
            have := hfm_int.2
            rw [hasFiniteIntegral_iff_eNorm] at this
            simpa only [Real.eNorm_eq_ofReal_abs] using this)
    have hswap := integral_integral_swap hF_int
    have hlhs : ∫ w in Γ, dyadicScaledKernel d ψ_ext k
          (euclidEmbedLeft (d := d) x - w) * H_smear w ∂μH[d] =
        ∫ w in Γ, ∫ y in extSet, Fcur w y ∂μH[d] ∂μH[d] :=
      integral_congr_ae (ae_of_all _ fun w ↦ (integral_const_mul _ _).symm)
    have hrhs : ∫ y in extSet, ∫ w in Γ, Fcur w y ∂μH[d] ∂μH[d] =
        ∫ y in extSet, fm y * (∫ w in Γ, dyadicScaledKernel d ψ_ext k
          (euclidEmbedLeft (d := d) x - w) * Kker y w ∂μH[d]) ∂μH[d] :=
      integral_congr_ae (ae_of_all _ fun y ↦ by
        dsimp only
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun w ↦ by dsimp only [Fcur]; ring))
    rw [hlhs, hswap, hrhs]
  have hQΓ_split : (∫ w in Γ, dyadicScaledKernel d ψ_ext k (euclidEmbedLeft (d := d) x - w) *
        (H_part1 w + H_smear w) ∂μH[d]) =
      (∫ w in Γ, dyadicScaledKernel d ψ_ext k (euclidEmbedLeft (d := d) x - w) *
        H_part1 w ∂μH[d]) +
      (∫ w in Γ, dyadicScaledKernel d ψ_ext k (euclidEmbedLeft (d := d) x - w) *
        H_smear w ∂μH[d]) := by
    have hker_L2 : MemLp (fun w ↦ dyadicScaledKernel d ψ_ext k
        (euclidEmbedLeft (d := d) x - w)) 2 (μH[d].restrict Γ) := by
      refine memLp_two_of_lintegral_ofReal_sq_lt_top hψk_x_meas.aestronglyMeasurable ?_
      let Bx := Γ ∩ Metric.ball (euclidEmbedLeft (d := d) x) (R_ext * (2 : ℝ) ^ k + 1)
      have hBx_meas : MeasurableSet Bx :=
        hΓ_adr.isClosed.measurableSet.inter Metric.isOpen_ball.measurableSet
      have hBx_fin : μH[d] Bx < ⊤ := by
        obtain ⟨k₀, hk₀⟩ := hK_ne
        have hsub : Bx ⊆ Γ ∩ Metric.ball (euclidEmbedLeft (d := d) k₀)
            (R_ext * (2 : ℝ) ^ k + 1 + dist x k₀ + 1) := by
          intro w hw
          refine ⟨hw.1, Metric.mem_ball.mpr ?_⟩
          have h1 := Metric.mem_ball.mp hw.2
          have h2 := dist_triangle w (euclidEmbedLeft (d := d) x) (euclidEmbedLeft (d := d) k₀)
          rw [isometry_euclidEmbedLeft.dist_eq] at h2
          linarith
        exact (measure_mono hsub).trans_lt
          ((hΓ_adr.upper_bound (hK_emb ⟨k₀, hk₀, rfl⟩) (by positivity)
            (hΓ_diam ▸ le_top)).trans_lt ENNReal.ofReal_lt_top)
      calc ∫⁻ w in Γ, ENNReal.ofReal
              (dyadicScaledKernel d ψ_ext k (euclidEmbedLeft (d := d) x - w) ^ 2) ∂μH[d]
          ≤ ∫⁻ w in Γ, Bx.indicator (fun _ ↦
              ENNReal.ofReal ((M_ext * ((2 : ℝ) ^ (-k)) ^ d) ^ 2)) w ∂μH[d] := by
            refine setLIntegral_mono' hΓ_adr.isClosed.measurableSet fun w hwΓ ↦ ?_
            by_cases hwB : w ∈ Bx
            · rw [Set.indicator_of_mem hwB]
              refine ENNReal.ofReal_le_ofReal ?_
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hψk_sup _) 2
            · rw [Set.indicator_of_notMem hwB]
              have hfar : R_ext * (2 : ℝ) ^ k ≤ ‖euclidEmbedLeft (d := d) x - w‖ := by
                rw [← dist_eq_norm, dist_comm]
                by_contra hlt; exact hwB ⟨hwΓ, Metric.mem_ball.mpr (by linarith)⟩
              have h0 : dyadicScaledKernel d ψ_ext k (euclidEmbedLeft (d := d) x - w) = 0 := by
                rw [dyadicScaledKernel_apply]
                have h1 : R_ext ≤ ‖(2 : ℝ) ^ (-k) • (euclidEmbedLeft (d := d) x - w)‖ := by
                  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
                  calc R_ext = (2 : ℝ) ^ (-k) * (R_ext * (2 : ℝ) ^ k) := by
                        rw [zpow_neg]; field_simp [show (2 : ℝ) ^ k ≠ 0 by positivity]
                    _ ≤ (2 : ℝ) ^ (-k) * ‖euclidEmbedLeft (d := d) x - w‖ :=
                        mul_le_mul_of_nonneg_left hfar (by positivity)
                dsimp only [ψ_ext]
                rw [hψ_ext_supp _ h1, mul_zero]
              rw [h0]; simp
        _ = ENNReal.ofReal ((M_ext * ((2 : ℝ) ^ (-k)) ^ d) ^ 2) * μH[d] Bx := by
            rw [lintegral_indicator hBx_meas, Measure.restrict_restrict hBx_meas,
              Set.inter_eq_left.mpr Set.inter_subset_left, setLIntegral_const]
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hBx_fin
    have hi1 : Integrable (fun w ↦ dyadicScaledKernel d ψ_ext k
        (euclidEmbedLeft (d := d) x - w) * H_part1 w) (μH[d].restrict Γ) :=
      hker_L2.integrable_mul hH1_memLp
    have hi2 : Integrable (fun w ↦ dyadicScaledKernel d ψ_ext k
        (euclidEmbedLeft (d := d) x - w) * H_smear w) (μH[d].restrict Γ) :=
      hker_L2.integrable_mul hHsm_memLp
    have hmul_add : (fun w ↦ dyadicScaledKernel d ψ_ext k (euclidEmbedLeft (d := d) x - w) *
          (H_part1 w + H_smear w)) =
        fun w ↦ dyadicScaledKernel d ψ_ext k (euclidEmbedLeft (d := d) x - w) * H_part1 w +
          dyadicScaledKernel d ψ_ext k (euclidEmbedLeft (d := d) x - w) * H_smear w := by
      ext w; ring
    rw [hmul_add, integral_add hi1 hi2]
  have hi_a : Integrable (fun y ↦ dyadicScaledKernel d ψ k (x - y) * fm y)
      (μH[d].restrict extSet) := by
    have hmeas : AEStronglyMeasurable (fun y ↦ dyadicScaledKernel d ψ k (x - y) * fm y)
        (μH[d].restrict extSet) :=
      (((continuous_const.mul (hψ.contDiff.continuous.comp
        (continuous_const_smul ((2 : ℝ) ^ (-k))))).comp
        (continuous_const.sub continuous_id)).measurable.mul hfm_meas).aestronglyMeasurable
    exact ((hfm_int.norm.mono_measure (Measure.restrict_mono
      (Set.sdiff_subset.trans Set.inter_subset_left) le_rfl)).const_mul
      (M_ext * ((2 : ℝ) ^ (-k)) ^ d)).mono' hmeas (ae_of_all _ fun y ↦ by
        rw [norm_mul, Real.norm_eq_abs, ← dyadicScaledKernel_lift_embedLeft d ψ k x y]
        exact mul_le_mul_of_nonneg_right (hψk_sup _) (norm_nonneg _))
  have hi_b : Integrable (fun y ↦ fm y * (∫ w in Γ, dyadicScaledKernel d ψ_ext k
      (euclidEmbedLeft (d := d) x - w) * Kker y w ∂μH[d]))
      (μH[d].restrict extSet) := by
    have hprod_m : Measurable (fun q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (m + d)) ↦
        dyadicScaledKernel d ψ_ext k (euclidEmbedLeft (d := d) x - q.2) * Kker q.1 q.2) :=
      (hψk_x_meas.comp measurable_snd).mul hHker_meas
    have hmeas : AEStronglyMeasurable (fun y ↦ fm y * (∫ w in Γ, dyadicScaledKernel d ψ_ext k
          (euclidEmbedLeft (d := d) x - w) * Kker y w ∂μH[d]))
        (μH[d].restrict extSet) :=
      (hfm_meas.mul hprod_m.stronglyMeasurable.integral_prod_right'.measurable
      ).aestronglyMeasurable
    refine ((hfm_int.norm.mono_measure (Measure.restrict_mono
      (Set.sdiff_subset.trans Set.inter_subset_left) le_rfl)).const_mul
      (M_ext * ((2 : ℝ) ^ (-k)) ^ d)).mono' hmeas (ae_of_all _ fun y ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have hHker_w : Measurable (fun w ↦ Kker y w) :=
      hHker_meas.comp (measurable_const.prodMk measurable_id)
    have hi_abs : Integrable (fun w ↦ |dyadicScaledKernel d ψ_ext k
          (euclidEmbedLeft (d := d) x - w) * Kker y w|)
        (μH[d].restrict Γ) :=
      ((hHker_int y).const_mul (M_ext * ((2 : ℝ) ^ (-k)) ^ d)).mono'
        (continuous_abs.measurable.comp (hψk_x_meas.mul hHker_w)).aestronglyMeasurable
        (ae_of_all _ fun w ↦ by
          rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_of_nonneg (hHker_nn y w)]
          exact mul_le_mul_of_nonneg_right (hψk_sup _) (hHker_nn y w))
    calc |∫ w in Γ, dyadicScaledKernel d ψ_ext k (euclidEmbedLeft (d := d) x - w) *
            Kker y w ∂μH[d]|
        ≤ ∫ w in Γ, |dyadicScaledKernel d ψ_ext k (euclidEmbedLeft (d := d) x - w) *
            Kker y w| ∂μH[d] := abs_integral_le_integral_abs
      _ ≤ ∫ w in Γ, (M_ext * ((2 : ℝ) ^ (-k)) ^ d) * Kker y w ∂μH[d] :=
          integral_mono hi_abs ((hHker_int y).const_mul _) fun w ↦ by
            rw [abs_mul, abs_of_nonneg (hHker_nn y w)]
            exact mul_le_mul_of_nonneg_right (hψk_sup _) (hHker_nn y w)
      _ = M_ext * ((2 : ℝ) ^ (-k)) ^ d := by rw [integral_const_mul, hHker_int1 y, mul_one]
  change (∫ y in E, dyadicScaledKernel d ψ k (x - y) * f y ∂μH[d]) -
      (∫ w in Γ, dyadicScaledKernel d ψ_ext k (euclidEmbedLeft (d := d) x - w) *
        (H_part1 w + H_smear w) ∂μH[d]) = _
  rw [hQE_split, hQΓ_split, hQΓ_part1, hQΓ_fubini]
  have hcancel : ∀ a b c : ℝ, (a + b) - (a + c) = b - c := fun _ _ _ ↦ by ring
  rw [hcancel, ← integral_sub hi_a hi_b]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)

private theorem smearError_L1_bound {m d : ℕ}
    {C C_Γ M_ext C_err R : ℝ}
    {ψ : EuclideanSpace ℝ (Fin m) → ℝ} (hψ : IsSmoothCompactOddKernel ψ)
    (hψ_ext_sup : ∀ x, |liftSmoothCompactOddKernel d ψ x| ≤ M_ext)
    {E : Set (EuclideanSpace ℝ (Fin m))} (hE : IsADRegularSetWith d C E)
    {Γ : Set (EuclideanSpace ℝ (Fin (m + d)))} (hΓ_adr : IsADRegularSetWith d C_Γ Γ)
    {x₀ : EuclideanSpace ℝ (Fin m)}
    {K : Set (EuclideanSpace ℝ (Fin m))} (hK_cpt : IsCompact K)
    (hK_sub : K ⊆ E)
    {S : Finset ℤ}
    {Kker : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (m + d)) → ℝ}
    (hHker_meas : Measurable (fun q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (m + d)) ↦
      Kker q.1 q.2))
    (hHker_nn : ∀ y z, 0 ≤ Kker y z)
    (hHker_int : ∀ y, Integrable (Kker y) (μH[d].restrict Γ))
    (hHker_int1 : ∀ y, ∫ z in Γ, Kker y z ∂μH[d] = 1)
    {f fm : EuclideanSpace ℝ (Fin m) → ℝ}
    (hfm_meas : Measurable fm) (hfm_ae : f =ᵐ[μH[d].restrict E] fm)
    (hfm_int : Integrable fm (μH[d].restrict E))
    {H_tot : EuclideanSpace ℝ (Fin (m + d)) → ℝ}
    (hdiff_eq : ∀ (k : ℤ) (x : EuclideanSpace ℝ (Fin m)),
      (∫ y in E, dyadicScaledKernel d ψ k (x - y) * f y ∂μH[d]) -
        (∫ w in Γ, dyadicScaledKernel d (liftSmoothCompactOddKernel d ψ) k
          (euclidEmbedLeft (d := d) x - w) * H_tot w ∂μH[d]) =
        ∫ y in (E ∩ Metric.ball x₀ R) \ K, fm y *
          (dyadicScaledKernel d ψ k (x - y) -
            ∫ z in Γ, dyadicScaledKernel d (liftSmoothCompactOddKernel d ψ) k
              (euclidEmbedLeft (d := d) x - z) * Kker y z ∂μH[d]) ∂μH[d])
    (hinner_err : ∀ y ∈ (E ∩ Metric.ball x₀ R) \ K,
      ∫⁻ x in K, ENNReal.ofReal (Real.sqrt (∑ k ∈ S,
        (dyadicScaledKernel d ψ k (x - y) -
          ∫ z in Γ, dyadicScaledKernel d (liftSmoothCompactOddKernel d ψ) k
            (euclidEmbedLeft (d := d) x - z) * Kker y z ∂μH[d]) ^ 2)) ∂μH[d] ≤
        ENNReal.ofReal C_err) :
    let ψ_ext := liftSmoothCompactOddKernel d ψ
    let ErrS : EuclideanSpace ℝ (Fin m) → ℝ := fun x ↦
      Real.sqrt (∑ k ∈ S,
        ((∫ y in E, dyadicScaledKernel d ψ k (x - y) * f y ∂μH[d]) -
          (∫ w in Γ, dyadicScaledKernel d ψ_ext k (euclidEmbedLeft (d := d) x - w) * H_tot w
            ∂μH[d])) ^ 2)
    Measurable ErrS ∧
    ∫⁻ x in K, ENNReal.ofReal (ErrS x) ∂μH[d] ≤
      ENNReal.ofReal C_err * ∫⁻ y in E, ENNReal.ofReal |f y| ∂μH[d] := by
  intro ψ_ext ErrS
  have hψ_ext : IsSmoothCompactOddKernel ψ_ext := isSmoothCompactOddKernel_lift d hψ
  let extSet := (E ∩ Metric.ball x₀ R) \ K
  have hK_meas : MeasurableSet K := hK_cpt.isClosed.measurableSet
  have hext_meas : MeasurableSet extSet :=
    (hE.isClosed.measurableSet.inter Metric.isOpen_ball.measurableSet).diff hK_meas
  have hloc_E : IsLocallyFiniteMeasure (μH[d].restrict E) := hE.isLocallyFiniteMeasure_restrict
  have : SigmaFinite (μH[d].restrict E) := inferInstance
  have hloc_Γ : IsLocallyFiniteMeasure (μH[d].restrict Γ) := hΓ_adr.isLocallyFiniteMeasure_restrict
  have : SigmaFinite (μH[d].restrict Γ) := inferInstance
  have hsf_K : SigmaFinite (μH[d].restrict K) :=
    sigmaFinite_restrict_subset hK_meas hK_sub
  have hsf_ext : SigmaFinite (μH[d].restrict extSet) :=
    sigmaFinite_restrict_subset hext_meas (Set.sdiff_subset.trans Set.inter_subset_left)
  have hψk_cont : ∀ k : ℤ, Continuous (dyadicScaledKernel d ψ_ext k) := fun k ↦
    continuous_const.mul (hψ_ext.contDiff.continuous.comp (continuous_const_smul ((2 : ℝ) ^ (-k))))
  have hψk_sup : ∀ (k : ℤ) (z : EuclideanSpace ℝ (Fin (m + d))),
      |dyadicScaledKernel d ψ_ext k z| ≤ M_ext * ((2 : ℝ) ^ (-k)) ^ d := fun k z ↦ by
    rw [dyadicScaledKernel_apply, abs_mul, abs_of_nonneg (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right (hψ_ext_sup _) (by positivity)
  let Δ : ℤ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ := fun k x y ↦
    dyadicScaledKernel d ψ k (x - y) -
      ∫ z in Γ, dyadicScaledKernel d ψ_ext k (euclidEmbedLeft (d := d) x - z) * Kker y z ∂μH[d]
  let QE : ℤ → EuclideanSpace ℝ (Fin m) → ℝ := fun k x ↦
    ∫ y in E, dyadicScaledKernel d ψ k (x - y) * f y ∂μH[d]
  let QΓ : ℤ → EuclideanSpace ℝ (Fin (m + d)) → ℝ := fun k z ↦
    ∫ w in Γ, dyadicScaledKernel d ψ_ext k (z - w) * H_tot w ∂μH[d]
  have hΔ_joint_meas : ∀ k : ℤ, Measurable (fun q : EuclideanSpace ℝ (Fin m) ×
      EuclideanSpace ℝ (Fin m) ↦ Δ k q.1 q.2) := fun k ↦ by
    have h1 : Measurable (fun q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
        dyadicScaledKernel d ψ k (q.1 - q.2)) :=
      ((continuous_const.mul (hψ.contDiff.continuous.comp
        (continuous_const_smul ((2 : ℝ) ^ (-k))))).measurable).comp
        (measurable_fst.sub measurable_snd)
    have hker_m1 : Measurable (fun q : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) ×
        EuclideanSpace ℝ (Fin (m + d)) ↦
        dyadicScaledKernel d ψ_ext k (euclidEmbedLeft (d := d) q.1.1 - q.2)) :=
      (hψk_cont k).measurable.comp
        ((isometry_euclidEmbedLeft.continuous.measurable.comp
          (measurable_fst.comp measurable_fst)).sub measurable_snd)
    have hker_m2 : Measurable (fun q : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) ×
        EuclideanSpace ℝ (Fin (m + d)) ↦ Kker q.1.2 q.2) :=
      hHker_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    exact h1.sub (hker_m1.mul hker_m2).stronglyMeasurable.integral_prod_right'.measurable
  have hErr_meas : Measurable ErrS := by
    refine Real.continuous_sqrt.measurable.comp (Finset.measurable_sum S fun k _ ↦ ?_)
    have hm : Measurable (fun x ↦ ∫ y in extSet, fm y * Δ k x y ∂μH[d]) :=
      ((hfm_meas.comp measurable_snd).mul (hΔ_joint_meas k)).stronglyMeasurable
        |>.integral_prod_right'.measurable
    have heq_f : (fun x ↦ ((∫ y in E, dyadicScaledKernel d ψ k (x - y) * f y ∂μH[d]) -
          ∫ w in Γ, dyadicScaledKernel d ψ_ext k (euclidEmbedLeft (d := d) x - w) * H_tot w
            ∂μH[d]) ^ 2) =
        fun x ↦ (∫ y in extSet, fm y * Δ k x y ∂μH[d]) ^ 2 := by
      ext x; rw [hdiff_eq k x]
    rw [heq_f]
    exact hm.pow_const 2
  have hErrS_le : ∀ x ∈ K, ENNReal.ofReal (ErrS x) ≤
      ∫⁻ y in extSet, ENNReal.ofReal |fm y| *
        ENNReal.ofReal (Real.sqrt (∑ k ∈ S, Δ k x y ^ 2)) ∂μH[d] := fun x _ ↦ by
    let v : ℤ → ℝ := fun k ↦ QE k x - QΓ k (euclidEmbedLeft (d := d) x)
    set N : ℝ := ErrS x
    by_cases hN : N = 0
    · rw [hN, ENNReal.ofReal_zero]; exact bot_le
    · have hN_pos : 0 < N := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hN)
      have hΔ_int : ∀ k ∈ S, Integrable (fun y ↦ fm y * Δ k x y) (μH[d].restrict extSet) :=
        fun k _ ↦ by
          have hψk_w : Measurable (fun w ↦
              dyadicScaledKernel d ψ_ext k (euclidEmbedLeft (d := d) x - w)) :=
            ((hψk_cont k).comp (continuous_const.sub continuous_id)).measurable
          have hΔy : Measurable (fun y ↦ Δ k x y) := by
            have h1 : Measurable (fun y ↦ dyadicScaledKernel d ψ k (x - y)) :=
              ((continuous_const.mul (hψ.contDiff.continuous.comp
                (continuous_const_smul ((2 : ℝ) ^ (-k))))).comp
                (continuous_const.sub continuous_id)).measurable
            exact h1.sub
              (((hψk_w.comp measurable_snd).mul
                hHker_meas).stronglyMeasurable.integral_prod_right'.measurable)
          have hmeas : AEStronglyMeasurable (fun y ↦ fm y * Δ k x y) (μH[d].restrict extSet) :=
            (hfm_meas.mul hΔy).aestronglyMeasurable
          refine ((hfm_int.norm.mono_measure (Measure.restrict_mono
            (Set.sdiff_subset.trans Set.inter_subset_left) le_rfl)).const_mul
            (2 * (M_ext * ((2 : ℝ) ^ (-k)) ^ d))).mono' hmeas (ae_of_all _ fun y ↦ ?_)
          rw [norm_mul, Real.norm_eq_abs, mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          have h1 : |dyadicScaledKernel d ψ k (x - y)| ≤ M_ext * ((2 : ℝ) ^ (-k)) ^ d := by
            rw [← dyadicScaledKernel_lift_embedLeft d ψ k x y]; exact hψk_sup k _
          have h2 : |∫ w in Γ, dyadicScaledKernel d ψ_ext k (euclidEmbedLeft (d := d) x - w) *
              Kker y w ∂μH[d]| ≤ M_ext * ((2 : ℝ) ^ (-k)) ^ d := by
            have hHker_w : Measurable (fun w ↦ Kker y w) :=
              hHker_meas.comp (measurable_const.prodMk measurable_id)
            have hi_abs : Integrable (fun w ↦ |dyadicScaledKernel d ψ_ext k
                  (euclidEmbedLeft (d := d) x - w) * Kker y w|)
                (μH[d].restrict Γ) :=
              ((hHker_int y).const_mul (M_ext * ((2 : ℝ) ^ (-k)) ^ d)).mono'
                (continuous_abs.measurable.comp (hψk_w.mul hHker_w)).aestronglyMeasurable
                (ae_of_all _ fun w ↦ by
                  rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_of_nonneg (hHker_nn y w)]
                  exact mul_le_mul_of_nonneg_right (hψk_sup k _) (hHker_nn y w))
            calc |∫ w in Γ, dyadicScaledKernel d ψ_ext k (euclidEmbedLeft (d := d) x - w) *
                    Kker y w ∂μH[d]|
                ≤ ∫ w in Γ, |dyadicScaledKernel d ψ_ext k (euclidEmbedLeft (d := d) x - w) *
                    Kker y w| ∂μH[d] := abs_integral_le_integral_abs
              _ ≤ ∫ w in Γ, (M_ext * ((2 : ℝ) ^ (-k)) ^ d) * Kker y w ∂μH[d] :=
                  integral_mono hi_abs ((hHker_int y).const_mul _) fun w ↦ by
                    rw [abs_mul, abs_of_nonneg (hHker_nn y w)]
                    exact mul_le_mul_of_nonneg_right (hψk_sup k _) (hHker_nn y w)
              _ = M_ext * ((2 : ℝ) ^ (-k)) ^ d := by rw [integral_const_mul, hHker_int1 y, mul_one]
          have htri := abs_sub (dyadicScaledKernel d ψ k (x - y))
            (∫ w in Γ, dyadicScaledKernel d ψ_ext k (euclidEmbedLeft (d := d) x - w) *
              Kker y w ∂μH[d])
          dsimp only [Δ]; rw [Real.norm_eq_abs]; linarith
      have hNsq : N ^ 2 = ∫ y in extSet, ∑ k ∈ S, v k * (fm y * Δ k x y) ∂μH[d] := by
        calc N ^ 2 = ∑ k ∈ S, v k ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          _ = ∑ k ∈ S, v k * (∫ y in extSet, fm y * Δ k x y ∂μH[d]) :=
              Finset.sum_congr rfl fun k _ ↦ by rw [sq, ← hdiff_eq k x]
          _ = ∑ k ∈ S, ∫ y in extSet, v k * (fm y * Δ k x y) ∂μH[d] :=
              Finset.sum_congr rfl fun k _ ↦ (integral_const_mul _ _).symm
          _ = ∫ y in extSet, ∑ k ∈ S, v k * (fm y * Δ k x y) ∂μH[d] :=
              (integral_finsetSum S fun k hk ↦ (hΔ_int k hk).const_mul (v k)).symm
      have hN_enn : ENNReal.ofReal (N ^ 2) ≤ ENNReal.ofReal N *
          ∫⁻ y in extSet, ENNReal.ofReal |fm y| *
            ENNReal.ofReal (Real.sqrt (∑ k ∈ S, Δ k x y ^ 2)) ∂μH[d] := by
        rw [hNsq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        calc ENNReal.ofReal (∫ y in extSet, ∑ k ∈ S, v k * (fm y * Δ k x y) ∂μH[d])
            ≤ ENNReal.ofReal |∫ y in extSet, ∑ k ∈ S, v k * (fm y * Δ k x y) ∂μH[d]| :=
              ENNReal.ofReal_le_ofReal (le_abs_self _)
          _ ≤ ∫⁻ y in extSet, ‖∑ k ∈ S, v k * (fm y * Δ k x y)‖ₑ ∂μH[d] := by
              rw [← Real.eNorm_eq_ofReal_abs]; exact eNorm_integral_le_lintegral_eNorm _
          _ ≤ ∫⁻ y in extSet, ENNReal.ofReal N * (ENNReal.ofReal |fm y| *
                ENNReal.ofReal (Real.sqrt (∑ k ∈ S, Δ k x y ^ 2))) ∂μH[d] := by
              refine lintegral_mono fun y ↦ ?_
              rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (abs_nonneg _),
                ← ENNReal.ofReal_mul hN_pos.le]
              refine ENNReal.ofReal_le_ofReal ?_
              have hfac : ∑ k ∈ S, v k * (fm y * Δ k x y) = fm y * ∑ k ∈ S, v k * Δ k x y := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
              rw [hfac, abs_mul]
              have hcs : |∑ k ∈ S, v k * Δ k x y| ≤ N * Real.sqrt (∑ k ∈ S, Δ k x y ^ 2) := by
                have h1 := finset_sum_mul_le_sqrt_mul_sqrt S (fun k ↦ |v k|) (fun k ↦ |Δ k x y|)
                have hv_sq : ∑ k ∈ S, |v k| ^ 2 = ∑ k ∈ S, v k ^ 2 :=
                  Finset.sum_congr rfl fun k _ ↦ sq_abs _
                have hΔ_sq : ∑ k ∈ S, |Δ k x y| ^ 2 = ∑ k ∈ S, Δ k x y ^ 2 :=
                  Finset.sum_congr rfl fun k _ ↦ sq_abs _
                rw [hv_sq, hΔ_sq] at h1
                calc |∑ k ∈ S, v k * Δ k x y|
                    ≤ ∑ k ∈ S, |v k * Δ k x y| := Finset.abs_sum_le_sum_abs _ _
                  _ = ∑ k ∈ S, |v k| * |Δ k x y| := Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
                  _ ≤ N * Real.sqrt (∑ k ∈ S, Δ k x y ^ 2) := h1
              calc |fm y| * |∑ k ∈ S, v k * Δ k x y|
                  ≤ |fm y| * (N * Real.sqrt (∑ k ∈ S, Δ k x y ^ 2)) :=
                    mul_le_mul_of_nonneg_left hcs (abs_nonneg _)
                _ = N * (|fm y| * Real.sqrt (∑ k ∈ S, Δ k x y ^ 2)) := by ring
      rw [sq, ENNReal.ofReal_mul hN_pos.le] at hN_enn
      exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hN_pos).ne'
        ENNReal.ofReal_ne_top).mp hN_enn
  have hmeas_prod : Measurable (fun q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
      ENNReal.ofReal |fm q.2| * ENNReal.ofReal (Real.sqrt (∑ k ∈ S, Δ k q.1 q.2 ^ 2))) :=
    (ENNReal.measurable_ofReal.comp
      (continuous_abs.measurable.comp (hfm_meas.comp measurable_snd))).mul
      (ENNReal.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp
        (Finset.measurable_sum S fun k _ ↦ (hΔ_joint_meas k).pow_const 2)))
  have hf_eq : ∫⁻ y in E, ENNReal.ofReal |fm y| ∂μH[d] =
      ∫⁻ y in E, ENNReal.ofReal |f y| ∂μH[d] :=
    lintegral_congr_ae (hfm_ae.symm.mono fun y hy ↦ by dsimp only; rw [hy])
  refine ⟨hErr_meas, ?_⟩
  calc ∫⁻ x in K, ENNReal.ofReal (ErrS x) ∂μH[d]
      ≤ ∫⁻ x in K, ∫⁻ y in extSet, ENNReal.ofReal |fm y| *
          ENNReal.ofReal (Real.sqrt (∑ k ∈ S, Δ k x y ^ 2)) ∂μH[d] ∂μH[d] :=
        setLIntegral_mono' hK_meas hErrS_le
    _ = ∫⁻ y in extSet, ∫⁻ x in K, ENNReal.ofReal |fm y| *
          ENNReal.ofReal (Real.sqrt (∑ k ∈ S, Δ k x y ^ 2)) ∂μH[d] ∂μH[d] :=
        lintegral_lintegral_swap hmeas_prod.aemeasurable
    _ ≤ ∫⁻ y in extSet, ENNReal.ofReal |fm y| * ENNReal.ofReal C_err ∂μH[d] := by
        refine setLIntegral_mono' hext_meas fun y hy ↦ ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul_right (hinner_err y hy) _
    _ = ENNReal.ofReal C_err * ∫⁻ y in extSet, ENNReal.ofReal |fm y| ∂μH[d] := by
        simp_rw [mul_comm _ (ENNReal.ofReal C_err)]
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal C_err * ∫⁻ y in E, ENNReal.ofReal |f y| ∂μH[d] := by
        rw [← hf_eq]
        exact mul_le_mul_right
          (lintegral_mono_set (Set.sdiff_subset.trans Set.inter_subset_left)) _

private theorem bilipschitz_piece_smearing_weak11_of_ball_support {m d : ℕ} (hd : 1 ≤ d)
    {C C_Γ : ℝ} (hC : 0 < C) (hC_Γ : 0 < C_Γ)
    {L₁ L₂ : ℝ≥0} (hL₁ : 0 < (L₁ : ℝ)) (hL₂ : 0 < (L₂ : ℝ))
    {ψ : EuclideanSpace ℝ (Fin m) → ℝ} (hψ : IsSmoothCompactOddKernel ψ) :
    ∃ C_smear : ℝ, 0 < C_smear ∧
      ∀ ⦃E : Set (EuclideanSpace ℝ (Fin m))⦄, IsADRegularSetWith d C E →
        ∀ ⦃g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (m + d))⦄,
          LipschitzWith L₁ g → AntilipschitzWith L₂ g →
          IsADRegularSetWith d C_Γ (Set.range g) → Metric.ediam (Set.range g) = ⊤ →
          ∀ ⦃x₀ : EuclideanSpace ℝ (Fin m)⦄, x₀ ∈ E →
            ∀ ⦃r R : ℝ⦄, 0 < r → r ≤ R →
              ∀ ⦃K : Set (EuclideanSpace ℝ (Fin m))⦄,
                IsCompact K → K ⊆ E ∩ Metric.ball x₀ r →
                euclidEmbedLeft (d := d) '' K ⊆ Set.range g →
                ∀ (S : Finset ℤ) ⦃f : EuclideanSpace ℝ (Fin m) → ℝ⦄,
                  MemLp f 2 (μH[d].restrict E) →
                  (∀ y, y ∉ Metric.ball x₀ R → f y = 0) →
                  ∀ {t : ℝ}, 0 < t →
                    μH[d] {x ∈ K | t < Real.sqrt (∑ k ∈ S,
                        (∫ y in E, dyadicScaledKernel d ψ k (x - y) * f y ∂μH[d]) ^ 2)} ≤
                      ENNReal.ofReal (C_smear / t) *
                        ∫⁻ y in E, ENNReal.ofReal |f y| ∂μH[d] := by
  let ψ_ext := liftSmoothCompactOddKernel d ψ
  have hψ_ext : IsSmoothCompactOddKernel ψ_ext := isSmoothCompactOddKernel_lift d hψ
  obtain ⟨R_ext, M_ext, L_ext, hR_ge, hM_ge, hL_ge, hψ_ext_supp, hψ_ext_sup, hψ_ext_lip⟩ :=
    hψ_ext.exists_support_sup_lip_bounds
  have hL_pos : 0 < L_ext := by linarith
  obtain ⟨C_w, hCw_pos, hweak_Γ⟩ :=
    bilipschitz_squareFunction_weak11 (N := m + d) hd hL₁ hL₂ hψ_ext
  obtain ⟨C₂, hC₂_pos, hL2_Γ⟩ :=
    bilipschitz_squareFunction_hausdorff_L2 (N := m + d) hd hL₁ hL₂ hψ_ext
  let C_err : ℝ := C_Γ * Real.sqrt ((5 : ℝ) ^ d * C₂) +
    16 * L_ext * ((12 : ℝ) ^ m * C) * (3 * R_ext + 2) ^ d * R_ext
  have hCerr_pos : 0 < C_err := by dsimp [C_err]; positivity
  let C_smear : ℝ := 2 * C_w + 2 * C_err
  refine ⟨C_smear, by dsimp [C_smear]; positivity,
    fun E hE g hg_lip hg_anti hΓ_adr hΓ_diam x₀ hx₀ r R hr hrR K hK_cpt hK_sub hK_emb S f hf
      hf_supp t ht ↦ ?_⟩
  by_cases hS_ne : S.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS_ne]
    have hempty : {x ∈ K | t < Real.sqrt (∑ k ∈ (∅ : Finset ℤ),
        (∫ y in E, dyadicScaledKernel d ψ k (x - y) * f y ∂μH[d]) ^ 2)} = ∅ := by
      ext x; simp [not_lt.mpr ht.le]
    rw [hempty, measure_empty]; exact bot_le
  by_cases hK_ne : K.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.mp hK_ne]
    simp only [Set.mem_empty_iff_false, false_and, Set.ofPred_false, measure_empty]
    exact bot_le
  set Γ : Set (EuclideanSpace ℝ (Fin (m + d))) := Set.range g
  set B_loc : Set (EuclideanSpace ℝ (Fin m)) := E ∩ Metric.ball x₀ R
  have hBloc_meas : MeasurableSet B_loc :=
    hE.isClosed.measurableSet.inter Metric.isOpen_ball.measurableSet
  have hK_meas : MeasurableSet K := hK_cpt.isClosed.measurableSet
  let fm : EuclideanSpace ℝ (Fin m) → ℝ := B_loc.indicator (hf.aestronglyMeasurable.mk f)
  have hfm_meas : Measurable fm :=
    (hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable).indicator hBloc_meas
  have hfm_zero : ∀ y, y ∉ B_loc → fm y = 0 := fun y hy ↦ Set.indicator_of_notMem hy _
  have hfm_ae : f =ᵐ[μH[d].restrict E] fm := by
    filter_upwards [hf.aestronglyMeasurable.ae_eq_mk,
      ae_restrict_mem hE.isClosed.measurableSet] with y hy hyE
    dsimp only [fm]
    by_cases hB : y ∈ B_loc
    · rw [Set.indicator_of_mem hB, hy]
    · have hnot : y ∉ Metric.ball x₀ R := fun h ↦ hB ⟨hyE, h⟩
      rw [Set.indicator_of_notMem hB, hf_supp y hnot]
  have hfm_memLp : MemLp fm 2 (μH[d].restrict E) := hf.ae_eq hfm_ae
  have hBloc_fin : μH[d] B_loc < ⊤ :=
    (hE.global_upper_bound hd hx₀ (by linarith)).trans_lt ENNReal.ofReal_lt_top
  have hfm_int : Integrable fm (μH[d].restrict E) := by
    have hL1 : ∫⁻ y in E, ENNReal.ofReal |fm y| ∂μH[d] < ⊤ := by
      have hrhs_ind : ∫⁻ y in B_loc, (1 + ENNReal.ofReal (fm y ^ 2)) ∂μH[d] =
          ∫⁻ y in E, B_loc.indicator (fun y ↦ 1 + ENNReal.ofReal (fm y ^ 2)) y ∂μH[d] := by
        rw [lintegral_indicator hBloc_meas, Measure.restrict_restrict hBloc_meas,
          Set.inter_eq_left.mpr Set.inter_subset_left]
      calc ∫⁻ y in E, ENNReal.ofReal |fm y| ∂μH[d]
          ≤ ∫⁻ y in B_loc, (1 + ENNReal.ofReal (fm y ^ 2)) ∂μH[d] := by
            rw [hrhs_ind]
            refine lintegral_mono fun y ↦ ?_
            by_cases hy : y ∈ B_loc
            · rw [Set.indicator_of_mem hy, ← ENNReal.ofReal_one,
                ← ENNReal.ofReal_add zero_le_one (sq_nonneg _)]
              refine ENNReal.ofReal_le_ofReal ?_
              have : 0 ≤ (|fm y| - 1) ^ 2 := sq_nonneg _
              nlinarith [sq_abs (fm y)]
            · rw [hfm_zero y hy, abs_zero, ENNReal.ofReal_zero]; exact bot_le
        _ = μH[d] B_loc + ∫⁻ y in B_loc, ENNReal.ofReal (fm y ^ 2) ∂μH[d] := by
            rw [lintegral_add_left measurable_const, setLIntegral_const, one_mul]
        _ ≤ μH[d] B_loc + ∫⁻ y in E, ENNReal.ofReal (fm y ^ 2) ∂μH[d] :=
            add_le_add_right (lintegral_mono_set Set.inter_subset_left) _
        _ < ⊤ := by
            rw [lintegral_ofReal_sq_eq_ofReal_integral_sq hfm_memLp]
            exact ENNReal.add_lt_top.mpr ⟨hBloc_fin, ENNReal.ofReal_lt_top⟩
    refine ⟨hfm_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    simpa only [Real.eNorm_eq_ofReal_abs] using hL1
  obtain ⟨p, hp_meas, hp_mem, hp_near⟩ := exists_measurable_quasi_nearest hK_cpt hK_ne
  let r_min : ℝ := S.inf' hS_ne (fun k ↦ (2 : ℝ) ^ k)
  have hrmin_pos : 0 < r_min := by
    have ⟨k, _, hkeq⟩ := Finset.exists_mem_eq_inf' hS_ne (fun k : ℤ ↦ (2 : ℝ) ^ k)
    dsimp only [r_min]; rw [hkeq]; positivity
  let ε₀ : ℝ := r_min / 100
  have hε₀_pos : 0 < ε₀ := by dsimp [ε₀]; positivity
  let ρ : EuclideanSpace ℝ (Fin m) → ℝ := fun y ↦ max ε₀ (dist y (p y) / 4)
  have hρ_meas : Measurable ρ :=
    measurable_const.max
      ((continuous_dist.measurable.comp (measurable_id.prodMk hp_meas)).div_const 4)
  have hp_emb : ∀ y, euclidEmbedLeft (d := d) (p y) ∈ Γ := fun y ↦ hK_emb ⟨p y, hp_mem y, rfl⟩
  have hρ_ge : ∀ y, ε₀ ≤ ρ y := fun y ↦ le_max_left _ _
  have hHker_meas := smearKernel_measurable hΓ_adr hp_meas hρ_meas
  have hHker_nn := smearKernel_nonneg (d := d) Γ p ρ
  have hHker_le := smearKernel_le hC_Γ hε₀_pos hΓ_adr hΓ_diam hp_emb hρ_ge
  have hHker_int := smearKernel_integrable hC_Γ hε₀_pos hΓ_adr hΓ_diam hp_emb hρ_ge
  have hHker_int1 := integral_smearKernel hC_Γ hε₀_pos hΓ_adr hΓ_diam hp_emb hρ_ge
  have hHker_lint1 := lintegral_smearKernel hC_Γ hε₀_pos hΓ_adr hΓ_diam hp_emb hρ_ge
  have hHker_supp : ∀ y z, ρ y ≤ dist z (euclidEmbedLeft (d := d) (p y)) →
      smearKernel (d := d) Γ p ρ y z = 0 :=
    fun _ _ hfar ↦ smearKernel_eq_zero_of_le hfar
  have hinner_err : ∀ y ∈ B_loc \ K,
      ∫⁻ x in K, ENNReal.ofReal (Real.sqrt (∑ k ∈ S,
        (dyadicScaledKernel d ψ k (x - y) -
          ∫ z in Γ, dyadicScaledKernel d ψ_ext k (euclidEmbedLeft (d := d) x - z) *
            smearKernel (d := d) Γ p ρ y z ∂μH[d]) ^ 2)) ∂μH[d] ≤ ENNReal.ofReal C_err :=
    fun y hy ↦ smearing_error_integral_bound hd hC hC_Γ hR_ge hL_pos hC₂_pos hψ
      hψ_ext_supp hψ_ext_lip hE hΓ_adr hΓ_diam (fun h hh ↦ hL2_Γ hg_lip hg_anti hh)
      hK_cpt (fun x hx ↦ (hK_sub hx).1) hK_emb hS_ne (hp_mem y) (hp_near y hy.2).2
  revert hHker_meas hHker_nn hHker_le hHker_int hHker_int1 hHker_lint1 hHker_supp hinner_err
  generalize smearKernel (d := d) Γ p ρ = Kker
  intro hHker_meas hHker_nn hHker_le hHker_int hHker_int1 hHker_lint1 hHker_supp hinner_err
  have hH1_memLp := smearPart1_memLp hK_cpt (fun x hx ↦ (hK_sub hx).1) hK_emb hfm_meas hfm_memLp
  have hHsm_memLp := smearRest_memLp hC_Γ hε₀_pos hr hrR hE hΓ_adr hΓ_diam hK_cpt hK_ne hK_sub
    hK_emb hp_mem (fun _ ↦ rfl) hHker_meas hHker_nn hHker_le hHker_supp hfm_meas hfm_int
  have hHtot_L1 := smearTot_L1_le hrR hE hΓ_adr hK_cpt hK_sub hK_emb
    hHker_meas hHker_nn hHker_lint1 hfm_meas hfm_ae
  let H_tot : EuclideanSpace ℝ (Fin (m + d)) → ℝ := fun z ↦
    (euclidEmbedLeft (d := d) '' K).indicator (fun z ↦ fm (euclidProjLeft z)) z +
      ∫ y in B_loc \ K, fm y * Kker y z ∂μH[d]
  have hHtot_memLp : MemLp H_tot 2 (μH[d].restrict Γ) := hH1_memLp.add hHsm_memLp
  have hdiff_eq := fun k x ↦ smearDiff_eq hR_ge hrR hψ hψ_ext_supp hψ_ext_sup hE hΓ_adr
    hΓ_diam hK_cpt hK_ne hK_sub hK_emb hHker_meas hHker_nn hHker_int hHker_int1 hHker_lint1
    hfm_meas hfm_ae hfm_zero hfm_int hH1_memLp hHsm_memLp k x
  obtain ⟨hErr_meas, hErrS_L1⟩ :=
    smearError_L1_bound hψ hψ_ext_sup hE hΓ_adr hK_cpt (fun x hx ↦ (hK_sub hx).1)
      hHker_meas hHker_nn hHker_int hHker_int1 hfm_meas hfm_ae hfm_int hdiff_eq hinner_err
  let QE : ℤ → EuclideanSpace ℝ (Fin m) → ℝ := fun k x ↦
    ∫ y in E, dyadicScaledKernel d ψ k (x - y) * f y ∂μH[d]
  let QΓ : ℤ → EuclideanSpace ℝ (Fin (m + d)) → ℝ := fun k z ↦
    ∫ w in Γ, dyadicScaledKernel d ψ_ext k (z - w) * H_tot w ∂μH[d]
  let ErrS : EuclideanSpace ℝ (Fin m) → ℝ := fun x ↦
    Real.sqrt (∑ k ∈ S, (QE k x - QΓ k (euclidEmbedLeft (d := d) x)) ^ 2)
  let Bad1 : Set (EuclideanSpace ℝ (Fin m)) :=
    {x ∈ K | t / 2 < Real.sqrt (∑ k ∈ S, QΓ k (euclidEmbedLeft (d := d) x) ^ 2)}
  let Bad2 : Set (EuclideanSpace ℝ (Fin m)) := {x ∈ K | t / 2 < ErrS x}
  have hsub_union : {x ∈ K | t < Real.sqrt (∑ k ∈ S, QE k x ^ 2)} ⊆ Bad1 ∪ Bad2 := by
    intro x ⟨hxK, hxgt⟩
    by_contra hnot
    have h1 : Real.sqrt (∑ k ∈ S, QΓ k (euclidEmbedLeft (d := d) x) ^ 2) ≤ t / 2 :=
      le_of_not_gt fun h ↦ hnot (Or.inl ⟨hxK, h⟩)
    have h2 : ErrS x ≤ t / 2 := le_of_not_gt fun h ↦ hnot (Or.inr ⟨hxK, h⟩)
    have htri : Real.sqrt (∑ k ∈ S, QE k x ^ 2) ≤
        Real.sqrt (∑ k ∈ S, QΓ k (euclidEmbedLeft (d := d) x) ^ 2) + ErrS x := by
      have heq : ∑ k ∈ S, QE k x ^ 2 =
          ∑ k ∈ S, (QΓ k (euclidEmbedLeft (d := d) x) +
            (QE k x - QΓ k (euclidEmbedLeft (d := d) x))) ^ 2 :=
        Finset.sum_congr rfl fun k _ ↦ by ring
      rw [heq]
      exact sqrt_sum_sq_add_le S _ _
    linarith
  have hBad1_le : μH[d] Bad1 ≤
      ENNReal.ofReal (2 * C_w / t) * ∫⁻ y in E, ENNReal.ofReal |f y| ∂μH[d] := by
    have himg_sub : euclidEmbedLeft (d := d) '' Bad1 ⊆
        {z ∈ Γ | t / 2 < Real.sqrt (∑ k ∈ S, QΓ k z ^ 2)} := by
      rintro _ ⟨x, ⟨hxK, hxgt⟩, rfl⟩
      exact ⟨hK_emb ⟨x, hxK, rfl⟩, hxgt⟩
    have hweak := hweak_Γ hg_lip hg_anti S hHtot_memLp (half_pos ht)
    have hmul : ENNReal.ofReal (t / 2) * μH[d] Bad1 ≤
        ENNReal.ofReal C_w * ∫⁻ y in E, ENNReal.ofReal |f y| ∂μH[d] := by
      calc ENNReal.ofReal (t / 2) * μH[d] Bad1
          = ENNReal.ofReal (t / 2) * μH[d] (euclidEmbedLeft (d := d) '' Bad1) := by
            rw [isometry_euclidEmbedLeft.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg d))]
        _ ≤ ENNReal.ofReal (t / 2) *
              μH[d] {z ∈ Γ | t / 2 < Real.sqrt (∑ k ∈ S, QΓ k z ^ 2)} :=
            mul_le_mul_right (measure_mono himg_sub) _
        _ ≤ ENNReal.ofReal C_w * ∫⁻ z in Γ, ENNReal.ofReal |H_tot z| ∂μH[d] := hweak
        _ ≤ ENNReal.ofReal C_w * ∫⁻ y in E, ENNReal.ofReal |f y| ∂μH[d] :=
            mul_le_mul_right hHtot_L1 _
    have hinv_mul := mul_le_mul_right hmul (ENNReal.ofReal (2 / t))
    have hcancel : ENNReal.ofReal (2 / t) * ENNReal.ofReal (t / 2) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      have : (2 / t) * (t / 2) = 1 := by field_simp [ht.ne']
      rw [this, ENNReal.ofReal_one]
    rw [← mul_assoc, hcancel, one_mul, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity)] at hinv_mul
    have h2 : (2 / t) * C_w = 2 * C_w / t := by ring
    rwa [h2] at hinv_mul
  have hBad2_le : μH[d] Bad2 ≤
      ENNReal.ofReal (2 * C_err / t) * ∫⁻ y in E, ENNReal.ofReal |f y| ∂μH[d] := by
    have hmul : ENNReal.ofReal (t / 2) * μH[d] Bad2 ≤
        ∫⁻ x in K, ENNReal.ofReal (ErrS x) ∂μH[d] := by
      have hsub : Bad2 ⊆ K := fun x hx ↦ hx.1
      have hBad2_meas : MeasurableSet Bad2 :=
        hK_meas.inter (measurableSet_lt measurable_const hErr_meas)
      calc ENNReal.ofReal (t / 2) * μH[d] Bad2
          = ∫⁻ _ in Bad2, ENNReal.ofReal (t / 2) ∂μH[d] := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ x in Bad2, ENNReal.ofReal (ErrS x) ∂μH[d] :=
            setLIntegral_mono' hBad2_meas fun x hx ↦ ENNReal.ofReal_le_ofReal hx.2.le
        _ ≤ ∫⁻ x in K, ENNReal.ofReal (ErrS x) ∂μH[d] := lintegral_mono_set hsub
    have hmul2 := hmul.trans hErrS_L1
    have hinv_mul := mul_le_mul_right hmul2 (ENNReal.ofReal (2 / t))
    have hcancel : ENNReal.ofReal (2 / t) * ENNReal.ofReal (t / 2) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      have : (2 / t) * (t / 2) = 1 := by field_simp [ht.ne']
      rw [this, ENNReal.ofReal_one]
    rw [← mul_assoc, hcancel, one_mul, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity)] at hinv_mul
    have h2 : (2 / t) * C_err = 2 * C_err / t := by ring
    rwa [h2] at hinv_mul
  calc μH[d] {x ∈ K | t < Real.sqrt (∑ k ∈ S, QE k x ^ 2)}
      ≤ μH[d] (Bad1 ∪ Bad2) := measure_mono hsub_union
    _ ≤ μH[d] Bad1 + μH[d] Bad2 := measure_union_le _ _
    _ ≤ ENNReal.ofReal (2 * C_w / t) * ∫⁻ y in E, ENNReal.ofReal |f y| ∂μH[d] +
          ENNReal.ofReal (2 * C_err / t) * ∫⁻ y in E, ENNReal.ofReal |f y| ∂μH[d] :=
        add_le_add hBad1_le hBad2_le
    _ = ENNReal.ofReal (C_smear / t) * ∫⁻ y in E, ENNReal.ofReal |f y| ∂μH[d] := by
        rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 2; dsimp [C_smear]; ring

public section

/-- **David–Semmes smearing weak-`(1, 1)` estimate on a bi-Lipschitz piece.** Given a compact piece
`K ⊆ E ∩ B(x₀, r)` whose isometric embedding `euclidEmbedLeft '' K` lies inside a global
bi-Lipschitz image `Γ = range g ⊆ ℝ^{m+d}` of `ℝ^d`, a finite scale set `S : Finset ℤ`, and any
function `f ∈ L²(μH[d] ⌞ E)`, the finite-scale discrete square function of `f` on `E` satisfies a
weak-`(1, 1)` estimate on `K` with a constant depending only on `(m, d, C, C_Γ, L₁, L₂, ψ)`. -/
theorem bilipschitz_piece_smearing_weak11 {m d : ℕ} (hd : 1 ≤ d)
    {C C_Γ : ℝ} (hC : 0 < C) (hC_Γ : 0 < C_Γ)
    {L₁ L₂ : ℝ≥0} (hL₁ : 0 < (L₁ : ℝ)) (hL₂ : 0 < (L₂ : ℝ))
    {ψ : EuclideanSpace ℝ (Fin m) → ℝ} (hψ : IsSmoothCompactOddKernel ψ) :
    ∃ C_smear : ℝ, 0 < C_smear ∧
      ∀ ⦃E : Set (EuclideanSpace ℝ (Fin m))⦄, IsADRegularSetWith d C E →
        ∀ ⦃g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (m + d))⦄,
          LipschitzWith L₁ g → AntilipschitzWith L₂ g →
          IsADRegularSetWith d C_Γ (Set.range g) → Metric.ediam (Set.range g) = ⊤ →
          ∀ ⦃x₀ : EuclideanSpace ℝ (Fin m)⦄, x₀ ∈ E →
            ∀ ⦃r : ℝ⦄, 0 < r →
              ∀ ⦃K : Set (EuclideanSpace ℝ (Fin m))⦄,
                IsCompact K → K ⊆ E ∩ Metric.ball x₀ r →
                euclidEmbedLeft (d := d) '' K ⊆ Set.range g →
                ∀ (S : Finset ℤ) ⦃f : EuclideanSpace ℝ (Fin m) → ℝ⦄,
                  MemLp f 2 (μH[d].restrict E) →
                  ∀ {t : ℝ}, 0 < t →
                    μH[d] {x ∈ K | t < Real.sqrt (∑ k ∈ S,
                        (∫ y in E, dyadicScaledKernel d ψ k (x - y) * f y ∂μH[d]) ^ 2)} ≤
                      ENNReal.ofReal (C_smear / t) *
                        ∫⁻ y in E, ENNReal.ofReal |f y| ∂μH[d] := by
  obtain ⟨C_smear, hCsmear_pos, hsmear⟩ :=
    bilipschitz_piece_smearing_weak11_of_ball_support hd hC hC_Γ hL₁ hL₂ hψ
  obtain ⟨R_ψ, _, _, hRψ_ge, _, _, hψ_supp, _, _⟩ := hψ.exists_support_sup_lip_bounds
  have hRψ_pos : 0 < R_ψ := by linarith
  refine ⟨C_smear, hCsmear_pos,
    fun E hE g hg_lip hg_anti hΓ_adr hΓ_diam x₀ hx₀ r hr K hK_cpt hK_sub hK_emb S f hf t ht ↦ ?_⟩
  by_cases hS_ne : S.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS_ne]
    have hempty : {x ∈ K | t < Real.sqrt (∑ k ∈ (∅ : Finset ℤ),
        (∫ y in E, dyadicScaledKernel d ψ k (x - y) * f y ∂μH[d]) ^ 2)} = ∅ := by
      ext x; simp [not_lt.mpr ht.le]
    rw [hempty, measure_empty]; exact bot_le
  let k_max : ℤ := S.max' hS_ne
  let R : ℝ := r + R_ψ * (2 : ℝ) ^ k_max + 1
  have hrR : r ≤ R := by dsimp [R]; linarith [show 0 < R_ψ * (2 : ℝ) ^ k_max by positivity]
  let f_cut : EuclideanSpace ℝ (Fin m) → ℝ := (Metric.ball x₀ R).indicator f
  have hf_cut_memLp : MemLp f_cut 2 (μH[d].restrict E) :=
    hf.indicator Metric.isOpen_ball.measurableSet.nullMeasurableSet
  have hf_cut_supp : ∀ y, y ∉ Metric.ball x₀ R → f_cut y = 0 :=
    fun y hy ↦ Set.indicator_of_notMem hy f
  have hQ_eq : ∀ k ∈ S, ∀ x ∈ K,
      ∫ y in E, dyadicScaledKernel d ψ k (x - y) * f y ∂μH[d] =
        ∫ y in E, dyadicScaledKernel d ψ k (x - y) * f_cut y ∂μH[d] := fun k hk x hxK ↦ by
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only [f_cut]
    by_cases hyB : y ∈ Metric.ball x₀ R
    · rw [Set.indicator_of_mem hyB]
    · rw [Set.indicator_of_notMem hyB, mul_zero]
      have hy_far : R ≤ dist y x₀ := by
        by_contra hlt; exact hyB (Metric.mem_ball.mpr (lt_of_not_ge hlt))
      have hx_ball : dist x x₀ < r := Metric.mem_ball.mp (hK_sub hxK).2
      have hxy_ge : R_ψ * (2 : ℝ) ^ k_max + 1 ≤ ‖x - y‖ := by
        rw [← dist_eq_norm, dist_comm]
        have htri := dist_triangle y x x₀
        dsimp only [R] at hy_far
        linarith
      have hk_le : k ≤ k_max := Finset.le_max' S k hk
      have hpow_le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ k_max := zpow_le_zpow_right₀ one_le_two hk_le
      have hfar : R_ψ * (2 : ℝ) ^ k ≤ ‖x - y‖ := by
        nlinarith [show R_ψ * (2 : ℝ) ^ k ≤ R_ψ * (2 : ℝ) ^ k_max from
          mul_le_mul_of_nonneg_left hpow_le hRψ_pos.le]
      have h0 : dyadicScaledKernel d ψ k (x - y) = 0 := by
        rw [dyadicScaledKernel_apply]
        have h1 : R_ψ ≤ ‖(2 : ℝ) ^ (-k) • (x - y)‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          calc R_ψ = (2 : ℝ) ^ (-k) * (R_ψ * (2 : ℝ) ^ k) := by
                rw [zpow_neg]; field_simp [show (2 : ℝ) ^ k ≠ 0 by positivity]
            _ ≤ (2 : ℝ) ^ (-k) * ‖x - y‖ := mul_le_mul_of_nonneg_left hfar (by positivity)
        rw [hψ_supp _ h1, mul_zero]
      rw [h0, zero_mul]
  have hset_eq : {x ∈ K | t < Real.sqrt (∑ k ∈ S,
        (∫ y in E, dyadicScaledKernel d ψ k (x - y) * f y ∂μH[d]) ^ 2)} =
      {x ∈ K | t < Real.sqrt (∑ k ∈ S,
        (∫ y in E, dyadicScaledKernel d ψ k (x - y) * f_cut y ∂μH[d]) ^ 2)} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    refine and_congr_right fun hxK ↦ ?_
    rw [Finset.sum_congr rfl fun k hk ↦ by rw [hQ_eq k hk x hxK]]
  have hL1_le : ∫⁻ y in E, ENNReal.ofReal |f_cut y| ∂μH[d] ≤
      ∫⁻ y in E, ENNReal.ofReal |f y| ∂μH[d] := by
    refine lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal ?_
    dsimp only [f_cut]
    by_cases hy : y ∈ Metric.ball x₀ R
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy, abs_zero]; exact abs_nonneg _
  rw [hset_eq]
  exact (hsmear hE hg_lip hg_anti hΓ_adr hΓ_diam hx₀ hr hrR hK_cpt hK_sub hK_emb S hf_cut_memLp
    hf_cut_supp ht).trans (mul_le_mul_right hL1_le _)

end

end SmearingWeakOneOne

end PaperLib.Analysis.QuantitativeRectifiability
