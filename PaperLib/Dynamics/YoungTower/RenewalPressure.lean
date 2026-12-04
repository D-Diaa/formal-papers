module

public import PaperLib.Dynamics.YoungTower.ExcursionWords
public import PaperLib.Dynamics.YoungTower.TiltedPressure

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Renewal Cumulant Generating Function Convergence via Tilted Excursion Operators

Connects the two-parameter tilted transfer operator spectral package (`TiltedPressure`) on the
quotient Gibbs–Markov base `(Q, fbar, νbar)` to the normalized cumulant generating function
`(n : ℝ)⁻¹ * Real.log (∫ ω, Real.exp (t * G n ω) ∂μ_Ω)` of any sequence of observables `G n`
on a probability space `(Ω, μ_Ω)` projecting measure-preservingly to `YoungTower Rbar` whose
excursions match `birkhoffSum fbar Φbar (returnCount n)` up to roof-envelope boundary terms
`C_err * (V y + V (fbar^[k] y))` under standard Lean axioms.

## Main declarations

- `Dynamics.IsFullBranchGibbsMarkov.tendsto_cgf_of_quotient_excursion_bounds`: local convergence
  `(n : ℝ)⁻¹ * Real.log (∫ ω, Real.exp (t * G n ω) ∂μ_Ω) → Λ t` on a shrunk open interval
  `(-t₂, t₂)` around `0`.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

open PaperLib.Dynamics

namespace Dynamics

section TiltedExcursionCGF

namespace IsFullBranchGibbsMarkov

variable {Q J : Type*} [MetricSpace Q] [CompleteSpace Q] [MeasurableSpace Q] [BorelSpace Q]
  [Countable J] [Nonempty J]
  {fbar : Q → Q} {m νbar : Measure Q} {P : J → Set Q} {β₁ : ℝ}

private lemma lintegral_finset_sum_aux {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ℕ) (g : ℕ → α → ℝ≥0∞) (hg : ∀ k ∈ s, Measurable (g k)) :
    ∫⁻ x, (∑ k ∈ s, g k x) ∂μ = ∑ k ∈ s, ∫⁻ x, g k x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    rw [lintegral_add_left (hg a (Finset.mem_insert_self a t)),
      ih fun k hk ↦ hg k (Finset.mem_insert_of_mem hk)]

private lemma integral_finset_sum_aux {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (g : ι → α → ℝ) (hg : ∀ i ∈ s, Integrable (g i) μ) :
    ∫ x, (∑ i ∈ s, g i x) ∂μ = ∑ i ∈ s, ∫ x, g i x ∂μ := by
  classical
  suffices hboth : Integrable (fun x ↦ ∑ i ∈ s, g i x) μ ∧
      ∫ x, (∑ i ∈ s, g i x) ∂μ = ∑ i ∈ s, ∫ x, g i x ∂μ from hboth.2
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    have ha : Integrable (g a) μ := hg a (Finset.mem_insert_self a t)
    rcases ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)) with ⟨ht_int, ht_eq⟩
    exact ⟨ha.add ht_int, by rw [integral_add ha ht_int, ht_eq]⟩

private lemma lintegral_tiltedFamily_step (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} (hRm : Measurable Rbar) (hInt : Integrable (fun y ↦ (Rbar y : ℝ)) νbar)
    {Rj : J → ℕ} (hRj1 : ∀ j, 1 ≤ Rj j) (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j)
    {ρ α γ δ₀ C₀ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hα0 : 0 < α) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hδ₀ : 0 < δ₀)
    (hSum_high : Summable (fun j : J ↦ νbar.real (P j) * Real.exp ((α + 2 * δ₀) * (Rj j : ℝ))))
    {Φbar : Q → ℝ} (hΦm : Measurable Φbar) (hΦ : h.IsSinaiBowenObs Rbar Rj ρ γ C₀ Φbar)
    {p : ℝ × ℝ} (ht_dom : |p.1| * C₀ ≤ α * (1 - ρ) / 2) (hp_dom : |p.1| * C₀ - p.2 ≤ δ₀)
    (u : WeightedHolder (GoodRoofSet fbar Rbar ρ) (roofEnvelope fbar Rbar ρ) α γ)
    (hu0 : ∀ z, 0 ≤ u z)
    {G : Q → ℝ≥0∞} (hGm : Measurable G) :
    ∫⁻ y : Q,
        ENNReal.ofReal (Real.exp (p.1 * Φbar y - p.2 * (Rbar y : ℝ)) * u.extZero y) *
          G (fbar y) ∂νbar =
      ∫⁻ z : Q, ENNReal.ofReal
        ((h.tiltedFamily hRj_eq hρ0 hα0 hγ0 hγ1 Φbar p u).extZero z) * G z ∂νbar := by
  let S := GoodRoofSet fbar Rbar ρ
  let V := roofEnvelope fbar Rbar ρ
  have hSm : MeasurableSet S := measurableSet_goodRoofSet h.measurable_f hRm ρ
  have hVm : Measurable V := measurable_roofEnvelope h.measurable_f hRm ρ
  have hSc : νbar Sᶜ = 0 :=
    measure_compl_goodRoofSet_eq_zero h.measurePreserving_inv hRm hInt hρ0 hρ1
  have hcov : ∫⁻ y : Q,
        ENNReal.ofReal (Real.exp (p.1 * Φbar y - p.2 * (Rbar y : ℝ)) * u.extZero y) *
          G (fbar y) ∂νbar =
      ∑' j : J, ∫⁻ y in P j,
        ENNReal.ofReal (Real.exp (p.1 * Φbar y - p.2 * (Rbar y : ℝ)) * u.extZero y) *
          G (fbar y) ∂νbar := by
    calc _ = ∫⁻ y in ⋃ j : J, P j,
          ENNReal.ofReal (Real.exp (p.1 * Φbar y - p.2 * (Rbar y : ℝ)) * u.extZero y) *
            G (fbar y) ∂νbar := by rw [h.iUnion_piece, Measure.restrict_univ]
      _ = _ := lintegral_iUnion h.measurableSet_piece h.pairwise_disjoint _
  rw [hcov]
  have hpiece : ∀ j : J,
      ∫⁻ y in P j,
        ENNReal.ofReal (Real.exp (p.1 * Φbar y - p.2 * (Rbar y : ℝ)) * u.extZero y) *
          G (fbar y) ∂νbar =
      ∫⁻ z : Q, ENNReal.ofReal (h.normWeight j z *
          Real.exp (p.1 * Φbar (h.inverseBranch j z) - p.2 * (Rj j : ℝ)) *
          u.extZero (h.inverseBranch j z)) * G z ∂νbar := fun j ↦ by
    let φ_j : Q → ℝ≥0∞ := fun y ↦
      ENNReal.ofReal (Real.exp (p.1 * Φbar y - p.2 * (Rj j : ℝ)) * u.extZero y) * G (fbar y)
    have hφ_m : Measurable φ_j :=
      (ENNReal.measurable_ofReal.comp
        ((Real.measurable_exp.comp ((hΦm.const_mul p.1).sub measurable_const)).mul
          (u.measurable_extZero hSm hVm hγ0))).mul (hGm.comp h.measurable_f)
    have hcongr : ∫⁻ y in P j,
          ENNReal.ofReal (Real.exp (p.1 * Φbar y - p.2 * (Rbar y : ℝ)) * u.extZero y) *
            G (fbar y) ∂νbar =
        ∫⁻ y in P j ∩ fbar ⁻¹' Set.univ, φ_j y ∂νbar := by
      rw [Set.preimage_univ, Set.inter_univ]
      exact setLIntegral_congr_fun (h.measurableSet_piece j) fun y hy ↦ by
        dsimp only [φ_j]; rw [hRj_eq j y hy]
    rw [hcongr, h.setLIntegral_comp_inverseBranch_inv j MeasurableSet.univ hφ_m,
      Measure.restrict_univ]
    refine lintegral_congr fun z ↦ ?_
    dsimp only [φ_j]
    rw [h.apply_inverseBranch j z, ← mul_assoc,
      ← ENNReal.ofReal_mul (h.normWeight_pos j z).le, mul_assoc]
  simp_rw [hpiece]
  have hHj_m : ∀ j : J, Measurable (fun z : Q ↦
      ENNReal.ofReal (h.normWeight j z *
        Real.exp (p.1 * Φbar (h.inverseBranch j z) - p.2 * (Rj j : ℝ)) *
        u.extZero (h.inverseBranch j z)) * G z) := fun j ↦
    (ENNReal.measurable_ofReal.comp
      (((h.measurable_normWeight j).mul
        (Real.measurable_exp.comp
          (((hΦm.comp (h.measurable_inverseBranch j)).const_mul p.1).sub measurable_const))).mul
        ((u.measurable_extZero hSm hVm hγ0).comp (h.measurable_inverseBranch j)))).mul hGm
  rw [← lintegral_tsum fun j ↦ (hHj_m j).aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_iff.mpr hSc] with z hz
  simp_rw [ENNReal.tsum_mul_right]
  congr 1
  have hterm_eq : (fun j : J ↦ ENNReal.ofReal (h.normWeight j z *
        Real.exp (p.1 * Φbar (h.inverseBranch j z) - p.2 * (Rj j : ℝ)) *
        u.extZero (h.inverseBranch j z))) =
      fun j : J ↦ ENNReal.ofReal (h.normWeight j z *
        Real.exp (p.1 * Φbar (h.inverseBranch j z) - p.2 * (Rj j : ℝ)) *
        u ⟨h.inverseBranch j z, (h.inverseBranch_mem_goodRoofSet_iff hρ0 j z).mpr hz⟩) :=
    funext fun j ↦ by
      rw [u.extZero_of_mem ((h.inverseBranch_mem_goodRoofSet_iff hρ0 j z).mpr hz)]
  rw [hterm_eq,
    ← ENNReal.ofReal_tsum_of_nonneg
      (fun j ↦ mul_nonneg (mul_nonneg (h.normWeight_pos j z).le (Real.exp_pos _).le) (hu0 _))
      (h.summable_tiltedFamily_terms hRj1 hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hδ₀ hSum_high hΦ
        ht_dom hp_dom u ⟨z, hz⟩),
    (h.tiltedFamily hRj_eq hρ0 hα0 hγ0 hγ1 Φbar p u).extZero_of_mem hz,
    h.tiltedFamily_apply hRj1 hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hδ₀ hSum_high hΦ ht_dom hp_dom u ⟨z, hz⟩]

private lemma lintegral_tiltedFamily_pow (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} (hRm : Measurable Rbar) (hInt : Integrable (fun y ↦ (Rbar y : ℝ)) νbar)
    {Rj : J → ℕ} (hRj1 : ∀ j, 1 ≤ Rj j) (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j)
    {ρ α γ δ₀ C₀ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hα0 : 0 < α) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hδ₀ : 0 < δ₀)
    (hSum_high : Summable (fun j : J ↦ νbar.real (P j) * Real.exp ((α + 2 * δ₀) * (Rj j : ℝ))))
    {Φbar : Q → ℝ} (hΦm : Measurable Φbar) (hΦ : h.IsSinaiBowenObs Rbar Rj ρ γ C₀ Φbar)
    {p : ℝ × ℝ} (ht_dom : |p.1| * C₀ ≤ α * (1 - ρ) / 2) (hp_dom : |p.1| * C₀ - p.2 ≤ δ₀) :
    ∀ (m_it : ℕ)
      (u : WeightedHolder (GoodRoofSet fbar Rbar ρ) (roofEnvelope fbar Rbar ρ) α γ),
      (∀ z, 0 ≤ u z) →
      ∀ {G : Q → ℝ≥0∞}, Measurable G →
        (∀ z, 0 ≤ ((h.tiltedFamily hRj_eq hρ0 hα0 hγ0 hγ1 Φbar p ^ m_it) u) z) ∧
        ∫⁻ y : Q,
            ENNReal.ofReal
              (Real.exp (p.1 * birkhoffSum fbar Φbar m_it y -
                p.2 * (∑ i ∈ Finset.range m_it, (Rbar (fbar^[i] y) : ℝ))) * u.extZero y) *
              G (fbar^[m_it] y) ∂νbar =
          ∫⁻ z : Q,
            ENNReal.ofReal
              (((h.tiltedFamily hRj_eq hρ0 hα0 hγ0 hγ1 Φbar p ^ m_it) u).extZero z) * G z ∂νbar
  | 0, u, hu0, G, _ => by
    refine ⟨hu0, lintegral_congr fun y ↦ ?_⟩
    simp [birkhoffSum_zero]
  | m_it + 1, u, hu0, G, hGm => by
    let L_p := h.tiltedFamily hRj_eq hρ0 hα0 hγ0 hγ1 Φbar p
    have hu1_nn : ∀ z, 0 ≤ (L_p u) z := fun z ↦
      (h.tiltedFamily_mono hRj1 hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hδ₀ hSum_high hΦ le_rfl ht_dom hp_dom
        hu0 (fun _ ↦ le_rfl) z).1
    rcases h.lintegral_tiltedFamily_pow hRm hInt hRj1 hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hδ₀ hSum_high
      hΦm hΦ ht_dom hp_dom m_it (L_p u) hu1_nn hGm with ⟨hpow_nn, hpow_int⟩
    refine ⟨fun z ↦ by rw [pow_succ]; exact hpow_nn z, ?_⟩
    let G_tail : Q → ℝ≥0∞ := fun w ↦
      ENNReal.ofReal (Real.exp (p.1 * birkhoffSum fbar Φbar m_it w -
        p.2 * (∑ i ∈ Finset.range m_it, (Rbar (fbar^[i] w) : ℝ)))) * G (fbar^[m_it] w)
    have hGt_m : Measurable G_tail := by
      have hsum_m : Measurable (fun w : Q ↦ ∑ i ∈ Finset.range m_it, (Rbar (fbar^[i] w) : ℝ)) :=
        Finset.measurable_sum _ fun i _ ↦
          measurable_from_top.comp (hRm.comp (h.measurable_f.iterate i))
      have hb_m : Measurable (birkhoffSum fbar Φbar m_it) := by
        unfold birkhoffSum
        exact Finset.measurable_sum _ fun i _ ↦ hΦm.comp (h.measurable_f.iterate i)
      exact (ENNReal.measurable_ofReal.comp
        (Real.measurable_exp.comp ((hb_m.const_mul p.1).sub (hsum_m.const_mul p.2)))).mul
        (hGm.comp (h.measurable_f.iterate m_it))
    have hlhs : ∫⁻ y : Q,
          ENNReal.ofReal
            (Real.exp (p.1 * birkhoffSum fbar Φbar (m_it + 1) y -
              p.2 * (∑ i ∈ Finset.range (m_it + 1), (Rbar (fbar^[i] y) : ℝ))) * u.extZero y) *
            G (fbar^[m_it + 1] y) ∂νbar =
        ∫⁻ y : Q,
          ENNReal.ofReal (Real.exp (p.1 * Φbar y - p.2 * (Rbar y : ℝ)) * u.extZero y) *
            G_tail (fbar y) ∂νbar := by
      refine lintegral_congr fun y ↦ ?_
      dsimp only [G_tail]
      have hu_nn : 0 ≤ u.extZero y := by
        by_cases hy : y ∈ GoodRoofSet fbar Rbar ρ
        · rw [u.extZero_of_mem hy]; exact hu0 ⟨y, hy⟩
        · rw [u.extZero_of_notMem hy]
      have hsum_succ : (∑ i ∈ Finset.range (m_it + 1), (Rbar (fbar^[i] y) : ℝ)) =
          (Rbar y : ℝ) + ∑ i ∈ Finset.range m_it, (Rbar (fbar^[i] (fbar y)) : ℝ) := by
        rw [Finset.sum_range_succ']
        simp [Function.iterate_succ_apply, add_comm]
      rw [birkhoffSum_succ_left_aux, hsum_succ, Function.iterate_succ_apply,
        show p.1 * (Φbar y + birkhoffSum fbar Φbar m_it (fbar y)) -
            p.2 * ((Rbar y : ℝ) + ∑ i ∈ Finset.range m_it, (Rbar (fbar^[i] (fbar y)) : ℝ)) =
          (p.1 * Φbar y - p.2 * (Rbar y : ℝ)) +
            (p.1 * birkhoffSum fbar Φbar m_it (fbar y) -
              p.2 * (∑ i ∈ Finset.range m_it, (Rbar (fbar^[i] (fbar y)) : ℝ))) by ring,
        Real.exp_add,
        show Real.exp (p.1 * Φbar y - p.2 * (Rbar y : ℝ)) *
            Real.exp (p.1 * birkhoffSum fbar Φbar m_it (fbar y) -
              p.2 * (∑ i ∈ Finset.range m_it, (Rbar (fbar^[i] (fbar y)) : ℝ))) * u.extZero y =
          (Real.exp (p.1 * Φbar y - p.2 * (Rbar y : ℝ)) * u.extZero y) *
            Real.exp (p.1 * birkhoffSum fbar Φbar m_it (fbar y) -
              p.2 * (∑ i ∈ Finset.range m_it, (Rbar (fbar^[i] (fbar y)) : ℝ))) by ring,
        ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le hu_nn), mul_assoc]
    have hmid : ∫⁻ z : Q, ENNReal.ofReal ((L_p u).extZero z) * G_tail z ∂νbar =
        ∫⁻ z : Q, ENNReal.ofReal (Real.exp (p.1 * birkhoffSum fbar Φbar m_it z -
            p.2 * (∑ i ∈ Finset.range m_it, (Rbar (fbar^[i] z) : ℝ))) * (L_p u).extZero z) *
          G (fbar^[m_it] z) ∂νbar := by
      refine lintegral_congr fun z ↦ ?_
      dsimp only [G_tail]
      have hLu_nn : 0 ≤ (L_p u).extZero z := by
        by_cases hz : z ∈ GoodRoofSet fbar Rbar ρ
        · rw [(L_p u).extZero_of_mem hz]; exact hu1_nn ⟨z, hz⟩
        · rw [(L_p u).extZero_of_notMem hz]
      rw [← mul_assoc, ← ENNReal.ofReal_mul hLu_nn, mul_comm ((L_p u).extZero z)]
    rw [hlhs,
      h.lintegral_tiltedFamily_step hRm hInt hRj1 hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hδ₀ hSum_high
        hΦm hΦ ht_dom hp_dom u hu0 hGt_m,
      hmid, hpow_int, pow_succ]
    rfl

private lemma eventually_cgf_upper_bound_aux (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} (hRm : Measurable Rbar) (hR1 : ∀ y, 1 ≤ Rbar y)
    (hInt : Integrable (fun y ↦ (Rbar y : ℝ)) νbar)
    {Rj : J → ℕ} (hRj1 : ∀ j, 1 ≤ Rj j) (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j)
    {ρ α γ δ₀ C₀ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hα0 : 0 < α) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hδ₀ : 0 < δ₀)
    (hSum_high : Summable (fun j : J ↦ νbar.real (P j) * Real.exp ((α + 2 * δ₀) * (Rj j : ℝ))))
    (hInt_2w : Integrable (fun x : Q ↦ Real.exp (2 * α * roofEnvelope fbar Rbar ρ x)) νbar)
    {Φbar : Q → ℝ} (hΦm : Measurable Φbar) (hΦ : h.IsSinaiBowenObs Rbar Rj ρ γ C₀ Φbar)
    {t₁ : ℝ} {Λ : ℝ → ℝ}
    (hdom_mid : ∀ t ∈ Set.Ioo (-t₁) t₁,
      |t| * C₀ ≤ α * (1 - ρ) / 4 ∧ |t| * C₀ - Λ t ≤ δ₀ / 2)
    (h_sup : ∀ t ∈ Set.Ioo (-t₁) t₁, ∀ ε > 0,
      ∃ (C_up r_up : ℝ), 0 < C_up ∧ 0 < r_up ∧ r_up < 1 ∧
        ∀ (u : WeightedHolder (GoodRoofSet fbar Rbar ρ) (roofEnvelope fbar Rbar ρ) α γ),
          (∀ z, 0 ≤ u z) →
          ∀ (m_it : ℕ) (y : GoodRoofSet fbar Rbar ρ),
            0 ≤ ((h.tiltedFamily hRj_eq hρ0 hα0 hγ0 hγ1 Φbar (t, Λ t + ε) ^ m_it) u) y ∧
              ((h.tiltedFamily hRj_eq hρ0 hα0 hγ0 hγ1 Φbar (t, Λ t + ε) ^ m_it) u) y ≤
                C_up * ‖u‖ * r_up ^ m_it * Real.exp (α * roofEnvelope fbar Rbar ρ y.1))
    {Ω : Type*} [MeasurableSpace Ω] {μ_Ω : Measure Ω}
    {π_q : Ω → YoungTower Rbar} (hmp_q : MeasurePreserving π_q μ_Ω (YoungTower.measure νbar Rbar))
    {G : ℕ → Ω → ℝ} {C_err : ℝ} (hCerr : 0 ≤ C_err)
    (hexcur : ∀ (n : ℕ) (ω : Ω), (π_q ω).baseProj ∈ GoodRoofSet fbar Rbar ρ →
      |G n ω - birkhoffSum fbar Φbar (YoungTower.returnCount fbar hR1 n (π_q ω))
          (π_q ω).baseProj| ≤
        C_err * (roofEnvelope fbar Rbar ρ (π_q ω).baseProj +
          roofEnvelope fbar Rbar ρ
            (fbar^[YoungTower.returnCount fbar hR1 n (π_q ω)] (π_q ω).baseProj)))
    (hae_S_Ω : ∀ᵐ ω ∂μ_Ω, (π_q ω).baseProj ∈ GoodRoofSet fbar Rbar ρ)
    {t : ℝ} (ht_t₁ : t ∈ Set.Ioo (-t₁) t₁)
    (hΛ_lt_κ : |Λ t| < min (α / 16) (δ₀ / 16))
    (ht_Cerr : |t| * C_err ≤ min (α / 16) (δ₀ / 16))
    (hG_int_pos : ∀ n : ℕ,
      Integrable (fun ω ↦ Real.exp (t * G n ω)) μ_Ω ∧
        0 < ∫ ω, Real.exp (t * G n ω) ∂μ_Ω)
    {ε_in : ℝ} (hε_in : 0 < ε_in) :
    ∀ᶠ n : ℕ in atTop,
      (n : ℝ)⁻¹ * Real.log (∫ ω, Real.exp (t * G n ω) ∂μ_Ω) < Λ t + ε_in := by
  classical
  have : IsProbabilityMeasure νbar := h.isProbabilityMeasure_inv
  let S := GoodRoofSet fbar Rbar ρ
  let V := roofEnvelope fbar Rbar ρ
  have hSm : MeasurableSet S := measurableSet_goodRoofSet h.measurable_f hRm ρ
  have hVm : Measurable V := measurable_roofEnvelope h.measurable_f hRm ρ
  have hR_pos : 0 < ∫ y, (Rbar y : ℝ) ∂νbar :=
    lt_of_lt_of_le zero_lt_one <| (by simp : (1 : ℝ) = ∫ _y, (1 : ℝ) ∂νbar).trans_le
      (integral_mono (integrable_const 1) hInt fun y ↦ by exact_mod_cast hR1 y)
  have ht_dom_half : |t| * C₀ ≤ α * (1 - ρ) / 2 := by
    linarith [(hdom_mid t ht_t₁).1, mul_pos hα0 (sub_pos.mpr hρ1)]
  set κ_sm : ℝ := min (α / 16) (δ₀ / 16)
  have hκ_pos : 0 < κ_sm := by positivity
  set ε : ℝ := min (ε_in / 2) κ_sm
  have hε_pos : 0 < ε := lt_min (half_pos hε_in) hκ_pos
  set c_t : ℝ := |t| * C_err + |Λ t + ε|
  set c'_t : ℝ := c_t + κ_sm
  have hc'_le_4κ : c'_t ≤ 4 * κ_sm := by
    have h1 : |Λ t + ε| ≤ |Λ t| + ε := (abs_add_le _ _).trans_eq (by rw [abs_of_pos hε_pos])
    have h2 : ε ≤ κ_sm := min_le_right _ _
    dsimp only [c'_t, c_t]; linarith
  have hc'_α : c'_t ≤ α / 4 := hc'_le_4κ.trans (by
    have : κ_sm ≤ α / 16 := min_le_left _ _; linarith)
  have hc'_δ : c'_t ≤ δ₀ / 4 := hc'_le_4κ.trans (by
    have : κ_sm ≤ δ₀ / 16 := min_le_right _ _; linarith)
  have hc_α : c_t ≤ α / 4 := by dsimp only [c'_t] at hc'_α; linarith
  have hc'_nn : 0 ≤ c'_t := by dsimp only [c'_t, c_t]; positivity
  have hc'_pos1 : 0 < c'_t + 1 := by linarith
  obtain ⟨i₀, hi₀⟩ := exists_pow_lt_of_lt_one (div_pos (half_pos hε_pos) hc'_pos1) hρ1
  have hi₀_small : c'_t * ρ ^ i₀ ≤ ε / 2 := by
    calc c'_t * ρ ^ i₀ ≤ (c'_t + 1) * ρ ^ i₀ :=
          mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hρ0.le i₀)
      _ ≤ (c'_t + 1) * ((ε / 2) / (c'_t + 1)) :=
          mul_le_mul_of_nonneg_left hi₀.le hc'_pos1.le
      _ = ε / 2 := mul_div_cancel₀ _ hc'_pos1.ne'
  let s_head : ℝ := Λ t - δ₀ / 2
  let s_tail : ℝ := Λ t + ε / 2
  have hp_head : |t| * C₀ - s_head ≤ δ₀ := by
    dsimp only [s_head]; linarith [(hdom_mid t ht_t₁).2]
  have hp_tail : |t| * C₀ - s_tail ≤ δ₀ := by
    dsimp only [s_tail]; linarith [(hdom_mid t ht_t₁).2]
  let L_head := h.tiltedFamily hRj_eq hρ0 hα0 hγ0 hγ1 Φbar (t, s_head)
  let L_tail := h.tiltedFamily hRj_eq hρ0 hα0 hγ0 hγ1 Φbar (t, s_tail)
  have hV_nn : ∀ x : S, 0 ≤ α * V x.1 := fun _ ↦ mul_nonneg hα0.le (roofEnvelope_nonneg _ _ _ _)
  let e1 : WeightedHolder S V α γ := WeightedHolder.one hV_nn
  obtain ⟨C_up, r_up, hC_up, hr_up0, hr_up1, htail_pow⟩ :=
    h_sup t ht_t₁ (ε / 2) (half_pos hε_pos)
  set B_head : ℝ := (‖L_head‖ + 1) ^ i₀ * (‖e1‖ + 1)
  have hB_head_pos : 0 < B_head := by positivity
  have hnorm_head : ∀ m₁ ≤ i₀, ‖(L_head ^ m₁) e1‖ ≤ B_head := fun m₁ hm₁ ↦ by
    have hpow_le : ∀ n : ℕ, ‖L_head ^ n‖ ≤ (‖L_head‖ + 1) ^ n := fun n ↦ by
      induction n with
      | zero =>
        rw [pow_zero]
        exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
      | succ k ih =>
        rw [pow_succ, pow_succ]
        exact (norm_mul_le _ _).trans (mul_le_mul ih (by linarith) (norm_nonneg _)
          (pow_nonneg (by positivity) k))
    calc ‖(L_head ^ m₁) e1‖ ≤ ‖L_head ^ m₁‖ * ‖e1‖ := (L_head ^ m₁).le_opNorm e1
      _ ≤ (‖L_head‖ + 1) ^ m₁ * (‖e1‖ + 1) :=
          mul_le_mul (hpow_le m₁) (by linarith) (norm_nonneg e1) (by positivity)
      _ ≤ B_head :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by linarith [norm_nonneg L_head]) hm₁) (by positivity)
  set I2 : ℝ := ∫ z, Real.exp (2 * α * V z) ∂νbar
  have hI2_nn : 0 ≤ I2 := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  set K_term : ℝ := (∫ y, (Rbar y : ℝ) ∂νbar)⁻¹ * κ_sm⁻¹ * C_up * B_head * (I2 + 1)
  have hK_term_pos : 0 < K_term := by positivity
  set C_tot_up : ℝ := K_term * ((i₀ : ℝ) + (1 - r_up)⁻¹) + 1
  have hC_tot_pos : 0 < C_tot_up := by have := sub_pos.mpr hr_up1; positivity
  have hMGF_ub : ∀ n : ℕ,
      ∫ ω, Real.exp (t * G n ω - (Λ t + ε) * (n : ℝ)) ∂μ_Ω ≤ C_tot_up := fun n ↦ by
    let W_q : YoungTower Rbar → ℝ≥0∞ := fun q ↦
      if q.baseProj ∈ S then
        ENNReal.ofReal (Real.exp
          (t * birkhoffSum fbar Φbar (YoungTower.returnCount fbar hR1 n q) q.baseProj -
            (Λ t + ε) * (∑ i ∈ Finset.range (YoungTower.returnCount fbar hR1 n q),
              (Rbar (fbar^[i] q.baseProj) : ℝ)) +
            c_t * V q.baseProj +
            c_t * V (fbar^[YoungTower.returnCount fbar hR1 n q] q.baseProj)))
      else 0
    let H_k : ℕ → Q → ℝ≥0∞ := fun k y ↦
      if y ∈ S then
        ENNReal.ofReal (Real.exp
          (t * birkhoffSum fbar Φbar k y -
            (Λ t + ε) * (∑ i ∈ Finset.range k, (Rbar (fbar^[i] y) : ℝ)) +
            c_t * V y + c_t * V (fbar^[k] y)))
      else 0
    have hHk_m : ∀ k : ℕ, Measurable (H_k k) := fun k ↦ by
      have hb_m : Measurable (birkhoffSum fbar Φbar k) := by
        unfold birkhoffSum
        exact Finset.measurable_sum _ fun i _ ↦ hΦm.comp (h.measurable_f.iterate i)
      have hs_m : Measurable (fun y : Q ↦ ∑ i ∈ Finset.range k, (Rbar (fbar^[i] y) : ℝ)) :=
        Finset.measurable_sum _ fun i _ ↦
          measurable_from_top.comp (hRm.comp (h.measurable_f.iterate i))
      refine Measurable.ite hSm ?_ measurable_const
      exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        ((((hb_m.const_mul t).sub (hs_m.const_mul (Λ t + ε))).add (hVm.const_mul c_t)).add
          ((hVm.comp (h.measurable_f.iterate k)).const_mul c_t)))
    have hWq_le_sum : ∀ q : YoungTower Rbar,
        W_q q ≤ ∑ k ∈ Finset.range (n + 1), H_k k q.baseProj := fun q ↦ by
      have hk_mem : YoungTower.returnCount fbar hR1 n q ∈ Finset.range (n + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (YoungTower.returnCount_le fbar hR1 n q))
      exact Finset.single_le_sum (f := fun k ↦ H_k k q.baseProj)
        (fun _ _ ↦ zero_le) hk_mem
    have hω_le : ∀ᵐ ω ∂μ_Ω,
        ENNReal.ofReal (Real.exp (t * G n ω - (Λ t + ε) * (n : ℝ))) ≤
          ∑ k ∈ Finset.range (n + 1), H_k k (π_q ω).baseProj := by
      filter_upwards [hae_S_Ω] with ω hωS
      refine le_trans ?_ (hWq_le_sum (π_q ω))
      change (π_q ω).baseProj ∈ S at hωS
      dsimp only [W_q]
      simp only [hωS, ↓reduceIte]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      set q := π_q ω
      set k := YoungTower.returnCount fbar hR1 n q
      have hex_ω := hexcur n ω hωS
      have ht_diff : t * G n ω ≤
          t * birkhoffSum fbar Φbar k q.baseProj +
            |t| * C_err * (V q.baseProj + V (fbar^[k] q.baseProj)) := by
        have h1 : t * (G n ω - birkhoffSum fbar Φbar k q.baseProj) ≤
            |t| * |G n ω - birkhoffSum fbar Φbar k q.baseProj| :=
          (le_abs_self _).trans_eq (abs_mul _ _)
        have h2 := mul_le_mul_of_nonneg_left hex_ω (abs_nonneg t)
        linarith
      have htime := excursion_time_eq fbar hR1 n q
      have hbp_end : ((YoungTower.map fbar hR1)^[n] q).baseProj = fbar^[k] q.baseProj :=
        YoungTower.baseProj_map_iterate fbar hR1 n q
      have hlv0 : (q.level : ℝ) ≤ V q.baseProj :=
        (Nat.cast_le.mpr q.level_lt.le).trans (natCast_le_roofEnvelope hρ0 hωS)
      have hlv_n : (((YoungTower.map fbar hR1)^[n] q).level : ℝ) ≤ V (fbar^[k] q.baseProj) :=
        (Nat.cast_le.mpr (hbp_end ▸ ((YoungTower.map fbar hR1)^[n] q).level_lt.le)).trans
          (natCast_le_roofEnvelope hρ0 (iterate_mem_goodRoofSet hρ0 hωS k))
      have hsum_diff : |((∑ i ∈ Finset.range k, (Rbar (fbar^[i] q.baseProj) : ℝ)) - (n : ℝ))| ≤
          V q.baseProj + V (fbar^[k] q.baseProj) := by
        have hcast : (n : ℝ) + (q.level : ℝ) =
            (∑ i ∈ Finset.range k, (Rbar (fbar^[i] q.baseProj) : ℝ)) +
              (((YoungTower.map fbar hR1)^[n] q).level : ℝ) := by
          exact_mod_cast htime
        rw [abs_le]
        have hnn0 : (0 : ℝ) ≤ V q.baseProj := roofEnvelope_nonneg _ _ _ _
        have hnn1 : (0 : ℝ) ≤ V (fbar^[k] q.baseProj) := roofEnvelope_nonneg _ _ _ _
        have hl0_nn : (0 : ℝ) ≤ (q.level : ℝ) := Nat.cast_nonneg _
        have hln_nn : (0 : ℝ) ≤ (((YoungTower.map fbar hR1)^[n] q).level : ℝ) :=
          Nat.cast_nonneg _
        exact ⟨by linarith, by linarith⟩
      have hs_diff : -(Λ t + ε) * (n : ℝ) ≤
          -(Λ t + ε) * (∑ i ∈ Finset.range k, (Rbar (fbar^[i] q.baseProj) : ℝ)) +
            |Λ t + ε| * (V q.baseProj + V (fbar^[k] q.baseProj)) := by
        have h1 : (Λ t + ε) *
            ((∑ i ∈ Finset.range k, (Rbar (fbar^[i] q.baseProj) : ℝ)) - (n : ℝ)) ≤
            |Λ t + ε| *
              |((∑ i ∈ Finset.range k, (Rbar (fbar^[i] q.baseProj) : ℝ)) - (n : ℝ))| :=
          (le_abs_self _).trans_eq (abs_mul _ _)
        have h2 := mul_le_mul_of_nonneg_left hsum_diff (abs_nonneg (Λ t + ε))
        linarith
      dsimp only [c_t]; linarith
    have hk_bound : ∀ k : ℕ,
        ∫⁻ q : YoungTower Rbar, H_k k q.baseProj ∂(YoungTower.measure νbar Rbar) ≤
          ENNReal.ofReal (K_term * r_up ^ (k - i₀)) := fun k ↦ by
      rw [YoungTower.measure_def, lintegral_smul_measure, smul_eq_mul,
        lintegral_rawMeasure_comp_baseProj hRm (hHk_m k),
        lintegral_roof_eq_ofReal_excur hInt, ← ENNReal.ofReal_inv_of_pos hR_pos]
      set m₁ : ℕ := min k i₀
      set m₂ : ℕ := k - m₁
      have hk_split : m₁ + m₂ = k := Nat.add_sub_of_le (min_le_left k i₀)
      have hm₁_le : m₁ ≤ i₀ := min_le_right k i₀
      have hm₂_eq : m₂ = k - i₀ := by omega
      let G_end : Q → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (Real.exp (α * V z))
      have hGe_m : Measurable G_end :=
        ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hVm.const_mul α))
      have hpt_y : ∀ y : Q, (Rbar y : ℝ≥0∞) * H_k k y ≤
          ENNReal.ofReal κ_sm⁻¹ *
            (ENNReal.ofReal
              (Real.exp (t * birkhoffSum fbar Φbar m₁ y -
                s_head * (∑ i ∈ Finset.range m₁, (Rbar (fbar^[i] y) : ℝ))) * e1.extZero y) *
              (ENNReal.ofReal
                (Real.exp (t * birkhoffSum fbar Φbar m₂ (fbar^[m₁] y) -
                  s_tail * (∑ i ∈ Finset.range m₂, (Rbar (fbar^[i] (fbar^[m₁] y)) : ℝ)))) *
                G_end (fbar^[m₂] (fbar^[m₁] y)))) := fun y ↦ by
        by_cases hy : y ∈ S
        · dsimp only [H_k, G_end]
          simp only [hy, ↓reduceIte]
          rw [e1.extZero_of_mem hy, WeightedHolder.one_apply, mul_one,
            ← Function.iterate_add_apply, Nat.add_comm m₂ m₁, hk_split,
            ← ENNReal.ofReal_natCast (Rbar y),
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ← ENNReal.ofReal_mul (Real.exp_pos _).le,
            ← ENNReal.ofReal_mul (Real.exp_pos _).le,
            ← ENNReal.ofReal_mul (inv_nonneg.mpr hκ_pos.le)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hR_exp : (Rbar y : ℝ) ≤ κ_sm⁻¹ * Real.exp (κ_sm * V y) := by
            have h1 : κ_sm * (Rbar y : ℝ) ≤ Real.exp (κ_sm * V y) :=
              (mul_le_mul_of_nonneg_left (natCast_le_roofEnvelope hρ0 hy) hκ_pos.le).trans
                ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
            exact (le_inv_mul_iff₀ hκ_pos).mpr h1
          rw [show κ_sm⁻¹ *
              (Real.exp (t * birkhoffSum fbar Φbar m₁ y -
                  s_head * (∑ i ∈ Finset.range m₁, (Rbar (fbar^[i] y) : ℝ))) *
                (Real.exp (t * birkhoffSum fbar Φbar m₂ (fbar^[m₁] y) -
                    s_tail * (∑ i ∈ Finset.range m₂, (Rbar (fbar^[i] (fbar^[m₁] y)) : ℝ))) *
                  Real.exp (α * V (fbar^[k] y)))) =
            κ_sm⁻¹ * Real.exp
              ((t * birkhoffSum fbar Φbar m₁ y + t * birkhoffSum fbar Φbar m₂ (fbar^[m₁] y)) -
                (s_head * (∑ i ∈ Finset.range m₁, (Rbar (fbar^[i] y) : ℝ)) +
                  s_tail * (∑ i ∈ Finset.range m₂, (Rbar (fbar^[i] (fbar^[m₁] y)) : ℝ))) +
                α * V (fbar^[k] y)) by
            rw [← Real.exp_add, ← Real.exp_add]; ring_nf]
          refine (mul_le_mul_of_nonneg_right hR_exp (Real.exp_pos _).le).trans ?_
          rw [mul_assoc, ← Real.exp_add]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (inv_nonneg.mpr hκ_pos.le)
          have hbs_split : birkhoffSum fbar Φbar k y =
              birkhoffSum fbar Φbar m₁ y + birkhoffSum fbar Φbar m₂ (fbar^[m₁] y) := by
            rw [← hk_split, birkhoffSum_add_eq_aux]
          have hV_decomp : c'_t * V y =
              c'_t * ((∑ i ∈ Finset.range k, (Rbar (fbar^[i] y) : ℝ) * ρ ^ i) +
                ρ ^ k * V (fbar^[k] y)) :=
            congrArg (c'_t * ·) (roofEnvelope_eq_sum_add_pow_mul hρ0 hy k)
          rw [mul_add, Finset.mul_sum] at hV_decomp
          have hsum_R_split :
              ∑ i ∈ Finset.range k,
                (-(Λ t + ε) * (Rbar (fbar^[i] y) : ℝ) +
                  c'_t * ((Rbar (fbar^[i] y) : ℝ) * ρ ^ i)) ≤
              -(s_head * (∑ i ∈ Finset.range m₁, (Rbar (fbar^[i] y) : ℝ)) +
                s_tail * (∑ i ∈ Finset.range m₂, (Rbar (fbar^[i] (fbar^[m₁] y)) : ℝ))) := by
            rw [← hk_split, Finset.sum_range_add, Finset.mul_sum, Finset.mul_sum,
              show -(∑ i ∈ Finset.range m₁, s_head * (Rbar (fbar^[i] y) : ℝ) +
                  ∑ i ∈ Finset.range m₂, s_tail * (Rbar (fbar^[i] (fbar^[m₁] y)) : ℝ)) =
                (∑ i ∈ Finset.range m₁, -(s_head * (Rbar (fbar^[i] y) : ℝ))) +
                  (∑ i ∈ Finset.range m₂, -(s_tail * (Rbar (fbar^[i] (fbar^[m₁] y)) : ℝ))) by
                rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib]; ring]
            refine add_le_add (Finset.sum_le_sum fun i _ ↦ ?_) (Finset.sum_le_sum fun j hj ↦ ?_)
            · have hpow1 : ρ ^ i ≤ 1 := pow_le_one₀ hρ0.le hρ1.le
              have hcoef : -(Λ t + ε) + c'_t * ρ ^ i ≤ -s_head := by
                dsimp only [s_head]
                have : c'_t * ρ ^ i ≤ c'_t := mul_le_of_le_one_right hc'_nn hpow1
                linarith [hc'_δ, hε_pos]
              exact (by ring : _ = (-(Λ t + ε) + c'_t * ρ ^ i) *
                (Rbar (fbar^[i] y) : ℝ)).trans_le
                ((mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg _)).trans_eq (by ring))
            · have hj_lt : j < m₂ := Finset.mem_range.mp hj
              have hij : i₀ ≤ m₁ + j := by
                rcases le_total k i₀ with hki | hik
                · have : m₂ = 0 := by dsimp only [m₂, m₁]; omega
                  omega
                · have : m₁ = i₀ := min_eq_right hik; omega
              have hpow_i₀ : c'_t * ρ ^ (m₁ + j) ≤ ε / 2 :=
                (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ0.le hρ1.le hij) hc'_nn).trans
                  hi₀_small
              have hcoef : -(Λ t + ε) + c'_t * ρ ^ (m₁ + j) ≤ -s_tail := by
                dsimp only [s_tail]; linarith
              have hit : fbar^[m₁ + j] y = fbar^[j] (fbar^[m₁] y) := by
                rw [Nat.add_comm m₁ j, Function.iterate_add_apply]
              rw [hit]
              calc -(Λ t + ε) * (Rbar (fbar^[j] (fbar^[m₁] y)) : ℝ) +
                    c'_t * ((Rbar (fbar^[j] (fbar^[m₁] y)) : ℝ) * ρ ^ (m₁ + j))
                _ = (-(Λ t + ε) + c'_t * ρ ^ (m₁ + j)) *
                      (Rbar (fbar^[j] (fbar^[m₁] y)) : ℝ) := by ring
                _ ≤ (-s_tail) * (Rbar (fbar^[j] (fbar^[m₁] y)) : ℝ) :=
                      mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg _)
                _ = -(s_tail * (Rbar (fbar^[j] (fbar^[m₁] y)) : ℝ)) := by ring
          have hend_le : (c'_t * ρ ^ k + c_t) * V (fbar^[k] y) ≤ α * V (fbar^[k] y) := by
            have hpow1 : ρ ^ k ≤ 1 := pow_le_one₀ hρ0.le hρ1.le
            have hc'k : c'_t * ρ ^ k ≤ α / 4 :=
              (mul_le_of_le_one_right hc'_nn hpow1).trans hc'_α
            exact mul_le_mul_of_nonneg_right (by linarith [hc_α]) (roofEnvelope_nonneg _ _ _ _)
          have hlin_comb : κ_sm * V y +
              (t * birkhoffSum fbar Φbar k y -
                (Λ t + ε) * (∑ i ∈ Finset.range k, (Rbar (fbar^[i] y) : ℝ)) +
                c_t * V y + c_t * V (fbar^[k] y)) =
              t * birkhoffSum fbar Φbar k y +
                (∑ i ∈ Finset.range k,
                  (-(Λ t + ε) * (Rbar (fbar^[i] y) : ℝ) +
                    c'_t * ((Rbar (fbar^[i] y) : ℝ) * ρ ^ i))) +
                (c'_t * ρ ^ k + c_t) * V (fbar^[k] y) := by
            have hc'_eq : κ_sm * V y + c_t * V y = c'_t * V y := by dsimp only [c'_t]; ring
            have hsum_eq : -(Λ t + ε) * (∑ i ∈ Finset.range k, (Rbar (fbar^[i] y) : ℝ)) +
                ∑ i ∈ Finset.range k, c'_t * ((Rbar (fbar^[i] y) : ℝ) * ρ ^ i) =
                ∑ i ∈ Finset.range k,
                  (-(Λ t + ε) * (Rbar (fbar^[i] y) : ℝ) +
                    c'_t * ((Rbar (fbar^[i] y) : ℝ) * ρ ^ i)) := by
              rw [Finset.sum_add_distrib, Finset.mul_sum]
            linarith [hV_decomp, hc'_eq, hsum_eq]
          rw [hlin_comb, hbs_split]
          linarith [hsum_R_split, hend_le]
        · dsimp only [H_k]; simp only [hy, ↓reduceIte, mul_zero]; exact zero_le
      let G_m₂ : Q → ℝ≥0∞ := fun w ↦
        ENNReal.ofReal (Real.exp (t * birkhoffSum fbar Φbar m₂ w -
          s_tail * (∑ i ∈ Finset.range m₂, (Rbar (fbar^[i] w) : ℝ)))) * G_end (fbar^[m₂] w)
      have hGm₂_m : Measurable G_m₂ := by
        have hb_m : Measurable (birkhoffSum fbar Φbar m₂) := by
          unfold birkhoffSum
          exact Finset.measurable_sum _ fun i _ ↦ hΦm.comp (h.measurable_f.iterate i)
        have hs_m : Measurable (fun w : Q ↦ ∑ i ∈ Finset.range m₂, (Rbar (fbar^[i] w) : ℝ)) :=
          Finset.measurable_sum _ fun i _ ↦
            measurable_from_top.comp (hRm.comp (h.measurable_f.iterate i))
        exact (ENNReal.measurable_ofReal.comp
          (Real.measurable_exp.comp ((hb_m.const_mul t).sub (hs_m.const_mul s_tail)))).mul
          (hGe_m.comp (h.measurable_f.iterate m₂))
      rcases h.lintegral_tiltedFamily_pow hRm hInt hRj1 hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hδ₀ hSum_high
        hΦm hΦ (p := (t, s_head)) ht_dom_half hp_head m₁ e1 (fun _ ↦ zero_le_one) hGm₂_m with
        ⟨hu₁_nn, hstep₁⟩
      rcases h.lintegral_tiltedFamily_pow hRm hInt hRj1 hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hδ₀ hSum_high
        hΦm hΦ (p := (t, s_tail)) ht_dom_half hp_tail m₂ ((L_head ^ m₁) e1) hu₁_nn hGe_m with
        ⟨_, hstep₂⟩
      have hmid_eq : ∫⁻ z : Q, ENNReal.ofReal (((L_head ^ m₁) e1).extZero z) * G_m₂ z ∂νbar =
          ∫⁻ z : Q, ENNReal.ofReal
            (Real.exp (t * birkhoffSum fbar Φbar m₂ z -
              s_tail * (∑ i ∈ Finset.range m₂, (Rbar (fbar^[i] z) : ℝ))) *
              ((L_head ^ m₁) e1).extZero z) * G_end (fbar^[m₂] z) ∂νbar := by
        refine lintegral_congr fun z ↦ ?_
        dsimp only [G_m₂]
        have hnn : 0 ≤ ((L_head ^ m₁) e1).extZero z := by
          by_cases hz : z ∈ S
          · rw [((L_head ^ m₁) e1).extZero_of_mem hz]; exact hu₁_nn ⟨z, hz⟩
          · rw [((L_head ^ m₁) e1).extZero_of_notMem hz]
        rw [← mul_assoc, ← ENNReal.ofReal_mul hnn, mul_comm (((L_head ^ m₁) e1).extZero z)]
      have hend_int : ∫⁻ z : Q,
            ENNReal.ofReal (((L_tail ^ m₂) ((L_head ^ m₁) e1)).extZero z) * G_end z ∂νbar ≤
          ENNReal.ofReal (C_up * B_head * r_up ^ m₂ * (I2 + 1)) := by
        have hpt_end : ∀ z : Q,
            ENNReal.ofReal (((L_tail ^ m₂) ((L_head ^ m₁) e1)).extZero z) * G_end z ≤
              ENNReal.ofReal ((C_up * B_head * r_up ^ m₂) * Real.exp (2 * α * V z)) := fun z ↦ by
          by_cases hz : z ∈ S
          · dsimp only [G_end]
            rw [((L_tail ^ m₂) ((L_head ^ m₁) e1)).extZero_of_mem hz]
            have hnn_z := (htail_pow ((L_head ^ m₁) e1) hu₁_nn m₂ ⟨z, hz⟩).1
            have hub_z := (htail_pow ((L_head ^ m₁) e1) hu₁_nn m₂ ⟨z, hz⟩).2
            rw [← ENNReal.ofReal_mul hnn_z]
            refine ENNReal.ofReal_le_ofReal ?_
            calc (((L_tail ^ m₂) ((L_head ^ m₁) e1)) ⟨z, hz⟩) * Real.exp (α * V z)
              _ ≤ (C_up * ‖(L_head ^ m₁) e1‖ * r_up ^ m₂ * Real.exp (α * V z)) *
                    Real.exp (α * V z) :=
                mul_le_mul_of_nonneg_right hub_z (Real.exp_pos _).le
              _ ≤ (C_up * B_head * r_up ^ m₂ * Real.exp (α * V z)) * Real.exp (α * V z) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left (hnorm_head m₁ hm₁_le) hC_up.le)
                      (pow_nonneg hr_up0.le m₂))
                    (Real.exp_pos _).le)
                  (Real.exp_pos _).le
              _ = (C_up * B_head * r_up ^ m₂) * Real.exp (2 * α * V z) := by
                rw [mul_assoc, ← Real.exp_add, show α * V z + α * V z = 2 * α * V z by ring]
          · rw [((L_tail ^ m₂) ((L_head ^ m₁) e1)).extZero_of_notMem hz, ENNReal.ofReal_zero,
              zero_mul]
            exact zero_le
        calc _ ≤ ∫⁻ z : Q, ENNReal.ofReal
              ((C_up * B_head * r_up ^ m₂) * Real.exp (2 * α * V z)) ∂νbar :=
              lintegral_mono hpt_end
          _ = ENNReal.ofReal
              (∫ z : Q, (C_up * B_head * r_up ^ m₂) * Real.exp (2 * α * V z) ∂νbar) :=
              (ofReal_integral_eq_lintegral_ofReal (hInt_2w.const_mul _)
                (ae_of_all _ fun _ ↦ by positivity)).symm
          _ ≤ ENNReal.ofReal (C_up * B_head * r_up ^ m₂ * (I2 + 1)) := by
              rw [integral_const_mul]
              refine ENNReal.ofReal_le_ofReal ?_
              dsimp only [I2]
              exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hbase_le : ∫⁻ y : Q, (Rbar y : ℝ≥0∞) * H_k k y ∂νbar ≤
          ENNReal.ofReal κ_sm⁻¹ * ENNReal.ofReal (C_up * B_head * r_up ^ m₂ * (I2 + 1)) := by
        calc ∫⁻ y : Q, (Rbar y : ℝ≥0∞) * H_k k y ∂νbar
          _ ≤ ∫⁻ y : Q, ENNReal.ofReal κ_sm⁻¹ *
                (ENNReal.ofReal
                  (Real.exp (t * birkhoffSum fbar Φbar m₁ y -
                    s_head * (∑ i ∈ Finset.range m₁, (Rbar (fbar^[i] y) : ℝ))) * e1.extZero y) *
                  G_m₂ (fbar^[m₁] y)) ∂νbar := lintegral_mono hpt_y
          _ = ENNReal.ofReal κ_sm⁻¹ * ∫⁻ y : Q,
                ENNReal.ofReal
                  (Real.exp (t * birkhoffSum fbar Φbar m₁ y -
                    s_head * (∑ i ∈ Finset.range m₁, (Rbar (fbar^[i] y) : ℝ))) * e1.extZero y) *
                  G_m₂ (fbar^[m₁] y) ∂νbar := by
              rw [lintegral_const_mul]
              have hb_m : Measurable (birkhoffSum fbar Φbar m₁) := by
                unfold birkhoffSum
                exact Finset.measurable_sum _ fun i _ ↦ hΦm.comp (h.measurable_f.iterate i)
              have hs_m :
                  Measurable (fun y : Q ↦ ∑ i ∈ Finset.range m₁, (Rbar (fbar^[i] y) : ℝ)) :=
                Finset.measurable_sum _ fun i _ ↦
                  measurable_from_top.comp (hRm.comp (h.measurable_f.iterate i))
              exact (ENNReal.measurable_ofReal.comp
                ((Real.measurable_exp.comp ((hb_m.const_mul t).sub (hs_m.const_mul s_head))).mul
                  (e1.measurable_extZero hSm hVm hγ0))).mul
                (hGm₂_m.comp (h.measurable_f.iterate m₁))
          _ = ENNReal.ofReal κ_sm⁻¹ *
                ∫⁻ z : Q, ENNReal.ofReal (((L_tail ^ m₂) ((L_head ^ m₁) e1)).extZero z) *
                  G_end z ∂νbar := by
              rw [hstep₁, hmid_eq, hstep₂]
          _ ≤ _ := mul_le_mul_right hend_int _
      calc ENNReal.ofReal (∫ x, (Rbar x : ℝ) ∂νbar)⁻¹ *
            ∫⁻ y : Q, (Rbar y : ℝ≥0∞) * H_k k y ∂νbar
        _ ≤ ENNReal.ofReal (∫ x, (Rbar x : ℝ) ∂νbar)⁻¹ *
              (ENNReal.ofReal κ_sm⁻¹ * ENNReal.ofReal (C_up * B_head * r_up ^ m₂ * (I2 + 1))) :=
            mul_le_mul_right hbase_le _
        _ = ENNReal.ofReal (K_term * r_up ^ (k - i₀)) := by
            rw [hm₂_eq, ← ENNReal.ofReal_mul (inv_nonneg.mpr hκ_pos.le),
              ← ENNReal.ofReal_mul (inv_nonneg.mpr hR_pos.le)]
            congr 1; dsimp only [K_term]; ring
    have hlin_tot : ∫⁻ ω, ENNReal.ofReal (Real.exp (t * G n ω - (Λ t + ε) * (n : ℝ))) ∂μ_Ω ≤
        ENNReal.ofReal C_tot_up := by
      calc ∫⁻ ω, ENNReal.ofReal (Real.exp (t * G n ω - (Λ t + ε) * (n : ℝ))) ∂μ_Ω
        _ ≤ ∫⁻ ω, ∑ k ∈ Finset.range (n + 1), H_k k (π_q ω).baseProj ∂μ_Ω :=
            lintegral_mono_ae hω_le
        _ = ∑ k ∈ Finset.range (n + 1), ∫⁻ ω, H_k k (π_q ω).baseProj ∂μ_Ω :=
            lintegral_finset_sum_aux _ _ _ fun k _ ↦
              (hHk_m k).comp (YoungTower.measurable_baseProj.comp hmp_q.measurable)
        _ = ∑ k ∈ Finset.range (n + 1),
              ∫⁻ q : YoungTower Rbar, H_k k q.baseProj ∂(YoungTower.measure νbar Rbar) :=
            Finset.sum_congr rfl fun k _ ↦
              hmp_q.lintegral_comp ((hHk_m k).comp YoungTower.measurable_baseProj)
        _ ≤ ∑ k ∈ Finset.range (n + 1), ENNReal.ofReal (K_term * r_up ^ (k - i₀)) :=
            Finset.sum_le_sum fun k _ ↦ hk_bound k
        _ = ENNReal.ofReal (∑ k ∈ Finset.range (n + 1), K_term * r_up ^ (k - i₀)) :=
            (ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by positivity).symm
        _ ≤ ENNReal.ofReal C_tot_up := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [← Finset.mul_sum]
            have hsum_r : ∑ k ∈ Finset.range (n + 1), r_up ^ (k - i₀) ≤
                (i₀ : ℝ) + (1 - r_up)⁻¹ := by
              have hsplit_sum : ∑ k ∈ Finset.range (n + 1), r_up ^ (k - i₀) ≤
                  ∑ k ∈ Finset.range (i₀ + (n + 1)), r_up ^ (k - i₀) :=
                Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.range_mono (Nat.le_add_left _ _)) fun _ _ _ ↦ pow_nonneg hr_up0.le _
              have hrhs_add := Finset.sum_range_add (fun k ↦ r_up ^ (k - i₀)) i₀ (n + 1)
              rw [hrhs_add] at hsplit_sum
              have h1 : ∑ x ∈ Finset.range i₀, r_up ^ (x - i₀) = (i₀ : ℝ) := by
                rw [Finset.sum_congr rfl (g := fun _ ↦ (1 : ℝ)) fun x hx ↦ by
                  rw [Nat.sub_eq_zero_of_le (Finset.mem_range.mp hx).le, pow_zero]]
                simp
              have h2 : ∑ x ∈ Finset.range (n + 1), r_up ^ (i₀ + x - i₀) ≤ (1 - r_up)⁻¹ := by
                have heq_s : ∑ x ∈ Finset.range (n + 1), r_up ^ (i₀ + x - i₀) =
                    ∑ x ∈ Finset.range (n + 1), r_up ^ x :=
                  Finset.sum_congr rfl fun x _ ↦ by rw [Nat.add_sub_cancel_left]
                rw [heq_s]
                exact sum_le_hasSum (Finset.range (n + 1)) (fun _ _ ↦ pow_nonneg hr_up0.le _)
                  (hasSum_geometric_of_lt_one hr_up0.le hr_up1)
              linarith
            dsimp only [C_tot_up]
            nlinarith [mul_le_mul_of_nonneg_left hsum_r hK_term_pos.le]
    have hint_shift : Integrable (fun ω ↦ Real.exp (t * G n ω - (Λ t + ε) * (n : ℝ))) μ_Ω := by
      have heq : (fun ω ↦ Real.exp (t * G n ω - (Λ t + ε) * (n : ℝ))) =
          fun ω ↦ Real.exp (-(Λ t + ε) * (n : ℝ)) * Real.exp (t * G n ω) :=
        funext fun ω ↦ by rw [← Real.exp_add]; congr 1; ring
      rw [heq]; exact (hG_int_pos n).1.const_mul _
    have hofr := ofReal_integral_eq_lintegral_ofReal hint_shift
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hofr.trans_le hlin_tot)
    rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ (Real.exp_pos _).le),
      ENNReal.toReal_ofReal hC_tot_pos.le] at hto
  have htend_c : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log C_tot_up) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const
      (Real.log C_tot_up)
  filter_upwards [htend_c.eventually (gt_mem_nhds (half_pos hε_in)), eventually_ge_atTop 1]
    with n hnc hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hfactor : Real.exp (-(Λ t + ε) * (n : ℝ)) * ∫ ω, Real.exp (t * G n ω) ∂μ_Ω =
      ∫ ω, Real.exp (t * G n ω - (Λ t + ε) * (n : ℝ)) ∂μ_Ω := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by dsimp only; rw [← Real.exp_add]; congr 1; ring)
  have hm1 : ∫ ω, Real.exp (t * G n ω) ∂μ_Ω ≤
      C_tot_up * Real.exp ((Λ t + ε) * (n : ℝ)) := by
    have hm := mul_le_mul_of_nonneg_right (hMGF_ub n) (Real.exp_pos ((Λ t + ε) * (n : ℝ))).le
    rw [← hfactor, mul_right_comm, ← Real.exp_add,
      show -(Λ t + ε) * (n : ℝ) + (Λ t + ε) * (n : ℝ) = 0 by ring,
      Real.exp_zero, one_mul] at hm
    exact hm
  have hlog_le := Real.log_le_log (hG_int_pos n).2 hm1
  rw [Real.log_mul hC_tot_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog_le
  have hdiv := mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr hn_pos.le)
  rw [mul_add, ← mul_assoc, mul_comm (n : ℝ)⁻¹ (Λ t + ε), mul_assoc,
    inv_mul_cancel₀ hn_pos.ne', mul_one] at hdiv
  have hε_le : ε ≤ ε_in / 2 := min_le_left _ _
  linarith only [hdiv, hnc, hε_le, hε_in]

private lemma eventually_cgf_lower_bound_aux (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} (hRm : Measurable Rbar) (hR1 : ∀ y, 1 ≤ Rbar y)
    (hInt : Integrable (fun y ↦ (Rbar y : ℝ)) νbar)
    {Rj : J → ℕ} (hRj1 : ∀ j, 1 ≤ Rj j) (hRj_gcd : ∀ d : ℕ, (∀ j, d ∣ Rj j) → d = 1)
    (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j)
    {ρ α γ C₀ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hα0 : 0 < α) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hInt_w : Integrable (fun x : Q ↦ Real.exp (α * roofEnvelope fbar Rbar ρ x)) νbar)
    (hInt_2w : Integrable (fun x : Q ↦ Real.exp (2 * α * roofEnvelope fbar Rbar ρ x)) νbar)
    {Φbar : Q → ℝ} (hΦm : Measurable Φbar) (hΦ : h.IsSinaiBowenObs Rbar Rj ρ γ C₀ Φbar)
    {t₁ ε_sub : ℝ} (hε_sub : 0 < ε_sub) {Λ : ℝ → ℝ}
    (h_sub : ∀ t ∈ Set.Ioo (-t₁) t₁, ∀ ε : ℝ, 0 < ε → ε ≤ ε_sub →
      let S := GoodRoofSet fbar Rbar ρ
      let V := roofEnvelope fbar Rbar ρ
      let ℓ0 := WeightedHolder.intCLM (measurableSet_goodRoofSet h.measurable_f hRm ρ)
        (measurable_roofEnvelope h.measurable_f hRm ρ) hγ0 hInt_w
      ∃ (u_sub : WeightedHolder S V α γ) (m₀ : ℕ) (K_v : ℝ) (F₀ : Finset J),
        1 ≤ m₀ ∧ 0 < K_v ∧
        (∀ F : Finset J, F₀ ⊆ F → ∀ k : ℕ,
          (2 : ℝ) ^ k ≤ ℓ0 ((h.tiltedFinCLM hRj_eq hρ0 hα0 hγ0 hγ1 Φbar
            F (t, Λ t - ε) ^ (k * m₀)) u_sub) ∧
          ‖(h.tiltedFinCLM hRj_eq hρ0 hα0 hγ0 hγ1 Φbar
            F (t, Λ t - ε) ^ (k * m₀)) u_sub‖ ≤
            K_v * ℓ0 ((h.tiltedFinCLM hRj_eq hρ0 hα0 hγ0 hγ1 Φbar
              F (t, Λ t - ε) ^ (k * m₀)) u_sub)))
    {Ω : Type*} [MeasurableSpace Ω] {μ_Ω : Measure Ω}
    {π_q : Ω → YoungTower Rbar} (hmp_q : MeasurePreserving π_q μ_Ω (YoungTower.measure νbar Rbar))
    {G : ℕ → Ω → ℝ} {C_err : ℝ} (hCerr : 0 ≤ C_err)
    (hexcur : ∀ (n : ℕ) (ω : Ω), (π_q ω).baseProj ∈ GoodRoofSet fbar Rbar ρ →
      |G n ω - birkhoffSum fbar Φbar (YoungTower.returnCount fbar hR1 n (π_q ω))
          (π_q ω).baseProj| ≤
        C_err * (roofEnvelope fbar Rbar ρ (π_q ω).baseProj +
          roofEnvelope fbar Rbar ρ
            (fbar^[YoungTower.returnCount fbar hR1 n (π_q ω)] (π_q ω).baseProj)))
    (hae_S_Ω : ∀ᵐ ω ∂μ_Ω, (π_q ω).baseProj ∈ GoodRoofSet fbar Rbar ρ)
    {t : ℝ} (ht_t₁ : t ∈ Set.Ioo (-t₁) t₁) (ht_dom_half : |t| * C₀ ≤ α * (1 - ρ) / 2)
    (hG_int_pos : ∀ n : ℕ,
      Integrable (fun ω ↦ Real.exp (t * G n ω)) μ_Ω ∧
        0 < ∫ ω, Real.exp (t * G n ω) ∂μ_Ω)
    {ε_in : ℝ} (hε_in : 0 < ε_in) :
    ∀ᶠ n : ℕ in atTop,
      Λ t - ε_in < (n : ℝ)⁻¹ * Real.log (∫ ω, Real.exp (t * G n ω) ∂μ_Ω) := by
  classical
  have : IsProbabilityMeasure νbar := h.isProbabilityMeasure_inv
  let S := GoodRoofSet fbar Rbar ρ
  let V := roofEnvelope fbar Rbar ρ
  have hSm : MeasurableSet S := measurableSet_goodRoofSet h.measurable_f hRm ρ
  have hVm : Measurable V := measurable_roofEnvelope h.measurable_f hRm ρ
  have hSc : νbar Sᶜ = 0 :=
    measure_compl_goodRoofSet_eq_zero h.measurePreserving_inv hRm hInt hρ0 hρ1
  have hR_pos : 0 < ∫ y, (Rbar y : ℝ) ∂νbar :=
    lt_of_lt_of_le zero_lt_one <| (by simp : (1 : ℝ) = ∫ _y, (1 : ℝ) ∂νbar).trans_le
      (integral_mono (integrable_const 1) hInt fun y ↦ by exact_mod_cast hR1 y)
  set ε : ℝ := min (ε_in / 2) ε_sub
  have hε_pos : 0 < ε := lt_min (half_pos hε_in) hε_sub
  have hε_sub_le : ε ≤ ε_sub := min_le_right _ _
  let s_low : ℝ := Λ t - ε
  let ℓ0 := WeightedHolder.intCLM hSm hVm hγ0 hInt_w
  obtain ⟨u_sub, m₀, K_v, F₀, hm₀1, hKv_pos, hcone_F⟩ := h_sub t ht_t₁ ε hε_pos hε_sub_le
  obtain ⟨F_gcd, N_gcd, hFgcd_ne, hFgcd⟩ := exists_finset_threshold_of_gcd_one hRj1 hRj_gcd
  let F : Finset J := F₀ ∪ F_gcd
  have hF₀_sub : F₀ ⊆ F := Finset.subset_union_left
  have hFgcd_sub : F_gcd ⊆ F := Finset.subset_union_right
  have hF_ne : F.Nonempty := hFgcd_ne.mono hFgcd_sub
  set R_max : ℕ := F.sup Rj
  have hF_max : ∀ j ∈ F, Rj j ≤ R_max := fun j hj ↦ Finset.le_sup hj
  have hRmax1 : 1 ≤ R_max := by
    rcases hF_ne with ⟨j₀, hj₀⟩
    exact (hRj1 j₀).trans (hF_max j₀ hj₀)
  set I1 : ℝ := ∫ x, Real.exp (α * V x) ∂νbar
  set I2 : ℝ := ∫ x, Real.exp (2 * α * V x) ∂νbar
  have hI1_nn : 0 ≤ I1 := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have hI2_nn : 0 ≤ I2 := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have h1_sub_ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  set V_cut : ℝ :=
    max ((R_max : ℝ) / (1 - ρ))
      (Real.log (2 * (K_v + 1) * (I1 + I2 + 1) + 1) / α) + 1
  have hVcut_pos : 0 < V_cut := by
    have : 0 ≤ max ((R_max : ℝ) / (1 - ρ))
        (Real.log (2 * (K_v + 1) * (I1 + I2 + 1) + 1) / α) :=
      le_trans (by positivity) (le_max_left _ _)
    exact add_pos_of_nonneg_of_pos this zero_lt_one
  have hVcut_inv : (R_max : ℝ) + ρ * V_cut ≤ V_cut := by
    have h1 : (R_max : ℝ) / (1 - ρ) ≤ V_cut :=
      (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
    have h2 : (R_max : ℝ) ≤ V_cut * (1 - ρ) := (div_le_iff₀ h1_sub_ρ).mp h1
    linarith only [h2]
  have hexp_neg_Vcut :
      2 * (K_v + 1) * (I1 + I2 + 1) * Real.exp (-α * V_cut) ≤ 1 := by
    have h1 : Real.log (2 * (K_v + 1) * (I1 + I2 + 1) + 1) / α ≤ V_cut :=
      (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
    have h2 : Real.log (2 * (K_v + 1) * (I1 + I2 + 1) + 1) ≤ α * V_cut := by
      rw [mul_comm α V_cut]; exact (div_le_iff₀ hα0).mp h1
    have h3 : 2 * (K_v + 1) * (I1 + I2 + 1) + 1 ≤ Real.exp (α * V_cut) :=
      (Real.exp_log (by positivity)).symm.le.trans (Real.exp_le_exp.mpr h2)
    rw [show -α * V_cut = -(α * V_cut) by ring, Real.exp_neg]
    exact (mul_inv_le_iff₀ (Real.exp_pos _)).mpr (by linarith only [h3])
  let S_cut : Set Q := { z : Q | z ∈ S ∧ V z ≤ V_cut }
  have hScut_m : MeasurableSet S_cut := hSm.inter (measurableSet_le hVm measurable_const)
  have hScut_mass : (1 / 2 : ℝ) ≤ νbar.real S_cut := by
    let T_high : Set Q := { z : Q | V_cut < V z }
    have hTh_m : MeasurableSet T_high := measurableSet_lt measurable_const hVm
    have hTh_le : νbar.real T_high ≤ 1 / 2 := by
      have h1 : νbar.real T_high = ∫ z, T_high.indicator (1 : Q → ℝ) z ∂νbar :=
        (integral_indicator_one hTh_m).symm
      have h2 : ∫ z, T_high.indicator (1 : Q → ℝ) z ∂νbar ≤
          Real.exp (-α * V_cut) * I1 := by
        rw [← integral_const_mul]
        refine integral_mono ((integrable_const (1 : ℝ)).indicator hTh_m)
          (hInt_w.const_mul _) fun z ↦ ?_
        by_cases hz : z ∈ T_high
        · rw [Set.indicator_of_mem hz, Pi.one_apply, ← Real.exp_add]
          exact Real.one_le_exp (by have : V_cut < V z := hz; nlinarith [hα0])
        · rw [Set.indicator_of_notMem hz]; positivity
      have h3 : Real.exp (-α * V_cut) * I1 ≤ 1 / 2 := by
        have h2I1 : 2 * I1 ≤ 2 * (K_v + 1) * (I1 + I2 + 1) := by
          nlinarith [hKv_pos.le, hI1_nn, hI2_nn]
        have hm := (mul_le_mul_of_nonneg_right h2I1 (Real.exp_pos (-α * V_cut)).le).trans
          hexp_neg_Vcut
        linarith
      linarith
    have hcov_S : (1 : ℝ) ≤ νbar.real S_cut + νbar.real T_high + νbar.real Sᶜ := by
      have huniv : (Set.univ : Set Q) ⊆ (S_cut ∪ T_high) ∪ Sᶜ := fun z _ ↦ by
        by_cases hzS : z ∈ S
        · rcases le_or_gt (V z) V_cut with hle | hgt
          · exact Or.inl (Or.inl ⟨hzS, hle⟩)
          · exact Or.inl (Or.inr hgt)
        · exact Or.inr hzS
      have hlin : (1 : ℝ≥0∞) ≤ (νbar S_cut + νbar T_high) + νbar Sᶜ :=
        (by simp : (1 : ℝ≥0∞) = νbar Set.univ).trans_le
          ((measure_mono huniv).trans
            ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)))
      have hto := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr
          ⟨ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩, measure_ne_top _ _⟩)
        hlin
      rwa [ENNReal.toReal_one, ENNReal.toReal_add
          (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) (measure_ne_top _ _),
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        ← measureReal_def, ← measureReal_def, ← measureReal_def] at hto
    have hSc_real : νbar.real Sᶜ = 0 := by simp [measureReal_def, hSc]
    linarith
  have hScut_branch : ∀ j ∈ F, ∀ z ∈ S_cut, h.inverseBranch j z ∈ S_cut :=
      fun j hj z ⟨hzS, hzV⟩ ↦ by
    refine ⟨(h.inverseBranch_mem_goodRoofSet_iff hρ0 j z).mpr hzS, ?_⟩
    dsimp only [V] at hzV ⊢
    rw [h.roofEnvelope_inverseBranch hRj_eq hρ0 j hzS]
    have hRj_le : (Rj j : ℝ) ≤ (R_max : ℝ) := by exact_mod_cast hF_max j hj
    linarith [mul_le_mul_of_nonneg_left hzV hρ0.le]
  have hScut_word : ∀ w : List J, (∀ j ∈ w, j ∈ F) → ∀ z ∈ S_cut, h.wordBranch w z ∈ S_cut := by
    intro w; induction w with
    | nil => intro _ z hz; exact hz
    | cons j u ih =>
      intro hju z hz
      exact hScut_branch j (hju j List.mem_cons_self) _
        (ih (fun j' hj' ↦ hju j' (List.mem_cons_of_mem j hj')) z hz)
  have hV_nn : ∀ x : S, 0 ≤ α * V x.1 := fun _ ↦ mul_nonneg hα0.le (roofEnvelope_nonneg _ _ _ _)
  obtain ⟨e1, he1_eq⟩ : ∃ e1 : WeightedHolder S V α γ, e1 = WeightedHolder.one hV_nn := ⟨_, rfl⟩
  obtain ⟨L_F, hLF_eq⟩ :
      ∃ L_F : WeightedHolder S V α γ →L[ℝ] WeightedHolder S V α γ,
        L_F = h.tiltedFinCLM hRj_eq hρ0 hα0 hγ0 hγ1 Φbar F (t, s_low) := ⟨_, rfl⟩
  set C_cut : ℝ := (‖u_sub‖ + 1) * Real.exp (α * V_cut)
  have hCcut_pos : 0 < C_cut := by positivity
  have hLF_cut_le : ∀ (m_it : ℕ) (z : S), z.1 ∈ S_cut →
      0 ≤ ((L_F ^ m_it) e1) z ∧ |((L_F ^ m_it) u_sub) z| ≤ C_cut * ((L_F ^ m_it) e1) z := by
    intro m_it z hz_cut
    rw [hLF_eq, he1_eq,
      h.tiltedFinCLM_pow_apply_eq_sum_words hRj1 hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hΦ F ht_dom_half
        m_it (WeightedHolder.one hV_nn) z,
      h.tiltedFinCLM_pow_apply_eq_sum_words hRj1 hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hΦ F ht_dom_half
        m_it u_sub z]
    refine ⟨Finset.sum_nonneg fun w _ ↦ by
        rw [WeightedHolder.one_apply, mul_one]; exact h.cylWeight_nonneg Rj Φbar t s_low w z.1,
      ?_⟩
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w hw ↦ ?_)
    have hwF : ∀ j ∈ w, j ∈ F := (mem_wordsOfLength.mp hw).2
    have hgw_cut : h.wordBranch w z.1 ∈ S_cut := hScut_word w hwF z.1 hz_cut
    rw [abs_mul, abs_of_nonneg (h.cylWeight_nonneg Rj Φbar t s_low w z.1),
      WeightedHolder.one_apply, mul_one, mul_comm C_cut]
    refine mul_le_mul_of_nonneg_left ?_ (h.cylWeight_nonneg Rj Φbar t s_low w z.1)
    calc |u_sub ⟨h.wordBranch w z.1, _⟩|
      _ ≤ ‖u_sub‖ * Real.exp (α * V (h.wordBranch w z.1)) := u_sub.abs_apply_le_norm _
      _ ≤ (‖u_sub‖ + 1) * Real.exp (α * V_cut) :=
          mul_le_mul (by linarith)
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hgw_cut.2 hα0.le))
            (Real.exp_pos _).le (by positivity)
  have hLF_int_growth : ∀ k : ℕ,
      (2 * C_cut)⁻¹ * (2 : ℝ) ^ k ≤
        ∫ z in S_cut, ((L_F ^ (k * m₀)) e1).extZero z ∂νbar := fun k ↦ by
    obtain ⟨vk, hvk_eq⟩ : ∃ vk : WeightedHolder S V α γ, vk = (L_F ^ (k * m₀)) u_sub := ⟨_, rfl⟩
    obtain ⟨wk, hwk_eq⟩ : ∃ wk : WeightedHolder S V α γ, wk = (L_F ^ (k * m₀)) e1 := ⟨_, rfl⟩
    rw [← hwk_eq]
    have hcone_k := hcone_F F hF₀_sub k
    have h2k : (2 : ℝ) ^ k ≤ ℓ0 vk := by
      rw [hvk_eq, hLF_eq]; exact hcone_k.1
    have hvk_norm : ‖vk‖ ≤ K_v * ℓ0 vk := by
      rw [hvk_eq, hLF_eq]; exact hcone_k.2
    clear hcone_k
    have hℓvk_pos : 0 < ℓ0 vk := lt_of_lt_of_le (pow_pos zero_lt_two k) h2k
    have hvk_int : Integrable vk.extZero νbar := vk.integrable_extZero hSm hVm hγ0 hInt_w
    have he1_int : Integrable wk.extZero νbar := wk.integrable_extZero hSm hVm hγ0 hInt_w
    have hpt_split : ∀ y : Q,
        vk.extZero y ≤
          S_cut.indicator (fun z ↦ C_cut * wk.extZero z) y +
            (K_v * ℓ0 vk * Real.exp (-α * V_cut)) * Real.exp (2 * α * V y) := fun y ↦ by
      have htail_nn : 0 ≤ (K_v * ℓ0 vk * Real.exp (-α * V_cut)) * Real.exp (2 * α * V y) := by
        positivity
      by_cases hy_cut : y ∈ S_cut
      · rw [Set.indicator_of_mem hy_cut, vk.extZero_of_mem hy_cut.1, wk.extZero_of_mem hy_cut.1]
        have h1 : vk ⟨y, hy_cut.1⟩ ≤ C_cut * wk ⟨y, hy_cut.1⟩ := by
          rw [hvk_eq, hwk_eq]
          exact (le_abs_self _).trans (hLF_cut_le (k * m₀) ⟨y, hy_cut.1⟩ hy_cut).2
        linarith
      · rw [Set.indicator_of_notMem hy_cut, zero_add]
        by_cases hyS : y ∈ S
        · have hyV : V_cut < V y := lt_of_not_ge fun hle ↦ hy_cut ⟨hyS, hle⟩
          rw [vk.extZero_of_mem hyS]
          calc vk ⟨y, hyS⟩ ≤ |vk ⟨y, hyS⟩| := le_abs_self _
            _ ≤ ‖vk‖ * Real.exp (α * V y) := vk.abs_apply_le_norm _
            _ ≤ (K_v * ℓ0 vk) * Real.exp (α * V y) :=
                mul_le_mul_of_nonneg_right hvk_norm (Real.exp_pos _).le
            _ ≤ (K_v * ℓ0 vk) * (Real.exp (-α * V_cut) * Real.exp (2 * α * V y)) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                rw [← Real.exp_add]
                exact Real.exp_le_exp.mpr (by nlinarith [hα0])
            _ = _ := by ring
        · rw [vk.extZero_of_notMem hyS]; exact htail_nn
    have hint_ind : Integrable
        (S_cut.indicator fun z ↦ C_cut * wk.extZero z) νbar :=
      (he1_int.const_mul C_cut).indicator hScut_m
    have hint_rhs : Integrable
        (fun y ↦ S_cut.indicator (fun z ↦ C_cut * wk.extZero z) y +
          (K_v * ℓ0 vk * Real.exp (-α * V_cut)) * Real.exp (2 * α * V y)) νbar :=
      hint_ind.add (hInt_2w.const_mul _)
    have hle_int := integral_mono hvk_int hint_rhs hpt_split
    rw [integral_add hint_ind (hInt_2w.const_mul _), integral_indicator hScut_m,
      setIntegral_congr_fun hScut_m (g := fun z ↦ C_cut * wk.extZero z) (fun _ _ ↦ rfl),
      integral_const_mul, integral_const_mul] at hle_int
    have hℓ_def : ∫ y, vk.extZero y ∂νbar = ℓ0 vk := rfl
    rw [hℓ_def] at hle_int
    have htail_half : (K_v * ℓ0 vk * Real.exp (-α * V_cut)) * I2 ≤ (1 / 2 : ℝ) * ℓ0 vk := by
      have h2KvI2 : 2 * (K_v * I2) ≤ 2 * (K_v + 1) * (I1 + I2 + 1) := by
        nlinarith [hKv_pos.le, hI1_nn, hI2_nn]
      have h1 : K_v * I2 * Real.exp (-α * V_cut) ≤ 1 / 2 := by
        have hm := (mul_le_mul_of_nonneg_right h2KvI2 (Real.exp_pos (-α * V_cut)).le).trans
          hexp_neg_Vcut
        linarith
      have hm2 := mul_le_mul_of_nonneg_right h1 hℓvk_pos.le
      linarith
    have hhalf : (1 / 2 : ℝ) * (2 : ℝ) ^ k ≤
        C_cut * ∫ z in S_cut, wk.extZero z ∂νbar := by
      dsimp only [I2] at htail_half; linarith
    exact (inv_mul_le_iff₀ (by positivity : 0 < 2 * C_cut)).mpr (by linarith)
  obtain ⟨hcyl_int, hcyl_pos, c_har, hchar_pos, hZ_super⟩ :=
    h.cylWeight_harnack_supermul hRm hRj1 hγ0 hΦm hΦ hF_max hVcut_pos hScut_mass
      hScut_word t s_low
  let Z : ℕ → ℝ := fun N ↦
    ∑ w ∈ wordsWithSum F Rj N, ∫ z in S_cut, h.cylWeight Rj Φbar t s_low w z ∂νbar
  have hLF_le_Zsum : ∀ k : ℕ, 1 ≤ k →
      ∫ z in S_cut, ((L_F ^ (k * m₀)) e1).extZero z ∂νbar ≤
        ∑ N ∈ Finset.Icc 1 ((k * m₀) * R_max), Z N := fun k hk1 ↦ by
    have hkm1 : 1 ≤ k * m₀ := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    have hcongr : ∀ z ∈ S_cut, ((L_F ^ (k * m₀)) e1).extZero z =
        ∑ w ∈ wordsExactLen F (k * m₀), h.cylWeight Rj Φbar t s_low w z := fun z hz ↦ by
      rw [((L_F ^ (k * m₀)) e1).extZero_of_mem hz.1, hLF_eq, he1_eq,
        h.tiltedFinCLM_pow_apply_eq_sum_words hRj1 hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hΦ F ht_dom_half
          (k * m₀) (WeightedHolder.one hV_nn) ⟨z, hz.1⟩]
      exact Finset.sum_congr rfl fun w _ ↦ by rw [WeightedHolder.one_apply, mul_one]
    rw [setIntegral_congr_fun hScut_m hcongr,
      integral_finset_sum_aux _ _ _ fun w hw ↦ hcyl_int w (mem_wordsOfLength.mp hw).2]
    exact sum_wordsOfLength_le_sum_Icc_wordsWithSum hRj1 hF_max hkm1 fun w ↦
      integral_nonneg fun z ↦ h.cylWeight_nonneg Rj Φbar t s_low w z
  obtain ⟨k₁, hk₁_1, hk₁_pow⟩ :=
    exists_linear_le_two_pow ((2 * C_cut) * c_har⁻¹ * ((m₀ * R_max : ℕ) : ℝ) + 2 * C_cut)
  have hsum_big : (((k₁ * m₀) * R_max : ℕ) : ℝ) * c_har⁻¹ <
      ∑ N ∈ Finset.Icc 1 ((k₁ * m₀) * R_max), Z N := by
    have hk₁_r : (1 : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hk₁_1
    have h1 : (2 * C_cut) * ((((k₁ * m₀) * R_max : ℕ) : ℝ) * c_har⁻¹ + 1) ≤ (2 : ℝ) ^ k₁ :=
      calc (2 * C_cut) * ((((k₁ * m₀) * R_max : ℕ) : ℝ) * c_har⁻¹ + 1)
        _ = (2 * C_cut) * c_har⁻¹ * ((m₀ * R_max : ℕ) : ℝ) * (k₁ : ℝ) + (2 * C_cut) * 1 := by
              push_cast; ring
        _ ≤ (2 * C_cut) * c_har⁻¹ * ((m₀ * R_max : ℕ) : ℝ) * (k₁ : ℝ) +
              (2 * C_cut) * (k₁ : ℝ) := by gcongr
        _ = ((2 * C_cut) * c_har⁻¹ * ((m₀ * R_max : ℕ) : ℝ) + 2 * C_cut) * (k₁ : ℝ) := by ring
        _ ≤ (2 : ℝ) ^ k₁ := hk₁_pow
    have h2 : (((k₁ * m₀) * R_max : ℕ) : ℝ) * c_har⁻¹ + 1 ≤
        (2 * C_cut)⁻¹ * (2 : ℝ) ^ k₁ :=
      (le_inv_mul_iff₀ (by positivity : 0 < 2 * C_cut)).mpr h1
    exact (lt_add_one _).trans_le
      (h2.trans ((hLF_int_growth k₁).trans (hLF_le_Zsum k₁ hk₁_1)))
  obtain ⟨N₁, hN₁_mem, hZN₁⟩ :
      ∃ N₁ ∈ Finset.Icc 1 ((k₁ * m₀) * R_max), 1 ≤ c_har * Z N₁ := by
    by_contra! hlt_all
    have hle_sum : ∑ N ∈ Finset.Icc 1 ((k₁ * m₀) * R_max), Z N ≤
        ∑ _N ∈ Finset.Icc 1 ((k₁ * m₀) * R_max), c_har⁻¹ :=
      Finset.sum_le_sum fun N hN ↦ by
        have hm := mul_le_mul_of_nonneg_left (hlt_all N hN).le (inv_nonneg.mpr hchar_pos.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hchar_pos.ne', one_mul, mul_one] at hm
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at hle_sum
    exact hsum_big.not_ge hle_sum
  have hZ_pos_ge : ∀ r : ℕ, N_gcd ≤ r → 0 < Z r := fun r hr ↦ by
    obtain ⟨w_r, hw_Fgcd, hsum_r⟩ := hFgcd r hr
    have hw_F : ∀ j ∈ w_r, j ∈ F := fun j hj ↦ hFgcd_sub (hw_Fgcd j hj)
    have hpos : 0 < ∫ z in S_cut, h.cylWeight Rj Φbar t s_low w_r z ∂νbar := hcyl_pos w_r hw_F
    exact lt_of_lt_of_le hpos
      (Finset.single_le_sum (f := fun w ↦ ∫ z in S_cut, h.cylWeight Rj Φbar t s_low w z ∂νbar)
        (fun w _ ↦ integral_nonneg fun z ↦ h.cylWeight_nonneg Rj Φbar t s_low w z)
        ((mem_wordsWithSum hRj1).mpr ⟨hw_F, hsum_r⟩))
  obtain ⟨c₀, hc₀_pos, hZ_ge_c₀⟩ := exists_pos_lower_bound_of_supermul hchar_pos
    (Finset.mem_Icc.mp hN₁_mem).1 hZN₁ hZ_pos_ge hZ_super
  set C_tot_lo : ℝ :=
    (∫ y, (Rbar y : ℝ) ∂νbar)⁻¹ * Real.exp (-2 * |t| * C_err * V_cut) * c₀
  have hClo_pos : 0 < C_tot_lo := by positivity
  have hMGF_lb : ∀ n : ℕ, N_gcd ≤ n →
      C_tot_lo * Real.exp (s_low * (n : ℝ)) ≤ ∫ ω, Real.exp (t * G n ω) ∂μ_Ω := fun n hn ↦ by
    let F_lo : YoungTower Rbar → ℝ≥0∞ := fun q ↦
      if q.baseProj ∈ S then
        ENNReal.ofReal (Real.exp
          (t * birkhoffSum fbar Φbar (YoungTower.returnCount fbar hR1 n q) q.baseProj -
            |t| * C_err * (V q.baseProj +
              V (fbar^[YoungTower.returnCount fbar hR1 n q] q.baseProj))))
      else 0
    have hFlo_m : Measurable F_lo := by
      have hrc_m := YoungTower.measurable_returnCount h.measurable_f hRm hR1 n
      have hb_p : Measurable (fun q : YoungTower Rbar ↦
          birkhoffSum fbar Φbar (YoungTower.returnCount fbar hR1 n q) q.baseProj) := by
        have hpre : ∀ U : Set ℝ, MeasurableSet U →
            MeasurableSet ((fun q : YoungTower Rbar ↦
              birkhoffSum fbar Φbar (YoungTower.returnCount fbar hR1 n q) q.baseProj) ⁻¹' U) :=
            fun U hU ↦ by
          have heq : (fun q : YoungTower Rbar ↦
              birkhoffSum fbar Φbar (YoungTower.returnCount fbar hR1 n q) q.baseProj) ⁻¹' U =
              ⋃ k : ℕ, { q | YoungTower.returnCount fbar hR1 n q = k } ∩
                (YoungTower.baseProj ⁻¹' (birkhoffSum fbar Φbar k ⁻¹' U)) := by
            ext q; simp
          rw [heq]
          refine MeasurableSet.iUnion fun k ↦ (hrc_m (measurableSet_singleton k)).inter ?_
          have hbk : Measurable (birkhoffSum fbar Φbar k) := by
            unfold birkhoffSum
            exact Finset.measurable_sum _ fun i _ ↦ hΦm.comp (h.measurable_f.iterate i)
          exact YoungTower.measurable_baseProj (hbk hU)
        exact hpre
      have hV_end : Measurable (fun q : YoungTower Rbar ↦
          V (fbar^[YoungTower.returnCount fbar hR1 n q] q.baseProj)) := by
        have heq : (fun q : YoungTower Rbar ↦
            V (fbar^[YoungTower.returnCount fbar hR1 n q] q.baseProj)) =
            fun q ↦ V (((YoungTower.map fbar hR1)^[n] q).baseProj) :=
          funext fun q ↦ by rw [YoungTower.baseProj_map_iterate]
        rw [heq]
        exact hVm.comp (YoungTower.measurable_baseProj.comp
          ((YoungTower.measurable_map h.measurable_f hRm hR1).iterate n))
      refine Measurable.ite (YoungTower.measurable_baseProj hSm) ?_ measurable_const
      exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        ((hb_p.const_mul t).sub
          (((hVm.comp YoungTower.measurable_baseProj).add hV_end).const_mul (|t| * C_err))))
    have hω_ge : ∀ᵐ ω ∂μ_Ω, F_lo (π_q ω) ≤ ENNReal.ofReal (Real.exp (t * G n ω)) := by
      filter_upwards [hae_S_Ω] with ω hωS
      change (π_q ω).baseProj ∈ S at hωS
      dsimp only [F_lo]
      simp only [hωS, ↓reduceIte]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have hex_ω := hexcur n ω hωS
      have h1 : t * (birkhoffSum fbar Φbar
          (YoungTower.returnCount fbar hR1 n (π_q ω)) (π_q ω).baseProj - G n ω) ≤
          |t| * |G n ω - birkhoffSum fbar Φbar
            (YoungTower.returnCount fbar hR1 n (π_q ω)) (π_q ω).baseProj| :=
        (le_abs_self _).trans_eq (by rw [abs_mul, abs_sub_comm])
      linarith [mul_le_mul_of_nonneg_left hex_ω (abs_nonneg t)]
    let A_w : List J → Set Q := fun w ↦ wordPiece fbar P w ∩ fbar^[w.length] ⁻¹' S_cut
    have hAw_m : ∀ w : List J, MeasurableSet (A_w w) := fun w ↦
      (measurableSet_wordPiece h.measurable_f h.measurableSet_piece w).inter
        ((h.measurable_f.iterate w.length) hScut_m)
    have hAw_disj : Set.PairwiseDisjoint (↑(wordsWithSum F Rj n) : Set (List J)) A_w := by
      intro w₁ hw₁ w₂ hw₂ hne
      rw [Function.onFun, Set.disjoint_left]
      rintro y ⟨hy₁, _⟩ ⟨hy₂, _⟩
      exact hne (word_eq_of_mem_wordPiece_and_sum_eq h.pairwise_disjoint hRj1 hy₁ hy₂
        (((mem_wordsWithSum hRj1).mp hw₁).2.trans ((mem_wordsWithSum hRj1).mp hw₂).2.symm))
    have hpiece_lo : ∀ w ∈ wordsWithSum F Rj n,
        ENNReal.ofReal (Real.exp (-2 * |t| * C_err * V_cut) * Real.exp (s_low * (n : ℝ)) *
            ∫ z in S_cut, h.cylWeight Rj Φbar t s_low w z ∂νbar) ≤
          ∫⁻ y in A_w w, F_lo (YoungTower.baseIncl hR1 y) ∂νbar := fun w hw ↦ by
      rcases (mem_wordsWithSum hRj1).mp hw with ⟨hwF, hsum_w⟩
      let ψ_w : Q → ℝ≥0∞ := fun y ↦
        ENNReal.ofReal (Real.exp (t * birkhoffSum fbar Φbar w.length y))
      have hψw_m : Measurable ψ_w := by
        have hb_m : Measurable (birkhoffSum fbar Φbar w.length) := by
          unfold birkhoffSum
          exact Finset.measurable_sum _ fun i _ ↦ hΦm.comp (h.measurable_f.iterate i)
        exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hb_m.const_mul t))
      have hpt_A : ∀ y ∈ A_w w,
          ENNReal.ofReal (Real.exp (-2 * |t| * C_err * V_cut)) * ψ_w y ≤
            F_lo (YoungTower.baseIncl hR1 y) := fun y ⟨hy_wp, hy_f⟩ ↦ by
        have hy_eq : h.wordBranch w (fbar^[w.length] y) = y := h.wordBranch_iterate hy_wp
        have hy_cut : y ∈ S_cut := hy_eq ▸ hScut_word w hwF (fbar^[w.length] y) hy_f
        have hrc_y : YoungTower.returnCount fbar hR1 n (YoungTower.baseIncl hR1 y) = w.length :=
          hsum_w ▸ (map_iterate_and_returnCount_of_mem_wordPiece fbar P hR1 hRj_eq w hy_wp).2
        dsimp only [F_lo, ψ_w]
        simp only [YoungTower.baseProj_baseIncl, hy_cut.1, ↓reduceIte]
        rw [hrc_y, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        have hV_sum : V y + V (fbar^[w.length] y) ≤ 2 * V_cut := by linarith [hy_cut.2, hy_f.2]
        have herr_le : |t| * C_err * (V y + V (fbar^[w.length] y)) ≤
            2 * |t| * C_err * V_cut := by
          have := mul_le_mul_of_nonneg_left hV_sum (mul_nonneg (abs_nonneg t) hCerr)
          linarith
        linarith
      have hchg : ∫⁻ y in A_w w, ψ_w y ∂νbar =
          ENNReal.ofReal (Real.exp (s_low * (n : ℝ)) *
            ∫ z in S_cut, h.cylWeight Rj Φbar t s_low w z ∂νbar) := by
        have hc_m : Measurable (fun x ↦ ENNReal.ofReal (h.cylWeight Rj Φbar t s_low w x)) :=
          ENNReal.measurable_ofReal.comp (h.measurable_cylWeight Rj hΦm t s_low w)
        dsimp only [A_w]
        rw [h.setLIntegral_comp_wordBranch_inv w hScut_m hψw_m,
          ENNReal.ofReal_mul (Real.exp_pos _).le]
        dsimp only [S_cut, S, V]
        rw [ofReal_integral_eq_lintegral_ofReal (hcyl_int w hwF)
            (ae_of_all _ fun z ↦ h.cylWeight_nonneg Rj Φbar t s_low w z),
          ← lintegral_const_mul _ hc_m]
        refine setLIntegral_congr_fun hScut_m fun z _ ↦ ?_
        dsimp only [ψ_w]
        rw [← hsum_w, ← ENNReal.ofReal_mul (h.normWordWeight_pos w z).le,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le, h.cylWeight_def]
        congr 1
        rw [mul_left_comm, ← Real.exp_add]
        congr 2; ring
      calc ENNReal.ofReal (Real.exp (-2 * |t| * C_err * V_cut) * Real.exp (s_low * (n : ℝ)) *
              ∫ z in S_cut, h.cylWeight Rj Φbar t s_low w z ∂νbar)
        _ = ENNReal.ofReal (Real.exp (-2 * |t| * C_err * V_cut)) *
              ENNReal.ofReal (Real.exp (s_low * (n : ℝ)) *
                ∫ z in S_cut, h.cylWeight Rj Φbar t s_low w z ∂νbar) := by
            rw [mul_assoc, ENNReal.ofReal_mul (Real.exp_pos _).le]
        _ = ∫⁻ y in A_w w,
              ENNReal.ofReal (Real.exp (-2 * |t| * C_err * V_cut)) * ψ_w y ∂νbar := by
            rw [← hchg, lintegral_const_mul _ hψw_m]
        _ ≤ ∫⁻ y in A_w w, F_lo (YoungTower.baseIncl hR1 y) ∂νbar :=
            setLIntegral_mono (hFlo_m.comp (YoungTower.measurable_baseIncl hR1)) hpt_A
    have hbase_ge : ENNReal.ofReal
          (Real.exp (-2 * |t| * C_err * V_cut) * c₀ * Real.exp (s_low * (n : ℝ))) ≤
        ∫⁻ y : Q, F_lo (YoungTower.baseIncl hR1 y) ∂νbar := by
      calc ENNReal.ofReal
            (Real.exp (-2 * |t| * C_err * V_cut) * c₀ * Real.exp (s_low * (n : ℝ)))
        _ ≤ ENNReal.ofReal
            (Real.exp (-2 * |t| * C_err * V_cut) * Real.exp (s_low * (n : ℝ)) * Z n) := by
            refine ENNReal.ofReal_le_ofReal ?_
            calc Real.exp (-2 * |t| * C_err * V_cut) * c₀ * Real.exp (s_low * (n : ℝ))
              _ = Real.exp (-2 * |t| * C_err * V_cut) * Real.exp (s_low * (n : ℝ)) * c₀ := by ring
              _ ≤ Real.exp (-2 * |t| * C_err * V_cut) * Real.exp (s_low * (n : ℝ)) * Z n :=
                  mul_le_mul_of_nonneg_left (hZ_ge_c₀ n hn) (by positivity)
        _ = ∑ w ∈ wordsWithSum F Rj n, ENNReal.ofReal
            (Real.exp (-2 * |t| * C_err * V_cut) * Real.exp (s_low * (n : ℝ)) *
              ∫ z in S_cut, h.cylWeight Rj Φbar t s_low w z ∂νbar) := by
            dsimp only [Z]
            rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun w _ ↦
              mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
                (integral_nonneg fun z ↦ h.cylWeight_nonneg Rj Φbar t s_low w z)]
        _ ≤ ∑ w ∈ wordsWithSum F Rj n,
              ∫⁻ y in A_w w, F_lo (YoungTower.baseIncl hR1 y) ∂νbar :=
            Finset.sum_le_sum hpiece_lo
        _ = ∫⁻ y in ⋃ w ∈ wordsWithSum F Rj n, A_w w,
              F_lo (YoungTower.baseIncl hR1 y) ∂νbar :=
            (lintegral_biUnion_finset hAw_disj (fun w _ ↦ hAw_m w)
              (fun y ↦ F_lo (YoungTower.baseIncl hR1 y))).symm
        _ ≤ ∫⁻ y : Q, F_lo (YoungTower.baseIncl hR1 y) ∂νbar :=
            setLIntegral_le_lintegral _ _
    have hlin_lo : ENNReal.ofReal (C_tot_lo * Real.exp (s_low * (n : ℝ))) ≤
        ∫⁻ ω, ENNReal.ofReal (Real.exp (t * G n ω)) ∂μ_Ω := by
      calc ENNReal.ofReal (C_tot_lo * Real.exp (s_low * (n : ℝ)))
        _ = (ENNReal.ofReal (∫ y, (Rbar y : ℝ) ∂νbar))⁻¹ *
              ENNReal.ofReal
                (Real.exp (-2 * |t| * C_err * V_cut) * c₀ * Real.exp (s_low * (n : ℝ))) := by
            rw [← ENNReal.ofReal_inv_of_pos hR_pos,
              ← ENNReal.ofReal_mul (inv_nonneg.mpr hR_pos.le)]
            congr 1; dsimp only [C_tot_lo]; ring
        _ ≤ (∫⁻ y, (Rbar y : ℝ≥0∞) ∂νbar)⁻¹ *
              ∫⁻ q : YoungTower Rbar, F_lo q ∂(YoungTower.rawMeasure νbar Rbar) := by
            rw [lintegral_roof_eq_ofReal_excur hInt, ← ENNReal.ofReal_inv_of_pos hR_pos]
            exact mul_le_mul_right
              (hbase_ge.trans (lintegral_baseIncl_le_rawMeasure hRm hR1 hFlo_m)) _
        _ = ∫⁻ q : YoungTower Rbar, F_lo q ∂(YoungTower.measure νbar Rbar) := by
            rw [YoungTower.measure_def, lintegral_smul_measure, smul_eq_mul]
        _ = ∫⁻ ω, F_lo (π_q ω) ∂μ_Ω := (hmp_q.lintegral_comp hFlo_m).symm
        _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (t * G n ω)) ∂μ_Ω := lintegral_mono_ae hω_ge
    have hofr := ofReal_integral_eq_lintegral_ofReal (hG_int_pos n).1
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hlin_lo.trans_eq hofr.symm)
    rwa [ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (hG_int_pos n).2.le] at hto
  have htend_c : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log C_tot_lo) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const
      (Real.log C_tot_lo)
  filter_upwards [htend_c.eventually (lt_mem_nhds (neg_lt_zero.mpr (half_pos hε_in))),
    eventually_ge_atTop (max 1 N_gcd)] with n hnc hn_max
  have hn1 : 1 ≤ n := (le_max_left 1 N_gcd).trans hn_max
  have hn_gcd : N_gcd ≤ n := (le_max_right 1 N_gcd).trans hn_max
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hlog_ge := Real.log_le_log (by positivity) (hMGF_lb n hn_gcd)
  rw [Real.log_mul hClo_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog_ge
  have hdiv := mul_le_mul_of_nonneg_left hlog_ge (inv_nonneg.mpr hn_pos.le)
  rw [mul_add, ← mul_assoc, mul_comm (n : ℝ)⁻¹ s_low, mul_assoc,
    inv_mul_cancel₀ hn_pos.ne', mul_one] at hdiv
  have hε_le : ε ≤ ε_in / 2 := min_le_left _ _
  dsimp only [s_low] at hdiv
  linarith only [hdiv, hnc, hε_le, hε_in]

/-- **Renewal cumulant generating function convergence from tilted pressure bounds**:
Given the tilted operator pressure package `(t₁, ε_sub, Λ)` for a Sinai–Bowen base observable
`Φbar` on `(Q, fbar, νbar)` and any observable sequence `G : ℕ → Ω → ℝ` on a probability space
`(Ω, μ_Ω)` projecting measure-preservingly to `YoungTower Rbar` whose excursions match
`birkhoffSum fbar Φbar (returnCount n)` up to `C_err * (V y + V (fbar^[k] y))` on `GoodRoofSet`,
there exists `0 < t₂ ≤ t₁` on which `(n : ℝ)⁻¹ * Real.log (∫ ω, Real.exp (t * G n ω) ∂μ_Ω)`
converges to `Λ t` as `n → ∞`. -/
theorem tendsto_cgf_of_quotient_excursion_bounds (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} (hRm : Measurable Rbar) (hR1 : ∀ y, 1 ≤ Rbar y)
    (hInt : Integrable (fun y ↦ (Rbar y : ℝ)) νbar)
    {Rj : J → ℕ} (hRj1 : ∀ j, 1 ≤ Rj j) (hRj_gcd : ∀ d : ℕ, (∀ j, d ∣ Rj j) → d = 1)
    (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j)
    {ρ α γ δ₀ C₀ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hα0 : 0 < α) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hδ₀ : 0 < δ₀)
    (hSum_high : Summable (fun j : J ↦ νbar.real (P j) * Real.exp ((α + 2 * δ₀) * (Rj j : ℝ))))
    (hInt_w : Integrable (fun x : Q ↦ Real.exp (α * roofEnvelope fbar Rbar ρ x)) νbar)
    (hInt_2w : Integrable (fun x : Q ↦ Real.exp (2 * α * roofEnvelope fbar Rbar ρ x)) νbar)
    {Φbar : Q → ℝ} (hΦm : Measurable Φbar) (hΦ : h.IsSinaiBowenObs Rbar Rj ρ γ C₀ Φbar)
    {t₁ ε_sub : ℝ} (ht₁ : 0 < t₁) (hε_sub : 0 < ε_sub)
    {Λ : ℝ → ℝ} (hΛ_cont : ContinuousOn Λ (Set.Ioo (-t₁) t₁)) (hΛ0 : Λ 0 = 0)
    (hdom_mid : ∀ t ∈ Set.Ioo (-t₁) t₁,
      |t| * C₀ ≤ α * (1 - ρ) / 4 ∧ |t| * C₀ - Λ t ≤ δ₀ / 2)
    (h_sup : ∀ t ∈ Set.Ioo (-t₁) t₁, ∀ ε > 0,
      ∃ (C_up r_up : ℝ), 0 < C_up ∧ 0 < r_up ∧ r_up < 1 ∧
        ∀ (u : WeightedHolder (GoodRoofSet fbar Rbar ρ) (roofEnvelope fbar Rbar ρ) α γ),
          (∀ z, 0 ≤ u z) →
          ∀ (m_it : ℕ) (y : GoodRoofSet fbar Rbar ρ),
            0 ≤ ((h.tiltedFamily hRj_eq hρ0 hα0 hγ0 hγ1 Φbar (t, Λ t + ε) ^ m_it) u) y ∧
              ((h.tiltedFamily hRj_eq hρ0 hα0 hγ0 hγ1 Φbar (t, Λ t + ε) ^ m_it) u) y ≤
                C_up * ‖u‖ * r_up ^ m_it * Real.exp (α * roofEnvelope fbar Rbar ρ y.1))
    (h_sub : ∀ t ∈ Set.Ioo (-t₁) t₁, ∀ ε : ℝ, 0 < ε → ε ≤ ε_sub →
      let S := GoodRoofSet fbar Rbar ρ
      let V := roofEnvelope fbar Rbar ρ
      let ℓ0 := WeightedHolder.intCLM (measurableSet_goodRoofSet h.measurable_f hRm ρ)
        (measurable_roofEnvelope h.measurable_f hRm ρ) hγ0 hInt_w
      ∃ (u_sub : WeightedHolder S V α γ) (m₀ : ℕ) (K_v : ℝ) (F₀ : Finset J),
        1 ≤ m₀ ∧ 0 < K_v ∧
        (∀ F : Finset J, F₀ ⊆ F → ∀ k : ℕ,
          (2 : ℝ) ^ k ≤ ℓ0 ((h.tiltedFinCLM hRj_eq hρ0 hα0 hγ0 hγ1 Φbar
            F (t, Λ t - ε) ^ (k * m₀)) u_sub) ∧
          ‖(h.tiltedFinCLM hRj_eq hρ0 hα0 hγ0 hγ1 Φbar
            F (t, Λ t - ε) ^ (k * m₀)) u_sub‖ ≤
            K_v * ℓ0 ((h.tiltedFinCLM hRj_eq hρ0 hα0 hγ0 hγ1 Φbar
              F (t, Λ t - ε) ^ (k * m₀)) u_sub)))
    {Ω : Type*} [MeasurableSpace Ω] {μ_Ω : Measure Ω} [IsProbabilityMeasure μ_Ω]
    {π_q : Ω → YoungTower Rbar} (hmp_q : MeasurePreserving π_q μ_Ω (YoungTower.measure νbar Rbar))
    {G : ℕ → Ω → ℝ} (hGm : ∀ n, Measurable (G n))
    (hGb : ∀ n, ∃ B_n : ℝ, ∀ ω, |G n ω| ≤ B_n)
    {C_err : ℝ} (hCerr : 0 ≤ C_err)
    (hexcur : ∀ (n : ℕ) (ω : Ω), (π_q ω).baseProj ∈ GoodRoofSet fbar Rbar ρ →
      |G n ω - birkhoffSum fbar Φbar (YoungTower.returnCount fbar hR1 n (π_q ω))
          (π_q ω).baseProj| ≤
        C_err * (roofEnvelope fbar Rbar ρ (π_q ω).baseProj +
          roofEnvelope fbar Rbar ρ
            (fbar^[YoungTower.returnCount fbar hR1 n (π_q ω)] (π_q ω).baseProj))) :
    ∃ t₂ > 0, t₂ ≤ t₁ ∧ ∀ t ∈ Set.Ioo (-t₂) t₂,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (∫ ω, Real.exp (t * G n ω) ∂μ_Ω))
        atTop (𝓝 (Λ t)) := by
  classical
  have : IsProbabilityMeasure νbar := h.isProbabilityMeasure_inv
  have : IsProbabilityMeasure (YoungTower.measure νbar Rbar) :=
    YoungTower.isProbabilityMeasure_measure hRm hR1 hInt
  let S := GoodRoofSet fbar Rbar ρ
  have hSm : MeasurableSet S := measurableSet_goodRoofSet h.measurable_f hRm ρ
  have hSc : νbar Sᶜ = 0 :=
    measure_compl_goodRoofSet_eq_zero h.measurePreserving_inv hRm hInt hρ0 hρ1
  have hae_S_tower : ∀ᵐ q ∂(YoungTower.measure νbar Rbar), q.baseProj ∈ S := by
    rw [ae_iff, YoungTower.measure_def, smul_apply, smul_eq_mul]
    have hm_set : MeasurableSet {q : YoungTower Rbar | q.baseProj ∉ S} :=
      YoungTower.measurable_baseProj hSm.compl
    have hraw0 : (YoungTower.rawMeasure νbar Rbar) {q : YoungTower Rbar | q.baseProj ∉ S} = 0 := by
      rw [← lintegral_indicator_one hm_set]
      have hg_m : Measurable (Sᶜ.indicator (1 : Q → ℝ≥0∞)) :=
        measurable_const.indicator hSm.compl
      have heq : {q : YoungTower Rbar | q.baseProj ∉ S}.indicator (1 : YoungTower Rbar → ℝ≥0∞) =
          fun q ↦ Sᶜ.indicator (1 : Q → ℝ≥0∞) q.baseProj := by
        ext q; by_cases hq : q.baseProj ∈ S <;> simp [hq]
      rw [heq, lintegral_rawMeasure_comp_baseProj hRm hg_m]
      have hae_y : ∀ᵐ y ∂νbar, (Rbar y : ℝ≥0∞) * Sᶜ.indicator (1 : Q → ℝ≥0∞) y = 0 :=
        ((ae_iff (p := fun y ↦ y ∈ S)).mpr hSc).mono fun y hy ↦ by simp [hy]
      rw [lintegral_congr_ae hae_y, lintegral_zero]
    simp [hraw0]
  have hae_S_Ω : ∀ᵐ ω ∂μ_Ω, (π_q ω).baseProj ∈ S :=
    hmp_q.quasiMeasurePreserving.ae hae_S_tower
  set κ_sm : ℝ := min (α / 16) (δ₀ / 16)
  have hκ_pos : 0 < κ_sm := by positivity
  have h0_open : (0 : ℝ) ∈ Set.Ioo (-t₁) t₁ := ⟨by linarith, ht₁⟩
  have hev_Λ : ∀ᶠ t : ℝ in 𝓝 0, |Λ t| < κ_sm :=
    (continuous_abs.continuousAt.comp
      (hΛ_cont.continuousAt (isOpen_Ioo.mem_nhds h0_open))).eventually
      (gt_mem_nhds (by rw [Function.comp_apply, hΛ0, abs_zero]; exact hκ_pos))
  obtain ⟨r_Λ, hr_Λ, hball_Λ⟩ := Metric.mem_nhds_iff.mp hev_Λ
  set t₂ : ℝ := min t₁ (min r_Λ (κ_sm / (C_err + 1)))
  have ht₂_pos : 0 < t₂ := by positivity
  refine ⟨t₂, ht₂_pos, min_le_left _ _, fun t ht ↦ ?_⟩
  have ht_t₁ : t ∈ Set.Ioo (-t₁) t₁ :=
    ⟨by have := min_le_left t₁ (min r_Λ (κ_sm / (C_err + 1))); linarith [ht.1],
     ht.2.trans_le (min_le_left _ _)⟩
  have ht_abs : |t| < t₂ := abs_lt.mpr ht
  have hΛ_lt_κ : |Λ t| < κ_sm := by
    refine hball_Λ ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact ht_abs.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have ht_Cerr : |t| * C_err ≤ κ_sm := by
    have h1 : |t| ≤ κ_sm / (C_err + 1) :=
      ht_abs.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    calc |t| * C_err ≤ |t| * (C_err + 1) := by nlinarith [abs_nonneg t]
      _ ≤ (κ_sm / (C_err + 1)) * (C_err + 1) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = κ_sm := div_mul_cancel₀ _ (by positivity)
  have ht_dom_half : |t| * C₀ ≤ α * (1 - ρ) / 2 := by
    linarith [(hdom_mid t ht_t₁).1, mul_pos hα0 (sub_pos.mpr hρ1)]
  have hG_int_pos : ∀ n : ℕ,
      Integrable (fun ω ↦ Real.exp (t * G n ω)) μ_Ω ∧
        0 < ∫ ω, Real.exp (t * G n ω) ∂μ_Ω := fun n ↦ by
    rcases hGb n with ⟨B_n, hBn⟩
    have hm_exp : Measurable (fun ω ↦ Real.exp (t * G n ω)) :=
      Real.measurable_exp.comp ((hGm n).const_mul t)
    have hint : Integrable (fun ω ↦ Real.exp (t * G n ω)) μ_Ω :=
      Integrable.of_bound hm_exp.aestronglyMeasurable (Real.exp (|t| * |B_n|))
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left ((hBn ω).trans (le_abs_self _)) (abs_nonneg t))
    refine ⟨hint, ?_⟩
    set c_lo : ℝ := Real.exp (-(|t| * |B_n|))
    refine lt_of_lt_of_le (Real.exp_pos _) ((by simp : c_lo = ∫ _ω, c_lo ∂μ_Ω).trans_le ?_)
    refine integral_mono (integrable_const c_lo) hint fun ω ↦ Real.exp_le_exp.mpr ?_
    have h1 := neg_abs_le (t * G n ω)
    rw [abs_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left ((hBn ω).trans (le_abs_self B_n)) (abs_nonneg t)
    linarith
  refine Metric.tendsto_nhds.mpr fun ε_in hε_in ↦ ?_
  have h_upper := h.eventually_cgf_upper_bound_aux hRm hR1 hInt hRj1 hRj_eq hρ0 hρ1 hα0 hγ0 hγ1
    hδ₀ hSum_high hInt_2w hΦm hΦ hdom_mid h_sup hmp_q hCerr hexcur hae_S_Ω ht_t₁ hΛ_lt_κ ht_Cerr
    hG_int_pos hε_in
  have h_lower := h.eventually_cgf_lower_bound_aux hRm hR1 hInt hRj1 hRj_gcd hRj_eq hρ0 hρ1 hα0
    hγ0 hγ1 hInt_w hInt_2w hΦm hΦ hε_sub h_sub hmp_q hCerr hexcur hae_S_Ω ht_t₁ ht_dom_half
    hG_int_pos hε_in
  filter_upwards [h_upper, h_lower] with n hnu hnl
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

end IsFullBranchGibbsMarkov

end TiltedExcursionCGF

end Dynamics

end
