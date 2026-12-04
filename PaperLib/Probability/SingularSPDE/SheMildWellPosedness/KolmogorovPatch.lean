module

public import PaperLib.Probability.SingularSPDE.WholeLineSHE.Defs
public import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Rectangle

import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import TauCeti.Topology.MetricSpace.Holder

/-!
# Borel-Measurable Continuous Kolmogorov Modifications and Joint-Measurability Helpers for SHE

This module upgrades the pathwise Kolmogorov–Chentsov continuity theorem on `[0, T] × ℝ` and
`(0, T] × ℝ` to produce **strictly Borel-measurable** random trajectories taking values in
`C(Icc 0 T, C(ℝ, ℝ))` and `C(Ioc 0 T, C(ℝ, ℝ))` (with optional exact zero initial condition on
`{0} × ℝ`), together with joint space-time-probability measurability of point evaluations,
`L²`-limit adaptedness preservation, constant-drift measurability, and a (under standard Lean
axioms)
non-vacuity
witness.

## Main declarations

* `ProbabilityTheory.SheCore.exists_measurable_continuous_modification_Icc`,
  `ProbabilityTheory.SheCore.exists_measurable_continuous_modification_Icc_zero_init`:
  Borel-measurable `C(Icc 0 T, C(ℝ, ℝ))`-valued continuous modifications on `[0, T] × ℝ` under
  anisotropic increment moment bounds, with optional exact zero initial data.
* `ProbabilityTheory.SheCore.exists_measurable_continuous_modification_Ioc`:
  Borel-measurable `C(Ioc 0 T, C(ℝ, ℝ))`-valued continuous modification on `(0, T] × ℝ` via
  exhausting compact space-time rectangles `[T / (k + 2), T] × [-(k + 1), k + 1]`.
* `ProbabilityTheory.SheCore.measurable_uncurry_eval_Icc`,
  `ProbabilityTheory.SheCore.measurable_uncurry_eval_Ioc`,
  `ProbabilityTheory.SheCore.exists_adapted_of_tendsto_L2`,
  `ProbabilityTheory.SheCore.measurable_add_const_Icc`,
  `ProbabilityTheory.SheCore.measurable_add_const_Ioc`: joint space-time-probability
  measurability, `L²`-limit adaptedness, and deterministic-shift measurability helpers.
* `ProbabilityTheory.SheCore.exists_measurable_continuous_modification_Icc_nontrivial`: proved in
  standard Lean axioms, non-vacuity witness applying
  `exists_measurable_continuous_modification_Icc` on `ℝ`.
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Real Topology

namespace ProbabilityTheory.SheCore

/-! ### Private Kolmogorov rectangle and countable-skeleton patching helpers -/

section Helpers

private lemma isAEKolmogorovProcess_rect_of_anisotropic_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a b c d p q₁ q₂ : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hp : 0 < p) (hq₁ : 2 < q₁) (hq₂ : 2 < q₂)
    {X : ℝ → ℝ → Ω → ℝ}
    (hmeas : ∀ t ∈ Icc a b, ∀ x ∈ Icc c d, AEStronglyMeasurable (X t x) μ)
    (hint : ∀ t₁ ∈ Icc a b, ∀ t₂ ∈ Icc a b, ∀ x₁ ∈ Icc c d, ∀ x₂ ∈ Icc c d,
      Integrable (fun ω ↦ |X t₁ x₁ ω - X t₂ x₂ ω| ^ p) μ)
    (hmom : ∃ C : ℝ, 0 ≤ C ∧ ∀ t₁ ∈ Icc a b, ∀ t₂ ∈ Icc a b, ∀ x₁ ∈ Icc c d, ∀ x₂ ∈ Icc c d,
      ∫ ω, |X t₁ x₁ ω - X t₂ x₂ ω| ^ p ∂μ ≤ C * (|t₁ - t₂| ^ q₁ + |x₁ - x₂| ^ q₂)) :
    ∃ M : ℝ≥0, IsAEKolmogorovProcess
      (fun u : Icc a b × Icc c d ↦ X u.1.1 u.2.1) μ p (min q₁ q₂) M := by
  obtain ⟨C, hC, hbound⟩ := hmom
  set q : ℝ := min q₁ q₂
  have hq : 0 < q := lt_trans zero_lt_two (lt_min hq₁ hq₂)
  set D : ℝ := max (b - a) (d - c)
  have hD : 0 ≤ D := le_max_of_le_left (sub_nonneg.mpr hab)
  have hD2 : 0 ≤ d - c := sub_nonneg.mpr hcd
  set C' : ℝ := C * (D ^ (q₁ - q) + D ^ (q₂ - q))
  have hC' : 0 ≤ C' := by positivity
  let X' : (Icc a b × Icc c d) → Ω → ℝ := fun u ↦ (hmeas u.1.1 u.1.2 u.2.1 u.2.2).mk (X u.1.1 u.2.1)
  have hX'_ae (u : Icc a b × Icc c d) : (fun ω ↦ X u.1.1 u.2.1 ω) =ᵐ[μ] X' u :=
    (hmeas u.1.1 u.1.2 u.2.1 u.2.2).ae_eq_mk
  refine ⟨C'.toNNReal, X', IsKolmogorovProcess.mk_of_secondCountableTopology
    (fun u ↦ (hmeas u.1.1 u.1.2 u.2.1 u.2.2).stronglyMeasurable_mk.measurable)
    (fun u v ↦ ?_) hp hq, hX'_ae⟩
  have hcongr : (fun ω ↦ edist (X' u ω) (X' v ω) ^ p) =ᵐ[μ]
      (fun ω ↦ ENNReal.ofReal (|X u.1.1 u.2.1 ω - X v.1.1 v.2.1 ω| ^ p)) := by
    filter_upwards [hX'_ae u, hX'_ae v] with ω hω₁ hω₂
    rw [← hω₁, ← hω₂, edist_dist, Real.dist_eq,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
  rw [lintegral_congr_ae hcongr,
    ← ofReal_integral_eq_lintegral_ofReal (hint u.1.1 u.1.2 v.1.1 v.1.2 u.2.1 u.2.2 v.2.1 v.2.2)
      (Eventually.of_forall fun _ ↦ by positivity)]
  have hpow_le {r α : ℝ} (hr0 : 0 ≤ r) (hrD : r ≤ D) (hα : q ≤ α) :
      r ^ α ≤ D ^ (α - q) * r ^ q := by
    rw [show r ^ α = r ^ (α - q) * r ^ q by
      rw [← Real.rpow_add_of_nonneg hr0 (sub_nonneg.mpr hα) hq.le, sub_add_cancel]]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hr0 hrD (sub_nonneg.mpr hα)) (by positivity)
  have h1 : |u.1.1 - v.1.1| ^ q₁ ≤ D ^ (q₁ - q) * (max |u.1.1 - v.1.1| |u.2.1 - v.2.1|) ^ q :=
    (hpow_le (abs_nonneg _) ((abs_sub_le_iff.mpr
      ⟨by linarith [u.1.2.2, v.1.2.1], by linarith [v.1.2.2, u.1.2.1]⟩).trans (le_max_left _ _))
      (min_le_left _ _)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) (le_max_left _ _) hq.le) (by positivity))
  have h2 : |u.2.1 - v.2.1| ^ q₂ ≤ D ^ (q₂ - q) * (max |u.1.1 - v.1.1| |u.2.1 - v.2.1|) ^ q :=
    (hpow_le (abs_nonneg _) ((abs_sub_le_iff.mpr
      ⟨by linarith [u.2.2.2, v.2.2.1], by linarith [v.2.2.2, u.2.2.1]⟩).trans (le_max_right _ _))
      (min_le_right _ _)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) (le_max_right _ _) hq.le) (by positivity))
  have hle_real : ∫ ω, |X u.1.1 u.2.1 ω - X v.1.1 v.2.1 ω| ^ p ∂μ ≤
      C' * (max |u.1.1 - v.1.1| |u.2.1 - v.2.1|) ^ q :=
    (hbound u.1.1 u.1.2 v.1.1 v.1.2 u.2.1 u.2.2 v.2.1 v.2.2).trans
      ((mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC).trans_eq (by dsimp [C']; ring))
  have hed : edist u v = ENNReal.ofReal (max |u.1.1 - v.1.1| |u.2.1 - v.2.1|) := by
    rw [edist_dist, Prod.dist_eq, Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
  rw [hed, ENNReal.ofReal_rpow_of_nonneg (le_max_of_le_left (abs_nonneg _)) hq.le,
    ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal C' hC', ← ENNReal.ofReal_mul hC']
  exact ENNReal.ofReal_le_ofReal hle_real

private lemma exists_measurable_continuous_modification_of_cover
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {I : Set ℝ} {a b : ℕ → ℝ}
    {U_t : ℕ → Set I} (hU_open : ∀ k, IsOpen (U_t k))
    (hU_mono : ∀ ⦃k m⦄, k ≤ m → U_t k ⊆ U_t m)
    (hU_sub : ∀ k, ∀ t ∈ U_t k, t.1 ∈ Icc (a k) (b k))
    (hU_cov : ⋃ k, U_t k = univ)
    {S₀ : Set (I × ℝ)} (hS₀_count : S₀.Countable)
    {γ : ℝ≥0} (hγ : 0 < (γ : ℝ))
    {X : ℝ → ℝ → Ω → ℝ}
    (hmeas : ∀ t ∈ I, ∀ x : ℝ, AEStronglyMeasurable (X t x) μ)
    (hS₀_zero : ∀ u ∈ S₀, (fun ω ↦ X u.1.1 u.2 ω) =ᵐ[μ] 0)
    (hloc : ∀ k : ℕ, ∃ Yk : (Icc (a k) (b k) × Icc (-((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ)) →
        Ω → ℝ,
      IsModification μ (fun u ↦ X u.1.1 u.2.1) Yk ∧
      (∀ ω, Continuous (Yk · ω)) ∧ (∀ ω, MemHolder γ (Yk · ω))) :
    ∃ Zfun : Ω → I → ℝ → ℝ,
      (∀ (t : I) (x : ℝ), Measurable (fun ω ↦ Zfun ω t x)) ∧
      (∀ ω, Continuous (fun u : I × ℝ ↦ Zfun ω u.1 u.2)) ∧
      (∀ ω, ∀ u ∈ S₀, Zfun ω u.1 u.2 = 0) ∧
      (∀ (t : I) (x : ℝ), (fun ω ↦ Zfun ω t x) =ᵐ[μ] X t.1 x) := by
  classical
  obtain ⟨D₀, hD₀_count, hD₀_dense⟩ := TopologicalSpace.exists_countable_dense (I × ℝ)
  let D : Set (I × ℝ) := D₀ ∪ S₀
  have hD_count : D.Countable := hD₀_count.union hS₀_count
  have hD_dense : Dense D := hD₀_dense.mono subset_union_left
  let K : ℕ → Set (I × ℝ) := fun k ↦
    {u | u.1.1 ∈ Icc (a k) (b k) ∧ u.2 ∈ Icc (-((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ)}
  let U : ℕ → Set (I × ℝ) := fun k ↦ U_t k ×ˢ Ioo (-((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ)
  have hU_isOpen (k : ℕ) : IsOpen (U k) := (hU_open k).prod isOpen_Ioo
  have hUK (k : ℕ) : U k ⊆ K k := fun u hu ↦ ⟨hU_sub k u.1 hu.1, Ioo_subset_Icc_self hu.2⟩
  have hU_cover (u : I × ℝ) : ∃ k : ℕ, u ∈ U k := by
    obtain ⟨k₁, hk₁⟩ := mem_iUnion.mp (hU_cov ▸ mem_univ u.1)
    obtain ⟨k₂, hk₂⟩ := exists_nat_gt |u.2|
    refine ⟨max k₁ k₂, hU_mono (le_max_left k₁ k₂) hk₁, ?_⟩
    have hlt : |u.2| < ((max k₁ k₂ + 1 : ℕ) : ℝ) := by
      have : (k₂ : ℝ) ≤ (max k₁ k₂ : ℝ) := by exact_mod_cast le_max_right k₁ k₂
      push_cast; linarith
    exact abs_lt.mp hlt
  let Dk : ℕ → Set (I × ℝ) := fun k ↦ D ∩ K k
  have hDk_count (k : ℕ) : (Dk k).Countable := hD_count.mono inter_subset_left
  let X' : (I × ℝ) → Ω → ℝ := fun u ↦ (hmeas u.1.1 u.1.2 u.2).mk (X u.1.1 u.2)
  have hX'_meas (u : I × ℝ) : Measurable (X' u) :=
    (hmeas u.1.1 u.1.2 u.2).stronglyMeasurable_mk.measurable
  have hX'_ae (u : I × ℝ) : (fun ω ↦ X u.1.1 u.2 ω) =ᵐ[μ] X' u :=
    (hmeas u.1.1 u.1.2 u.2).ae_eq_mk
  let G_hold : Set Ω := {ω | ∀ k : ℕ, ∃ C : ℕ, ∀ u ∈ Dk k, ∀ v ∈ Dk k,
    |X' u ω - X' v ω| ≤ (C : ℝ) * dist u v ^ (γ : ℝ)}
  let G_zero : Set Ω := {ω | ∀ u ∈ S₀, X' u ω = 0}
  let G : Set Ω := G_hold ∩ G_zero
  have hG_hold_meas : MeasurableSet G_hold := by
    rw [show G_hold = ⋂ k : ℕ, ⋃ C : ℕ, ⋂ u ∈ Dk k, ⋂ v ∈ Dk k,
        {ω | |X' u ω - X' v ω| ≤ (C : ℝ) * dist u v ^ (γ : ℝ)} by
      ext ω; simp [G_hold]]
    refine MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun C ↦
      MeasurableSet.biInter (hDk_count k) fun u _ ↦ MeasurableSet.biInter (hDk_count k) fun v _ ↦ ?_
    exact measurableSet_le
      (continuous_abs.measurable.comp ((hX'_meas u).sub (hX'_meas v))) measurable_const
  have hG_zero_meas : MeasurableSet G_zero := by
    rw [show G_zero = ⋂ u ∈ S₀, {ω | X' u ω = 0} by ext ω; simp [G_zero]]
    exact MeasurableSet.biInter hS₀_count fun u _ ↦
      measurableSet_eq_fun (hX'_meas u) measurable_const
  have hG_meas : MeasurableSet G := hG_hold_meas.inter hG_zero_meas
  choose Yk hYk_mod hYk_cont hYk_hold using hloc
  have hG_hold_ae : ∀ᵐ ω ∂μ, ω ∈ G_hold := by
    simp only [G_hold, mem_ofPred_eq, ae_all_iff]
    intro k
    have : Countable (Dk k) := (hDk_count k).to_subtype
    have hD_eq : ∀ᵐ ω ∂μ, ∀ u : Dk k,
        X' u.1 ω = Yk k (⟨u.1.1.1, u.2.2.1⟩, ⟨u.1.2, u.2.2.2⟩) ω :=
      ae_all_iff.mpr fun u ↦
        (hX'_ae u.1).symm.trans (hYk_mod k (⟨u.1.1.1, u.2.2.1⟩, ⟨u.1.2, u.2.2.2⟩))
    filter_upwards [hD_eq] with ω hω
    obtain ⟨C_raw, hC_raw⟩ := hYk_hold k ω
    obtain ⟨C, hC⟩ := exists_nat_ge (C_raw : ℝ)
    refine ⟨C, fun u hu v hv ↦ ?_⟩
    rw [hω ⟨u, hu⟩, hω ⟨v, hv⟩]
    let pu : Icc (a k) (b k) × Icc (-((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ) :=
      (⟨u.1.1, hu.2.1⟩, ⟨u.2, hu.2.2⟩)
    let pv : Icc (a k) (b k) × Icc (-((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ) :=
      (⟨v.1.1, hv.2.1⟩, ⟨v.2, hv.2.2⟩)
    have hdist := hC_raw pu pv
    have hle : dist (Yk k pu ω) (Yk k pv ω) ≤ (C_raw : ℝ) * dist pu pv ^ (γ : ℝ) := by
      simpa only [HolderWith, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hγ.le,
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C_raw.coe_nonneg,
        ENNReal.ofReal_le_ofReal_iff (mul_nonneg C_raw.coe_nonneg (Real.rpow_nonneg dist_nonneg _))]
        using hdist
    have heq_dist : dist pu pv = dist u v := by
      simp [pu, pv, Prod.dist_eq, Subtype.dist_eq]
    rw [Real.dist_eq, heq_dist] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg dist_nonneg _))
  have hG_zero_ae : ∀ᵐ ω ∂μ, ω ∈ G_zero := by
    have : Countable S₀ := hS₀_count.to_subtype
    have h_all : ∀ᵐ ω ∂μ, ∀ u : S₀, X' u.1 ω = 0 :=
      ae_all_iff.mpr fun u ↦ (hX'_ae u.1).symm.trans (hS₀_zero u.1 u.2)
    filter_upwards [h_all] with ω hω u hu
    exact hω ⟨u, hu⟩
  have hG_ae : ∀ᵐ ω ∂μ, ω ∈ G := hG_hold_ae.and hG_zero_ae
  have hseq_exists (u : I × ℝ) : ∃ s : ℕ → I × ℝ, (∀ m, s m ∈ D) ∧ Tendsto s atTop (𝓝 u) :=
    mem_closure_iff_seq_limit.mp (hD_dense.closure_eq.symm ▸ mem_univ u)
  choose seq hseq_mem hseq_tendsto using hseq_exists
  let Zfun : Ω → I → ℝ → ℝ := fun ω t x ↦
    if ω ∈ G then (limsup (fun m ↦ (X' (seq (t, x) m) ω : EReal)) atTop).toReal else 0
  have hZ_meas (t : I) (x : ℝ) : Measurable (fun ω ↦ Zfun ω t x) := by
    refine Measurable.ite hG_meas ?_ measurable_const
    exact (Measurable.limsup fun m ↦ (hX'_meas (seq (t, x) m)).coe_real_ereal).ereal_toReal
  have hZ_tendsto {ω : Ω} (hω : ω ∈ G) (u : I × ℝ) :
      Tendsto (fun m ↦ X' (seq u m) ω) atTop (𝓝 (Zfun ω u.1 u.2)) := by
    obtain ⟨k, huk⟩ := hU_cover u
    obtain ⟨C, hC⟩ := hω.1 k
    have hev : ∀ᶠ m in atTop, seq u m ∈ Dk k :=
      ((hseq_tendsto u).eventually ((hU_isOpen k).mem_nhds huk)).mono fun m hm ↦
        ⟨hseq_mem u m, hUK k hm⟩
    have hcauchy_seq : CauchySeq (seq u) := (hseq_tendsto u).cauchySeq
    have hcauchy : CauchySeq fun m ↦ X' (seq u m) ω := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hcont0 : Continuous fun r : ℝ ↦ (C : ℝ) * r ^ (γ : ℝ) :=
        continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hγ.le)
      have htend0 : Tendsto (fun r : ℝ ↦ (C : ℝ) * r ^ (γ : ℝ)) (𝓝 0) (𝓝 0) := by
        simpa [Real.zero_rpow hγ.ne'] using hcont0.tendsto 0
      obtain ⟨δ, hδ, hδ_lt⟩ := Metric.tendsto_nhds_nhds.mp htend0 ε hε
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hev
      obtain ⟨N₂, hN₂⟩ := Metric.cauchySeq_iff.mp hcauchy_seq δ hδ
      refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
      have hm1 : seq u m ∈ Dk k := hN₁ m ((le_max_left N₁ N₂).trans hm)
      have hn1 : seq u n ∈ Dk k := hN₁ n ((le_max_left N₁ N₂).trans hn)
      have hd : dist (dist (seq u m) (seq u n)) 0 < δ := by
        simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using
          hN₂ m ((le_max_right N₁ N₂).trans hm) n ((le_max_right N₁ N₂).trans hn)
      have hlt := hδ_lt hd
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg C)
        (Real.rpow_nonneg dist_nonneg _))] at hlt
      exact (hC _ hm1 _ hn1).trans_lt hlt
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hL_ereal : Tendsto (fun m ↦ (X' (seq u m) ω : EReal)) atTop (𝓝 (L : EReal)) :=
      EReal.tendsto_coe.mpr hL
    have hZ_eq : Zfun ω u.1 u.2 = L := by
      simp only [Zfun, ite_eq_left hω, hL_ereal.limsup_eq, EReal.toReal_coe]
    exact hZ_eq ▸ hL
  have hZ_cont (ω : Ω) : Continuous (fun u : I × ℝ ↦ Zfun ω u.1 u.2) := by
    by_cases hω : ω ∈ G
    · rw [continuous_iff_continuousAt]
      intro u
      obtain ⟨k, huk⟩ := hU_cover u
      obtain ⟨C, hC⟩ := hω.1 k
      have hholder_U : ∀ v₁ ∈ U k, ∀ v₂ ∈ U k,
          |Zfun ω v₁.1 v₁.2 - Zfun ω v₂.1 v₂.2| ≤ (C : ℝ) * dist v₁ v₂ ^ (γ : ℝ) := by
        intro v₁ hv₁ v₂ hv₂
        have hev₁ : ∀ᶠ m in atTop, seq v₁ m ∈ Dk k :=
          ((hseq_tendsto v₁).eventually ((hU_isOpen k).mem_nhds hv₁)).mono fun m hm ↦
            ⟨hseq_mem v₁ m, hUK k hm⟩
        have hev₂ : ∀ᶠ m in atTop, seq v₂ m ∈ Dk k :=
          ((hseq_tendsto v₂).eventually ((hU_isOpen k).mem_nhds hv₂)).mono fun m hm ↦
            ⟨hseq_mem v₂ m, hUK k hm⟩
        have hle_ev : ∀ᶠ m in atTop,
            |X' (seq v₁ m) ω - X' (seq v₂ m) ω| ≤ (C : ℝ) * dist (seq v₁ m) (seq v₂ m) ^ (γ : ℝ) :=
          (hev₁.and hev₂).mono fun m hm ↦ hC _ hm.1 _ hm.2
        have h_lhs : Tendsto (fun m ↦ |X' (seq v₁ m) ω - X' (seq v₂ m) ω|) atTop
            (𝓝 |Zfun ω v₁.1 v₁.2 - Zfun ω v₂.1 v₂.2|) :=
          ((hZ_tendsto hω v₁).sub (hZ_tendsto hω v₂)).abs
        have h_rhs : Tendsto (fun m ↦ (C : ℝ) * dist (seq v₁ m) (seq v₂ m) ^ (γ : ℝ)) atTop
            (𝓝 ((C : ℝ) * dist v₁ v₂ ^ (γ : ℝ))) :=
          tendsto_const_nhds.mul (((hseq_tendsto v₁).dist (hseq_tendsto v₂)).rpow_const
            (Or.inr hγ.le))
        exact le_of_tendsto_of_tendsto h_lhs h_rhs hle_ev
      rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.isOpen_iff.mp (hU_isOpen k) u huk
      have hcont_r : Continuous fun v : I × ℝ ↦ (C : ℝ) * dist v u ^ (γ : ℝ) :=
        continuous_const.mul ((continuous_id.dist continuous_const).rpow_const fun _ ↦ Or.inr hγ.le)
      have htend_r : Tendsto (fun v : I × ℝ ↦ (C : ℝ) * dist v u ^ (γ : ℝ)) (𝓝 u) (𝓝 0) := by
        simpa [dist_self, Real.zero_rpow hγ.ne'] using hcont_r.tendsto u
      obtain ⟨r₂, hr₂, hr₂_lt⟩ := Metric.tendsto_nhds_nhds.mp htend_r ε hε
      refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun v hv ↦ ?_⟩
      have hv_U : v ∈ U k := hr₁_sub (lt_of_lt_of_le hv (min_le_left r₁ r₂))
      have hlt := hr₂_lt (lt_of_lt_of_le hv (min_le_right r₁ r₂))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg C)
        (Real.rpow_nonneg dist_nonneg _))] at hlt
      rw [Real.dist_eq]
      exact (hholder_U v hv_U u huk).trans_lt hlt
    · simpa only [Zfun, ite_eq_right hω] using continuous_const
  have hZ_S₀ (ω : Ω) : ∀ u ∈ S₀, Zfun ω u.1 u.2 = 0 := by
    intro u hu
    by_cases hω : ω ∈ G
    · obtain ⟨k, huk⟩ := hU_cover u
      obtain ⟨C, hC⟩ := hω.1 k
      have hev : ∀ᶠ m in atTop, seq u m ∈ Dk k :=
        ((hseq_tendsto u).eventually ((hU_isOpen k).mem_nhds huk)).mono fun m hm ↦
          ⟨hseq_mem u m, hUK k hm⟩
      have hu_Dk : u ∈ Dk k := ⟨Or.inr hu, hUK k huk⟩
      have hle_ev : ∀ᶠ m in atTop,
          |X' (seq u m) ω - X' u ω| ≤ (C : ℝ) * dist (seq u m) u ^ (γ : ℝ) :=
        hev.mono fun m hm ↦ hC _ hm _ hu_Dk
      have h_lhs : Tendsto (fun m ↦ |X' (seq u m) ω - X' u ω|) atTop
          (𝓝 |Zfun ω u.1 u.2 - X' u ω|) :=
        ((hZ_tendsto hω u).sub tendsto_const_nhds).abs
      have h_rhs : Tendsto (fun m ↦ (C : ℝ) * dist (seq u m) u ^ (γ : ℝ)) atTop (𝓝 0) := by
        simpa [dist_self, Real.zero_rpow hγ.ne'] using
          (tendsto_const_nhds.mul
            (((hseq_tendsto u).dist tendsto_const_nhds).rpow_const (Or.inr hγ.le)) :
            Tendsto (fun m ↦ (C : ℝ) * dist (seq u m) u ^ (γ : ℝ)) atTop
              (𝓝 ((C : ℝ) * dist u u ^ (γ : ℝ))))
      have hle0 : |Zfun ω u.1 u.2 - X' u ω| ≤ 0 := le_of_tendsto_of_tendsto h_lhs h_rhs hle_ev
      have h_eq : Zfun ω u.1 u.2 = X' u ω := sub_eq_zero.mp (abs_nonpos_iff.mp hle0)
      exact h_eq.trans (hω.2 u hu)
    · simp only [Zfun, ite_eq_right hω]
  have hZ_mod (t : I) (x : ℝ) : (fun ω ↦ Zfun ω t x) =ᵐ[μ] X t.1 x := by
    obtain ⟨k, huk⟩ := hU_cover (t, x)
    have : Countable (Dk k) := (hDk_count k).to_subtype
    have hD_eq : ∀ᵐ ω ∂μ, ∀ v : Dk k,
        X' v.1 ω = Yk k (⟨v.1.1.1, v.2.2.1⟩, ⟨v.1.2, v.2.2.2⟩) ω :=
      ae_all_iff.mpr fun v ↦
        (hX'_ae v.1).symm.trans (hYk_mod k (⟨v.1.1.1, v.2.2.1⟩, ⟨v.1.2, v.2.2.2⟩))
    have h_pt : (fun ω ↦ Yk k (⟨t.1, (hUK k huk).1⟩, ⟨x, (hUK k huk).2⟩) ω) =ᵐ[μ] X t.1 x :=
      (hYk_mod k (⟨t.1, (hUK k huk).1⟩, ⟨x, (hUK k huk).2⟩)).symm
    filter_upwards [hG_ae, hD_eq, h_pt] with ω hω hω_D hω_pt
    have hev : ∀ᶠ m in atTop, seq (t, x) m ∈ Dk k :=
      ((hseq_tendsto (t, x)).eventually ((hU_isOpen k).mem_nhds huk)).mono fun m hm ↦
        ⟨hseq_mem (t, x) m, hUK k hm⟩
    let p₀ : Icc (a k) (b k) × Icc (-((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ) :=
      (⟨t.1, (hUK k huk).1⟩, ⟨x, (hUK k huk).2⟩)
    let qseq : ℕ → Icc (a k) (b k) × Icc (-((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ) := fun m ↦
      if hm : seq (t, x) m ∈ Dk k then (⟨(seq (t, x) m).1.1, hm.2.1⟩, ⟨(seq (t, x) m).2, hm.2.2⟩)
      else p₀
    have hqseq_tend : Tendsto qseq atTop (𝓝 p₀) := by
      rw [Prod.tendsto_iff, tendsto_subtype_rng, tendsto_subtype_rng]
      refine ⟨?_, ?_⟩
      · have h1 : Tendsto (fun m ↦ (seq (t, x) m).1.1) atTop (𝓝 t.1) :=
          ((continuous_subtype_val.comp continuous_fst).tendsto (t, x)).comp (hseq_tendsto (t, x))
        exact h1.congr' (hev.mono fun m hm ↦ by simp [qseq, hm])
      · have h2 : Tendsto (fun m ↦ (seq (t, x) m).2) atTop (𝓝 x) :=
          (continuous_snd.tendsto (t, x)).comp (hseq_tendsto (t, x))
        exact h2.congr' (hev.mono fun m hm ↦ by simp [qseq, hm])
    have hYk_tend : Tendsto (fun m ↦ Yk k (qseq m) ω) atTop (𝓝 (Yk k p₀ ω)) :=
      ((hYk_cont k ω).tendsto p₀).comp hqseq_tend
    have hX'_tend : Tendsto (fun m ↦ Yk k (qseq m) ω) atTop (𝓝 (Zfun ω t x)) := by
      refine (hZ_tendsto hω (t, x)).congr' (hev.mono fun m hm ↦ ?_)
      simp only [qseq, dite_eq_left hm]
      exact hω_D ⟨seq (t, x) m, hm⟩
    exact (tendsto_nhds_unique hX'_tend hYk_tend).trans hω_pt
  exact ⟨Zfun, hZ_meas, hZ_cont, hZ_S₀, hZ_mod⟩

end Helpers

/-! ### Borel-measurable continuous modifications on `[0, T] × ℝ` -/

section IccModification

private lemma exists_measurable_continuous_modification_Icc_aux
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T p q₁ q₂ : ℝ} (hT : 0 ≤ T) (hp : 0 < p) (hq₁ : 2 < q₁) (hq₂ : 2 < q₂)
    {X : ℝ → ℝ → Ω → ℝ}
    (hmeas : ∀ t ∈ Icc 0 T, ∀ x : ℝ, AEStronglyMeasurable (X t x) μ)
    (hint : ∀ R : ℕ, 1 ≤ R → ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T,
      ∀ x₁ ∈ Icc (-(R : ℝ)) R, ∀ x₂ ∈ Icc (-(R : ℝ)) R,
        Integrable (fun ω ↦ |X t₁ x₁ ω - X t₂ x₂ ω| ^ p) μ)
    (hmom : ∀ R : ℕ, 1 ≤ R → ∃ C : ℝ, 0 ≤ C ∧ ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T,
      ∀ x₁ ∈ Icc (-(R : ℝ)) R, ∀ x₂ ∈ Icc (-(R : ℝ)) R,
        ∫ ω, |X t₁ x₁ ω - X t₂ x₂ ω| ^ p ∂μ ≤ C * (|t₁ - t₂| ^ q₁ + |x₁ - x₂| ^ q₂))
    {S₀ : Set (Icc (0 : ℝ) T × ℝ)} (hS₀_count : S₀.Countable)
    (hS₀_zero : ∀ u ∈ S₀, (fun ω ↦ X u.1.1 u.2 ω) =ᵐ[μ] 0) :
    ∃ Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ)),
      Measurable Z ∧
      (∀ ω, ∀ u ∈ S₀, Z ω u.1 u.2 = 0) ∧
      ∀ (t : Icc (0 : ℝ) T) (x : ℝ), (fun ω ↦ Z ω t x) =ᵐ[μ] X t.1 x := by
  obtain ⟨Y, hY_mod, _, hY_cont, hY_hold, _⟩ :=
    exists_continuous_modification_Icc_prod_real_of_anisotropic_moment_bound
      hT hp hq₁ hq₂ hmeas hint hmom
  have hq_sub : 0 < min q₁ q₂ - 2 := sub_pos.mpr (lt_min hq₁ hq₂)
  have hgap : 0 < (min q₁ q₂ - 2) / p := div_pos hq_sub hp
  set γ : ℝ≥0 := ((min q₁ q₂ - 2) / (2 * p)).toNNReal
  have hγ_nn : 0 ≤ (min q₁ q₂ - 2) / (2 * p) := by positivity
  have hγ_pos : 0 < (γ : ℝ) := by
    rw [Real.coe_toNNReal _ hγ_nn]
    positivity
  have hγ_lt : (γ : ℝ) < (min q₁ q₂ - 2) / p := by
    rw [Real.coe_toNNReal _ hγ_nn]
    have h2 : (min q₁ q₂ - 2) / (2 * p) = ((min q₁ q₂ - 2) / p) / 2 := by ring
    linarith
  obtain ⟨Zfun, hZ_meas, hZ_cont, hZ_S₀, hZ_ae⟩ :=
    exists_measurable_continuous_modification_of_cover
      (I := Icc (0 : ℝ) T) (a := fun _ ↦ 0) (b := fun _ ↦ T)
      (U_t := fun _ ↦ univ) (fun _ ↦ isOpen_univ) (fun _ _ _ ↦ Subset.rfl)
      (fun _ t _ ↦ t.2) (iUnion_const _) hS₀_count hγ_pos hmeas hS₀_zero (fun k ↦ by
        refine ⟨fun u ω ↦ Y u.1.1 u.2.1 ω,
          isModification_iff.mpr fun u ↦ hY_mod u.1.1 u.1.2 u.2.1,
          fun ω ↦ (hY_cont ω).comp (Continuous.prodMk
            (Continuous.subtype_mk (continuous_subtype_val.comp continuous_fst) _)
            (continuous_subtype_val.comp continuous_snd)),
          fun ω ↦ ?_⟩
        obtain ⟨C, hC⟩ := hY_hold ω γ hγ_pos hγ_lt ((k + 1 : ℕ) : ℝ) (by positivity)
        refine ⟨C, fun u v ↦ ?_⟩
        have hed : edist ((u.1.1, u.2.1) : ℝ × ℝ) (v.1.1, v.2.1) = edist u v := by
          simp [Prod.edist_eq, Subtype.edist_eq]
        simpa [hed] using hC (u.1.1, u.2.1) ⟨u.1.2, u.2.2⟩ (v.1.1, v.2.1) ⟨v.1.2, v.2.2⟩)
  let Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ)) := fun ω ↦
    ContinuousMap.curry ⟨fun u : Icc (0 : ℝ) T × ℝ ↦ Zfun ω u.1 u.2, hZ_cont ω⟩
  refine ⟨Z, ?_, hZ_S₀, hZ_ae⟩
  rw [ContinuousMap.measurable_iff_eval]
  intro t
  rw [ContinuousMap.measurable_iff_eval]
  intro x
  exact hZ_meas t x

/-- **Borel-Measurable Continuous Modification on `[0, T] × ℝ`**:
given `0 ≤ T`, `0 < p`, `2 < q₁`, `2 < q₂`, and a coordinatewise `AEStronglyMeasurable` process
`X : ℝ → ℝ → Ω → ℝ` satisfying anisotropic `p`-th increment moment bounds on every compact
rectangle `[0, T] × [-R, R]` (`R : ℕ`, `1 ≤ R`), there exists a strictly Borel-measurable
`C(Icc 0 T, C(ℝ, ℝ))`-valued modification `Z` of `X` on `[0, T] × ℝ`. -/
theorem exists_measurable_continuous_modification_Icc
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {T p q₁ q₂ : ℝ} (hT : 0 ≤ T) (hp : 0 < p) (hq₁ : 2 < q₁) (hq₂ : 2 < q₂)
    {X : ℝ → ℝ → Ω → ℝ}
    (hmeas : ∀ t ∈ Icc 0 T, ∀ x : ℝ, AEStronglyMeasurable (X t x) μ)
    (hint : ∀ R : ℕ, 1 ≤ R → ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T,
      ∀ x₁ ∈ Icc (-(R : ℝ)) R, ∀ x₂ ∈ Icc (-(R : ℝ)) R,
        Integrable (fun ω ↦ |X t₁ x₁ ω - X t₂ x₂ ω| ^ p) μ)
    (hmom : ∀ R : ℕ, 1 ≤ R → ∃ C : ℝ, 0 ≤ C ∧ ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T,
      ∀ x₁ ∈ Icc (-(R : ℝ)) R, ∀ x₂ ∈ Icc (-(R : ℝ)) R,
        ∫ ω, |X t₁ x₁ ω - X t₂ x₂ ω| ^ p ∂μ ≤ C * (|t₁ - t₂| ^ q₁ + |x₁ - x₂| ^ q₂)) :
    ∃ Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ)),
      Measurable Z ∧ ∀ (t : Icc (0 : ℝ) T) (x : ℝ), (fun ω ↦ Z ω t x) =ᵐ[μ] X t.1 x := by
  obtain ⟨Z, hZ_meas, _, hZ_ae⟩ :=
    exists_measurable_continuous_modification_Icc_aux hT hp hq₁ hq₂ hmeas hint hmom
      (S₀ := ∅) countable_empty (fun _ h ↦ False.elim h)
  exact ⟨Z, hZ_meas, hZ_ae⟩

/-- **Borel-Measurable Continuous Modification on `[0, T] × ℝ` with Exact Zero Initial Condition**:
under the hypotheses of `exists_measurable_continuous_modification_Icc` together with
`∀ x : ℝ, X 0 x =ᵐ[μ] 0`, there exists a strictly Borel-measurable `C(Icc 0 T, C(ℝ, ℝ))`-valued
modification `Z` of `X` satisfying `Z ω ⟨0, left_mem_Icc.mpr hT⟩ x = 0` for every `ω : Ω` and
every `x : ℝ`. -/
theorem exists_measurable_continuous_modification_Icc_zero_init
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {T p q₁ q₂ : ℝ} (hT : 0 ≤ T) (hp : 0 < p) (hq₁ : 2 < q₁) (hq₂ : 2 < q₂)
    {X : ℝ → ℝ → Ω → ℝ}
    (hmeas : ∀ t ∈ Icc 0 T, ∀ x : ℝ, AEStronglyMeasurable (X t x) μ)
    (hint : ∀ R : ℕ, 1 ≤ R → ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T,
      ∀ x₁ ∈ Icc (-(R : ℝ)) R, ∀ x₂ ∈ Icc (-(R : ℝ)) R,
        Integrable (fun ω ↦ |X t₁ x₁ ω - X t₂ x₂ ω| ^ p) μ)
    (hmom : ∀ R : ℕ, 1 ≤ R → ∃ C : ℝ, 0 ≤ C ∧ ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T,
      ∀ x₁ ∈ Icc (-(R : ℝ)) R, ∀ x₂ ∈ Icc (-(R : ℝ)) R,
        ∫ ω, |X t₁ x₁ ω - X t₂ x₂ ω| ^ p ∂μ ≤ C * (|t₁ - t₂| ^ q₁ + |x₁ - x₂| ^ q₂))
    (h0 : ∀ x : ℝ, X 0 x =ᵐ[μ] 0) :
    ∃ Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ)),
      Measurable Z ∧
      (∀ ω (x : ℝ), Z ω ⟨0, left_mem_Icc.mpr hT⟩ x = 0) ∧
      ∀ (t : Icc (0 : ℝ) T) (x : ℝ), (fun ω ↦ Z ω t x) =ᵐ[μ] X t.1 x := by
  let t₀ : Icc (0 : ℝ) T := ⟨0, left_mem_Icc.mpr hT⟩
  obtain ⟨Q, hQ_count, hQ_dense⟩ := TopologicalSpace.exists_countable_dense ℝ
  let S₀ : Set (Icc (0 : ℝ) T × ℝ) := {t₀} ×ˢ Q
  have hS₀_count : S₀.Countable := (countable_singleton t₀).prod hQ_count
  have hS₀_zero : ∀ u ∈ S₀, (fun ω ↦ X u.1.1 u.2 ω) =ᵐ[μ] 0 := by
    intro u hu
    rw [show u.1 = t₀ from hu.1]
    exact h0 u.2
  obtain ⟨Z, hZ_meas, hZ_S₀, hZ_ae⟩ :=
    exists_measurable_continuous_modification_Icc_aux hT hp hq₁ hq₂ hmeas hint hmom
      hS₀_count hS₀_zero
  refine ⟨Z, hZ_meas, fun ω x ↦ ?_, hZ_ae⟩
  have heq : (Z ω t₀ : ℝ → ℝ) = 0 :=
    Continuous.ext_on hQ_dense (Z ω t₀).continuous continuous_const
      fun q hq ↦ hZ_S₀ ω (t₀, q) ⟨rfl, hq⟩
  exact congrFun heq x

end IccModification

/-! ### Borel-measurable continuous modification on `(0, T] × ℝ` -/

section IocModification

/-- **Borel-Measurable Continuous Modification on `(0, T] × ℝ`**:
given `0 < T`, `0 < p`, `2 < q₁`, `2 < q₂`, and a coordinatewise `AEStronglyMeasurable` process
`X : ℝ → ℝ → Ω → ℝ` on `(0, T] × ℝ` satisfying anisotropic `p`-th increment moment bounds on
every exhausting compact rectangle `[T / (k + 2), T] × [-(k + 1), k + 1]` (`k : ℕ`), there
exists a strictly Borel-measurable `C(Ioc 0 T, C(ℝ, ℝ))`-valued modification `Z` of `X` on
`(0, T] × ℝ`. -/
theorem exists_measurable_continuous_modification_Ioc
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {T p q₁ q₂ : ℝ} (hT : 0 < T) (hp : 0 < p) (hq₁ : 2 < q₁) (hq₂ : 2 < q₂)
    {X : ℝ → ℝ → Ω → ℝ}
    (hmeas : ∀ t ∈ Ioc 0 T, ∀ x : ℝ, AEStronglyMeasurable (X t x) μ)
    (hint : ∀ k : ℕ, ∀ t₁ ∈ Icc (T / ((k : ℝ) + 2)) T, ∀ t₂ ∈ Icc (T / ((k : ℝ) + 2)) T,
      ∀ x₁ ∈ Icc (-((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ),
      ∀ x₂ ∈ Icc (-((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ),
        Integrable (fun ω ↦ |X t₁ x₁ ω - X t₂ x₂ ω| ^ p) μ)
    (hmom : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ t₁ ∈ Icc (T / ((k : ℝ) + 2)) T, ∀ t₂ ∈ Icc (T / ((k : ℝ) + 2)) T,
      ∀ x₁ ∈ Icc (-((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ),
      ∀ x₂ ∈ Icc (-((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ),
        ∫ ω, |X t₁ x₁ ω - X t₂ x₂ ω| ^ p ∂μ ≤ C * (|t₁ - t₂| ^ q₁ + |x₁ - x₂| ^ q₂)) :
    ∃ Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ)),
      Measurable Z ∧ ∀ (t : Ioc (0 : ℝ) T) (x : ℝ), (fun ω ↦ Z ω t x) =ᵐ[μ] X t.1 x := by
  let a : ℕ → ℝ := fun k ↦ T / ((k : ℝ) + 2)
  let b : ℕ → ℝ := fun _ ↦ T
  let U_t : ℕ → Set (Ioc (0 : ℝ) T) := fun k ↦ {t | a k < t.1}
  have ha_pos (k : ℕ) : 0 < a k := div_pos hT (by positivity)
  have hab (k : ℕ) : a k ≤ b k := by
    simpa [a, b] using div_le_self hT.le (by linarith : (1 : ℝ) ≤ (k : ℝ) + 2)
  have hU_open (k : ℕ) : IsOpen (U_t k) := isOpen_lt continuous_const continuous_subtype_val
  have hU_mono ⦃k m : ℕ⦄ (hkm : k ≤ m) : U_t k ⊆ U_t m := fun t ht ↦
    lt_of_le_of_lt (div_le_div_of_nonneg_left hT.le (by positivity) (by gcongr)) ht
  have hU_sub (k : ℕ) (t : Ioc (0 : ℝ) T) (ht : t ∈ U_t k) : t.1 ∈ Icc (a k) (b k) :=
    ⟨ht.le, t.2.2⟩
  have hU_cov : ⋃ k, U_t k = univ := by
    refine eq_univ_iff_forall.mpr fun t ↦ mem_iUnion.mpr ?_
    obtain ⟨k, hk⟩ := exists_nat_gt (T / t.1)
    refine ⟨k, ?_⟩
    have hlt : T / t.1 < (k : ℝ) + 2 := hk.trans (by linarith)
    exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 2)).mpr
      ((div_lt_iff₀ t.2.1).mp hlt |>.trans_eq (mul_comm _ _))
  have hq : 2 < min q₁ q₂ := lt_min hq₁ hq₂
  have hq_sub : 0 < min q₁ q₂ - 2 := sub_pos.mpr hq
  have hgap : 0 < (min q₁ q₂ - 2) / p := div_pos hq_sub hp
  set γ : ℝ≥0 := ((min q₁ q₂ - 2) / (2 * p)).toNNReal
  have hγ_nn : 0 ≤ (min q₁ q₂ - 2) / (2 * p) := by positivity
  have hγ_pos : 0 < (γ : ℝ) := by
    rw [Real.coe_toNNReal _ hγ_nn]
    positivity
  have hγ_lt : (γ : ℝ) < (min q₁ q₂ - 2) / p := by
    rw [Real.coe_toNNReal _ hγ_nn]
    have h2 : (min q₁ q₂ - 2) / (2 * p) = ((min q₁ q₂ - 2) / p) / 2 := by ring
    linarith
  obtain ⟨Zfun, hZ_meas, hZ_cont, _, hZ_ae⟩ :=
    exists_measurable_continuous_modification_of_cover
      (I := Ioc (0 : ℝ) T) (a := a) (b := b)
      hU_open hU_mono hU_sub hU_cov (S₀ := ∅) countable_empty hγ_pos hmeas
      (fun _ h ↦ False.elim h) (fun k ↦ by
        have hcd : (-((k + 1 : ℕ) : ℝ)) ≤ ((k + 1 : ℕ) : ℝ) := by
          have : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by positivity
          linarith
        have hIcc_sub : Icc (a k) (b k) ⊆ Ioc 0 T := fun t ht ↦ ⟨(ha_pos k).trans_le ht.1, ht.2⟩
        obtain ⟨M_k, hXk⟩ := isAEKolmogorovProcess_rect_of_anisotropic_bound (hab k) hcd hp hq₁ hq₂
          (fun t ht x _ ↦ hmeas t (hIcc_sub ht) x) (hint k) (hmom k)
        obtain ⟨Yk, hmod, hcont, hhold, _⟩ :=
          hXk.exists_holderModification_rect (hab k) hcd hq
        exact ⟨Yk, hmod, hcont, fun ω ↦ hhold ω γ hγ_pos hγ_lt⟩)
  let Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) := fun ω ↦
    ContinuousMap.curry ⟨fun u : Ioc (0 : ℝ) T × ℝ ↦ Zfun ω u.1 u.2, hZ_cont ω⟩
  refine ⟨Z, ?_, hZ_ae⟩
  rw [ContinuousMap.measurable_iff_eval]
  intro t
  rw [ContinuousMap.measurable_iff_eval]
  intro x
  exact hZ_meas t x

end IocModification

/-! ### Joint space-time-probability measurability and `L²`-adaptedness helpers -/

section JointMeasurabilityAndAdaptedness

/-- Joint space-time-probability measurability of `(t, x, ω) ↦ Z ω t x` extended by `0` outside
`t ∈ [0, T]`, for any measurable `Z : Ω → C(Icc 0 T, C(ℝ, ℝ))`. -/
theorem measurable_uncurry_eval_Icc {Ω : Type*} [MeasurableSpace Ω] {T : ℝ}
    {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))} (hZ : Measurable Z) :
    Measurable (fun p : (ℝ × ℝ) × Ω ↦
      if h : p.1.1 ∈ Icc (0 : ℝ) T then Z p.2 ⟨p.1.1, h⟩ p.1.2 else 0) := by
  by_cases hT : (0 : ℝ) ≤ T
  · let clamp : ℝ → Icc (0 : ℝ) T := fun s ↦ ⟨if s ∈ Icc (0 : ℝ) T then s else 0, by
      split_ifs with h <;> [exact h; exact left_mem_Icc.mpr hT]⟩
    have hclamp : Measurable clamp :=
      (Measurable.ite measurableSet_Icc measurable_id measurable_const).subtype_mk
    have heval : Continuous (fun q : C(Icc (0 : ℝ) T, C(ℝ, ℝ)) × (Icc (0 : ℝ) T × ℝ) ↦
        q.1 q.2.1 q.2.2) :=
      continuous_eval.comp (Continuous.prodMk
        (continuous_eval.comp (Continuous.prodMk continuous_fst
          (continuous_fst.comp continuous_snd)))
        (continuous_snd.comp continuous_snd))
    have hcomp : Measurable (fun p : (ℝ × ℝ) × Ω ↦
        Z p.2 (clamp p.1.1) p.1.2) :=
      heval.measurable.comp (Measurable.prodMk (hZ.comp measurable_snd)
        (Measurable.prodMk (hclamp.comp (measurable_fst.comp measurable_fst))
          (measurable_snd.comp measurable_fst)))
    have hset : MeasurableSet {p : (ℝ × ℝ) × Ω | p.1.1 ∈ Icc (0 : ℝ) T} :=
      measurableSet_Icc.preimage (measurable_fst.comp measurable_fst)
    have hfun : (fun p : (ℝ × ℝ) × Ω ↦
          if h : p.1.1 ∈ Icc (0 : ℝ) T then Z p.2 ⟨p.1.1, h⟩ p.1.2 else 0) =
        fun p : (ℝ × ℝ) × Ω ↦
          if p.1.1 ∈ Icc (0 : ℝ) T then Z p.2 (clamp p.1.1) p.1.2 else 0 := by
      ext p; by_cases hp : p.1.1 ∈ Icc (0 : ℝ) T
      · simp only [hp, ↓reduceDIte, ↓reduceIte, clamp]
      · simp only [hp, ↓reduceDIte, ↓reduceIte]
    rw [hfun]
    exact Measurable.ite hset hcomp measurable_const
  · have heq : (fun p : (ℝ × ℝ) × Ω ↦
        if h : p.1.1 ∈ Icc (0 : ℝ) T then Z p.2 ⟨p.1.1, h⟩ p.1.2 else 0) = 0 := by
      ext p
      have hn : ¬ p.1.1 ∈ Icc (0 : ℝ) T := fun h ↦ hT (h.1.trans h.2)
      simp [hn]
    rw [heq]
    exact measurable_zero

/-- Joint space-time-probability measurability of `(t, x, ω) ↦ Z ω t x` extended by `0` outside
`t ∈ (0, T]`, for any measurable `Z : Ω → C(Ioc 0 T, C(ℝ, ℝ))`. -/
theorem measurable_uncurry_eval_Ioc {Ω : Type*} [MeasurableSpace Ω] {T : ℝ}
    {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))} (hZ : Measurable Z) :
    Measurable (fun p : (ℝ × ℝ) × Ω ↦
      if h : p.1.1 ∈ Ioc (0 : ℝ) T then Z p.2 ⟨p.1.1, h⟩ p.1.2 else 0) := by
  by_cases hT : (0 : ℝ) < T
  · let clamp : ℝ → Ioc (0 : ℝ) T := fun s ↦ ⟨if s ∈ Ioc (0 : ℝ) T then s else T, by
      split_ifs with h <;> [exact h; exact right_mem_Ioc.mpr hT]⟩
    have hclamp : Measurable clamp :=
      (Measurable.ite measurableSet_Ioc measurable_id measurable_const).subtype_mk
    have heval : Continuous (fun q : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) × (Ioc (0 : ℝ) T × ℝ) ↦
        q.1 q.2.1 q.2.2) :=
      continuous_eval.comp (Continuous.prodMk
        (continuous_eval.comp (Continuous.prodMk continuous_fst
          (continuous_fst.comp continuous_snd)))
        (continuous_snd.comp continuous_snd))
    have hcomp : Measurable (fun p : (ℝ × ℝ) × Ω ↦
        Z p.2 (clamp p.1.1) p.1.2) :=
      heval.measurable.comp (Measurable.prodMk (hZ.comp measurable_snd)
        (Measurable.prodMk (hclamp.comp (measurable_fst.comp measurable_fst))
          (measurable_snd.comp measurable_fst)))
    have hset : MeasurableSet {p : (ℝ × ℝ) × Ω | p.1.1 ∈ Ioc (0 : ℝ) T} :=
      measurableSet_Ioc.preimage (measurable_fst.comp measurable_fst)
    have hfun : (fun p : (ℝ × ℝ) × Ω ↦
          if h : p.1.1 ∈ Ioc (0 : ℝ) T then Z p.2 ⟨p.1.1, h⟩ p.1.2 else 0) =
        fun p : (ℝ × ℝ) × Ω ↦
          if p.1.1 ∈ Ioc (0 : ℝ) T then Z p.2 (clamp p.1.1) p.1.2 else 0 := by
      ext p; by_cases hp : p.1.1 ∈ Ioc (0 : ℝ) T
      · simp only [hp, ↓reduceDIte, ↓reduceIte, clamp]
      · simp only [hp, ↓reduceDIte, ↓reduceIte]
    rw [hfun]
    exact Measurable.ite hset hcomp measurable_const
  · have heq : (fun p : (ℝ × ℝ) × Ω ↦
        if h : p.1.1 ∈ Ioc (0 : ℝ) T then Z p.2 ⟨p.1.1, h⟩ p.1.2 else 0) = 0 := by
      ext p
      have hn : ¬ p.1.1 ∈ Ioc (0 : ℝ) T := fun h ↦ hT (h.1.trans_le h.2)
      simp [hn]
    rw [heq]
    exact measurable_zero

/-- Preservation of almost-sure `m`-measurability under `L²(μ)` convergence of random variables. -/
theorem exists_adapted_of_tendsto_L2 {Ω : Type*}
    {m : MeasurableSpace Ω} {μ : Measure Ω} {X : ℕ → Ω → ℝ} {Z : Ω → ℝ}
    (hX : ∀ n, MemLp (X n) 2 μ) (hZ : MemLp Z 2 μ)
    (htend : Tendsto (fun n ↦ ∫ ω, (X n ω - Z ω) ^ 2 ∂μ) atTop (𝓝 0))
    (had : ∀ n, ∃ Y, Measurable[m] Y ∧ X n =ᵐ[μ] Y) :
    ∃ Y, Measurable[m] Y ∧ Z =ᵐ[μ] Y := by
  have hmeas_tend : TendstoInMeasure μ X atTop Z := by
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    have hε2_pos : 0 < ENNReal.ofReal (ε ^ 2) := ENNReal.ofReal_pos.mpr (sq_pos_of_pos hε)
    have h_bound (n : ℕ) : μ {ω | ε ≤ dist (X n ω) (Z ω)} ≤
        ENNReal.ofReal (∫ ω, (X n ω - Z ω) ^ 2 ∂μ) / ENNReal.ofReal (ε ^ 2) := by
      let f : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal ((X n ω - Z ω) ^ 2)
      have hf_meas : AEMeasurable f μ :=
        (((hX n).sub hZ).aestronglyMeasurable.aemeasurable.pow_const 2).ennreal_ofReal
      have hf_eq : ∫⁻ ω, f ω ∂μ = ENNReal.ofReal (∫ ω, (X n ω - Z ω) ^ 2 ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal ((hX n).sub hZ).integrable_sq
          (Eventually.of_forall fun _ ↦ sq_nonneg _)).symm
      have hsub : {ω | ε ≤ dist (X n ω) (Z ω)} ⊆ {ω | ENNReal.ofReal (ε ^ 2) ≤ f ω} := by
        intro ω hω
        rw [mem_ofPred_eq, Real.dist_eq] at hω
        refine ENNReal.ofReal_le_ofReal ?_
        have hsq : ε ^ 2 ≤ |X n ω - Z ω| ^ 2 := by nlinarith
        simpa only [sq_abs] using hsq
      refine (measure_mono hsub).trans ?_
      have hmk := meas_ge_le_lintegral_div hf_meas hε2_pos.ne' ENNReal.ofReal_ne_top
      rwa [hf_eq] at hmk
    have hrhs : Tendsto (fun n ↦ ENNReal.ofReal (∫ ω, (X n ω - Z ω) ^ 2 ∂μ) /
        ENNReal.ofReal (ε ^ 2)) atTop (𝓝 0) := by
      simp_rw [div_eq_mul_inv]
      have ht := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal htend)
        (Or.inr (ENNReal.inv_ne_top.mpr hε2_pos.ne'))
      simpa [ENNReal.ofReal_zero] using ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
      (fun _ ↦ bot_le) h_bound
  obtain ⟨ns, _, hns_ae⟩ := hmeas_tend.exists_seq_tendsto_ae
  choose Y_seq hY_meas hY_ae using had
  have hae_eq : ∀ᵐ ω ∂μ, ∀ k : ℕ, X (ns k) ω = Y_seq (ns k) ω :=
    ae_all_iff.mpr fun k ↦ hY_ae (ns k)
  let Y : Ω → ℝ := fun ω ↦ (limsup (fun k ↦ (Y_seq (ns k) ω : EReal)) atTop).toReal
  have hY_m : Measurable[m] Y := by
    have h1 : ∀ k : ℕ, Measurable[m] (fun ω ↦ (Y_seq (ns k) ω : EReal)) := fun k ↦
      measurable_coe_real_ereal.comp (hY_meas (ns k))
    exact measurable_ereal_toReal.comp (Measurable.limsup h1)
  refine ⟨Y, hY_m, ?_⟩
  filter_upwards [hns_ae, hae_eq] with ω hω_lim hω_eq
  have hY_lim : Tendsto (fun k ↦ Y_seq (ns k) ω) atTop (𝓝 (Z ω)) :=
    hω_lim.congr hω_eq
  have h_ereal : Tendsto (fun k ↦ (Y_seq (ns k) ω : EReal)) atTop (𝓝 (Z ω : EReal)) :=
    EReal.tendsto_coe.mpr hY_lim
  simp only [Y, h_ereal.limsup_eq, EReal.toReal_coe]

/-- Measurability of shifting a measurable `C(Icc 0 T, C(ℝ, ℝ))`-valued process by a
deterministic continuous path `f`. -/
theorem measurable_add_const_Icc {Ω : Type*} [MeasurableSpace Ω] {T : ℝ}
    {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))} (hZ : Measurable Z) (f : C(Icc (0 : ℝ) T, C(ℝ, ℝ))) :
    Measurable (fun ω ↦ f + Z ω) :=
  (continuous_const_add f).measurable.comp hZ

/-- Measurability of shifting a measurable `C(Ioc 0 T, C(ℝ, ℝ))`-valued process by a
deterministic continuous path `f`. -/
theorem measurable_add_const_Ioc {Ω : Type*} [MeasurableSpace Ω] {T : ℝ}
    {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))} (hZ : Measurable Z) (f : C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) :
    Measurable (fun ω ↦ f + Z ω) :=
  (continuous_const_add f).measurable.comp hZ

end JointMeasurabilityAndAdaptedness

/-! ### standard Lean axioms Non-Vacuity Witness -/

section StandardAxiomsWitness

/-- **standard Lean axioms Non-Vacuity Witness**: applying
`exists_measurable_continuous_modification_Icc` on
the nontrivial probability space `(ℝ, Measure.dirac 1)` to `X t x ω := ω * t + x` yields a
strictly Borel-measurable `C(Icc 0 1, C(ℝ, ℝ))`-valued modification. -/
theorem exists_measurable_continuous_modification_Icc_nontrivial :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (X : ℝ → ℝ → Ω → ℝ)
      (Z : Ω → C(Icc (0 : ℝ) 1, C(ℝ, ℝ))),
      (∃ t x ω₁ ω₂, X t x ω₁ ≠ X t x ω₂) ∧
      Measurable Z ∧
      ∀ (t : Icc (0 : ℝ) 1) (x : ℝ), (fun ω ↦ Z ω t x) =ᵐ[μ] X t.1 x := by
  let X : ℝ → ℝ → ℝ → ℝ := fun t x ω ↦ ω * t + x
  have hmeas : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : ℝ, AEStronglyMeasurable (X t x) (Measure.dirac 1) :=
    fun t _ x ↦ (by fun_prop : Continuous (X t x)).aestronglyMeasurable
  have hint : ∀ R : ℕ, 1 ≤ R → ∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1,
      ∀ x₁ ∈ Icc (-(R : ℝ)) R, ∀ x₂ ∈ Icc (-(R : ℝ)) R,
        Integrable (fun ω ↦ |X t₁ x₁ ω - X t₂ x₂ ω| ^ (3 : ℝ)) (Measure.dirac 1) :=
    fun _ _ _ _ _ _ _ _ _ _ ↦ integrable_dirac (by simp)
  have hmom : ∀ R : ℕ, 1 ≤ R → ∃ C : ℝ, 0 ≤ C ∧ ∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1,
      ∀ x₁ ∈ Icc (-(R : ℝ)) R, ∀ x₂ ∈ Icc (-(R : ℝ)) R,
        ∫ ω, |X t₁ x₁ ω - X t₂ x₂ ω| ^ (3 : ℝ) ∂(Measure.dirac 1) ≤
          C * (|t₁ - t₂| ^ (3 : ℝ) + |x₁ - x₂| ^ (3 : ℝ)) := by
    intro _ _
    refine ⟨4, by norm_num, fun t₁ _ t₂ _ x₁ _ x₂ _ ↦ ?_⟩
    rw [integral_dirac _ 1]
    simp only [X, one_mul]
    have htri : |(t₁ + x₁) - (t₂ + x₂)| ≤ |t₁ - t₂| + |x₁ - x₂| := by
      rw [show (t₁ + x₁) - (t₂ + x₂) = (t₁ - t₂) + (x₁ - x₂) by ring]
      exact abs_add_le _ _
    have hpow : |(t₁ + x₁) - (t₂ + x₂)| ^ (3 : ℝ) ≤ (|t₁ - t₂| + |x₁ - x₂|) ^ (3 : ℝ) :=
      Real.rpow_le_rpow (abs_nonneg _) htri (by norm_num)
    norm_cast at hpow ⊢
    have a_nn : 0 ≤ |t₁ - t₂| := abs_nonneg _
    have b_nn : 0 ≤ |x₁ - x₂| := abs_nonneg _
    nlinarith [sq_nonneg (|t₁ - t₂| - |x₁ - x₂|)]
  obtain ⟨Z, hZ_meas, hZ_ae⟩ := exists_measurable_continuous_modification_Icc (μ := Measure.dirac 1)
    zero_le_one (p := 3) (q₁ := 3) (q₂ := 3) (by norm_num) (by norm_num) (by norm_num)
    hmeas hint hmom
  refine ⟨ℝ, inferInstance, inferInstance, Measure.dirac 1, inferInstance, X, Z,
    ⟨1, 0, 0, 1, by simp [X]⟩, hZ_meas, hZ_ae⟩

end StandardAxiomsWitness

end ProbabilityTheory.SheCore
