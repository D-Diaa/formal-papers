module

public import PaperLib.Analysis.BanachLocalTheory.DorDualSeparation
public import PaperLib.MeasureTheory.Measure.Atomless

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.LocallyConvex.Basic
import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Dor's Disjointness Lemma in `L¹[0, 1]`

This module proves L. E. Dor's disjointness lemma (L. E. Dor, *On projections in `L₁`*,
Ann. of Math. **102** (1975), 463--474) for finite and countable sequences of functions in
`MeasureTheory.lpUnitInterval ℝ 1` (`L¹([0, 1]; ℝ)`):

If `(f_i)` satisfies `‖f_i‖₁ ≤ 1` for all `i` and `θ ∑ |a_i| ≤ ‖∑ a_i f_i‖₁` for all finite
scalar combinations, then there exist pairwise disjoint measurable subsets `A_i ⊆ [0, 1]` such that
`θ² ≤ ∫_{A_i} |f_i(t)| dt` for every `i`.

## Main declarations

- `MeasureTheory.dor_disjoint_sets_fin`: finite (`Fin n`) version of Dor's disjointness lemma on
  `MeasureTheory.lpUnitInterval ℝ 1`.
- `MeasureTheory.dor_disjoint_sets`: countable (`ℕ`) version of Dor's disjointness lemma on
  `MeasureTheory.lpUnitInterval ℝ 1`.
-/

public section

noncomputable section

open Filter Finset Function Set
open scoped BigOperators ENNReal NNReal Topology symmDiff

namespace MeasureTheory

section DorDisjointHelpers

private abbrev μIcc : Measure ℝ :=
  MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)

private theorem μIcc_univ : μIcc Set.univ = 1 := by
  simp [μIcc, Real.volume_Icc]

private instance instIsProbabilityMeasureμIcc : IsProbabilityMeasure μIcc :=
  ⟨μIcc_univ⟩

private instance instIsAtomlessμIcc : IsAtomless μIcc :=
  IsAtomless.restrict measurableSet_Icc

/-! ### Section 1: Indicator, density, and linear-algebra helpers -/

private lemma integrable_sum_finset {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ)
    (hg : ∀ i ∈ s, Integrable (g i) μIcc) :
    Integrable (fun t ↦ ∑ i ∈ s, g i t) μIcc := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s' hi ih =>
    have heq : (fun t ↦ ∑ j ∈ insert i s', g j t) = fun t ↦ g i t + ∑ j ∈ s', g j t := by
      ext t; exact Finset.sum_insert hi
    rw [heq]
    exact (hg i (Finset.mem_insert_self i s')).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma integral_sum_finset {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ)
    (hg : ∀ i ∈ s, Integrable (g i) μIcc) :
    ∫ t, (∑ i ∈ s, g i t) ∂μIcc = ∑ i ∈ s, ∫ t, g i t ∂μIcc := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s' hi ih =>
    have heq : (fun t ↦ ∑ j ∈ insert i s', g j t) = fun t ↦ g i t + ∑ j ∈ s', g j t := by
      ext t; exact Finset.sum_insert hi
    rw [heq, integral_add (hg i (Finset.mem_insert_self i s'))
      (integrable_sum_finset s' g fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)),
      Finset.sum_insert hi, ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)]

private lemma integrableOn_sum_finset {ι : Type*} (s : Finset ι) (E : Set ℝ) (g : ι → ℝ → ℝ)
    (hg : ∀ i ∈ s, IntegrableOn (g i) E μIcc) :
    IntegrableOn (fun t ↦ ∑ i ∈ s, g i t) E μIcc := by
  classical
  induction s using Finset.induction with
  | empty => exact integrableOn_zero
  | insert i s' hi ih =>
    have heq : (fun t ↦ ∑ j ∈ insert i s', g j t) = fun t ↦ g i t + ∑ j ∈ s', g j t := by
      ext t; exact Finset.sum_insert hi
    rw [heq]
    exact (hg i (Finset.mem_insert_self i s')).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma setIntegral_sum_finset {ι : Type*} (s : Finset ι) (E : Set ℝ) (g : ι → ℝ → ℝ)
    (hg : ∀ i ∈ s, IntegrableOn (g i) E μIcc) :
    ∫ t in E, (∑ i ∈ s, g i t) ∂μIcc = ∑ i ∈ s, ∫ t in E, g i t ∂μIcc := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s' hi ih =>
    have heq : (fun t ↦ ∑ j ∈ insert i s', g j t) = fun t ↦ g i t + ∑ j ∈ s', g j t := by
      ext t; exact Finset.sum_insert hi
    rw [heq, integral_add (hg i (Finset.mem_insert_self i s'))
      (integrableOn_sum_finset s' E g fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)),
      Finset.sum_insert hi, ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)]

private lemma integral_abs_coeFn_eq_norm (x : lpUnitInterval ℝ 1) :
    ∫ t, |(x : ℝ → ℝ) t| ∂μIcc = ‖x‖ := by
  simpa [Real.norm_eq_abs] using (L1.norm_eq_integral_norm x).symm

private lemma coeFn_abs_ae (x : lpUnitInterval ℝ 1) :
    ((|x| : lpUnitInterval ℝ 1) : ℝ → ℝ) =ᵐ[μIcc] fun t ↦ |(x : ℝ → ℝ) t| := by
  dsimp [μIcc]; exact Lp.coeFn_abs x

private lemma indicatorConstLp_coeFn_nonneg {s : Set ℝ} (hs : MeasurableSet s) :
    (0 : ℝ → ℝ) ≤ᵐ[μIcc]
      ⇑(indicatorConstLp (μ := μIcc) 1 hs (measure_ne_top μIcc s) (1 : ℝ)) := by
  filter_upwards [indicatorConstLp_coeFn (μ := μIcc) (p := 1) (hs := hs)
    (hμs := measure_ne_top μIcc s) (c := (1 : ℝ))] with t ht
  rw [Pi.zero_apply, ht]
  exact Set.indicator_nonneg (fun _ _ ↦ (zero_le_one : (0 : ℝ) ≤ 1)) t

private lemma integral_indicatorConstLp_one {s : Set ℝ} (hs : MeasurableSet s) :
    ∫ t, (indicatorConstLp (μ := μIcc) 1 hs (measure_ne_top μIcc s) (1 : ℝ)) t ∂μIcc =
      μIcc.real s := by
  have hae : (indicatorConstLp (μ := μIcc) 1 hs (measure_ne_top μIcc s) (1 : ℝ) : ℝ → ℝ) =ᵐ[μIcc]
      s.indicator (fun _ ↦ (1 : ℝ)) := indicatorConstLp_coeFn
  rw [integral_congr_ae hae, integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one]

private lemma indicatorConstLp_smul_one {s : Set ℝ} (hs : MeasurableSet s) (c : ℝ) :
    indicatorConstLp (μ := μIcc) 1 hs (measure_ne_top μIcc s) c =
      c • indicatorConstLp (μ := μIcc) 1 hs (measure_ne_top μIcc s) 1 := by
  apply Lp.ext
  filter_upwards [indicatorConstLp_coeFn (μ := μIcc) (p := 1) (hs := hs)
      (hμs := measure_ne_top μIcc s) (c := c),
    Lp.coeFn_smul c (indicatorConstLp (μ := μIcc) 1 hs (measure_ne_top μIcc s) (1 : ℝ)),
    indicatorConstLp_coeFn (μ := μIcc) (p := 1) (hs := hs)
      (hμs := measure_ne_top μIcc s) (c := (1 : ℝ))] with t hc hsm h1
  rw [hc, hsm, Pi.smul_apply, smul_eq_mul, h1]
  by_cases hts : t ∈ s <;> simp [hts]

private lemma ae_le_one_of_forall_setIntegral_le {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg : Integrable g μIcc)
    (hbound : ∀ s : Set ℝ, MeasurableSet s → ∫ t in s, g t ∂μIcc ≤ μIcc.real s) :
    g ≤ᵐ[μIcc] 1 := by
  let s : Set ℝ := {t | 1 < g t}
  have hs : MeasurableSet s := measurableSet_lt measurable_const hg_meas
  have hsub_nn : 0 ≤ᵐ[μIcc.restrict s] fun t ↦ g t - 1 := by
    filter_upwards [ae_restrict_mem hs] with t ht
    exact sub_nonneg.2 (le_of_lt ht)
  have hsub_int : Integrable (fun t ↦ g t - 1) (μIcc.restrict s) :=
    hg.integrableOn.sub (integrable_const 1)
  have hle_zero : ∫ t in s, (g t - 1) ∂μIcc ≤ 0 := by
    rw [integral_sub hg.integrableOn (integrable_const 1), setIntegral_const, smul_eq_mul,
      mul_one]
    exact sub_nonpos.2 (hbound s hs)
  have heq_zero : ∫ t in s, (g t - 1) ∂μIcc = 0 :=
    le_antisymm hle_zero (integral_nonneg_of_ae hsub_nn)
  have hae_sub : (fun t ↦ g t - 1) =ᵐ[μIcc.restrict s] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hsub_nn hsub_int).1 heq_zero
  rw [Filter.EventuallyEq, ae_restrict_iff' hs] at hae_sub
  filter_upwards [hae_sub] with t ht
  by_contra hgt
  have hts : t ∈ s := not_le.1 hgt
  have ht0 := ht hts
  simp only [Pi.zero_apply, sub_eq_zero] at ht0
  exact hts.ne' ht0

private lemma indicatorConstLp_iUnion_range {s : ℕ → Set ℝ} (hs : ∀ k, MeasurableSet (s k))
    (hdisj : Pairwise (Disjoint on s)) (N : ℕ) :
    indicatorConstLp (μ := μIcc) 1 (MeasurableSet.biUnion (Finset.countable_toSet (Finset.range N))
        fun k _ ↦ hs k) (measure_ne_top μIcc _) (1 : ℝ) =
      ∑ k ∈ Finset.range N,
        indicatorConstLp (μ := μIcc) 1 (hs k) (measure_ne_top μIcc _) 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hset : (⋃ k ∈ Finset.range (N + 1), s k) = (⋃ k ∈ Finset.range N, s k) ∪ s N := by
      ext x
      simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_union]
      exact ⟨fun ⟨k, hk, hxk⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.1 hk).elim
          (fun h ↦ Or.inl ⟨k, h, hxk⟩) (fun h ↦ Or.inr (h ▸ hxk)),
        fun h ↦ h.elim (fun ⟨k, h, hxk⟩ ↦ ⟨k, Nat.lt_succ_of_lt h, hxk⟩)
          (fun hxk ↦ ⟨N, Nat.lt_succ_self N, hxk⟩)⟩
    have hdisjN : Disjoint (⋃ k ∈ Finset.range N, s k) (s N) := by
      rw [Set.disjoint_iUnion_left]; intro k
      rw [Set.disjoint_iUnion_left]; intro hk
      rw [Finset.mem_range] at hk
      exact hdisj hk.ne
    have hm1 : MeasurableSet (⋃ k ∈ Finset.range N, s k) :=
      MeasurableSet.biUnion (Finset.countable_toSet (Finset.range N)) fun k _ ↦ hs k
    have hm2 : MeasurableSet (⋃ k ∈ Finset.range (N + 1), s k) :=
      MeasurableSet.biUnion (Finset.countable_toSet (Finset.range (N + 1))) fun k _ ↦ hs k
    have hind : indicatorConstLp (μ := μIcc) 1 hm2 (measure_ne_top μIcc _) (1 : ℝ) =
        indicatorConstLp (μ := μIcc) 1 (hm1.union (hs N)) (measure_ne_top μIcc _) (1 : ℝ) := by
      apply Lp.ext
      filter_upwards [indicatorConstLp_coeFn (μ := μIcc) (p := 1) (hs := hm2)
          (hμs := measure_ne_top μIcc _) (c := (1 : ℝ)),
        indicatorConstLp_coeFn (μ := μIcc) (p := 1) (hs := hm1.union (hs N))
          (hμs := measure_ne_top μIcc _) (c := (1 : ℝ))] with t ht1 ht2
      rw [ht1, ht2, hset]
    rw [hind, indicatorConstLp_disjoint_union hm1 (hs N) (measure_ne_top μIcc _)
      (measure_ne_top μIcc _) hdisjN (1 : ℝ), ih, Finset.sum_range_succ]

private lemma ofReal_sum_of_nonneg {ι : Type*} (s : Finset ι) {a : ι → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∑ i ∈ s, ENNReal.ofReal (a i) = ENNReal.ofReal (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s' hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      ih (fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)),
      ENNReal.ofReal_add (ha i (Finset.mem_insert_self i s'))
        (Finset.sum_nonneg fun j hj ↦ ha j (Finset.mem_insert_of_mem hj))]

/-! ### Section 2: Radon--Nikodym densities for elements of `dorDualSet` -/

private lemma exists_density_of_mem_dorDualSet {ι : Type*} [Countable ι]
    {f : ι → lpUnitInterval ℝ 1} {θ : ℝ} {φ : ι → WeakDual ℝ (lpUnitInterval ℝ 1)}
    (hφ : φ ∈ dorDualSet f θ) :
    ∃ h : ι → ℝ → ℝ, (∀ i, Measurable (h i)) ∧ (∀ i t, 0 ≤ h i t ∧ h i t ≤ 1) ∧
      (∀ i (x : lpUnitInterval ℝ 1), φ i x = ∫ t, h i t * (x : ℝ → ℝ) t ∂μIcc) ∧
      (∀ᵐ t ∂μIcc, Summable (fun i ↦ h i t) ∧ ∑' i, h i t ≤ 1) := by
  rcases hφ with ⟨hpos, hsum, _⟩
  let ν : ι → Measure ℝ := fun i ↦
    Measure.ofMeasurable
      (fun s hs ↦ ENNReal.ofReal (φ i (indicatorConstLp 1 hs (measure_ne_top μIcc s) 1)))
      (by simp)
      (by
        intro s hs hdisj
        let S : Set ℝ := ⋃ k, s k
        have hS : MeasurableSet S := MeasurableSet.iUnion hs
        let t : ℕ → Set ℝ := fun N ↦ ⋃ k ∈ Finset.range N, s k
        have ht : ∀ N, MeasurableSet (t N) := fun N ↦
          MeasurableSet.biUnion (Finset.countable_toSet (Finset.range N)) fun k _ ↦ hs k
        have ht_diff : ∀ N, t N ∆ S ⊆ ⋃ k ≥ N, s k := by
          intro N x hx
          rcases hx with ⟨hxt, hxS⟩ | ⟨hxS, hxt⟩
          · exfalso; apply hxS
            simp only [t, Set.mem_iUnion, Finset.mem_range] at hxt
            obtain ⟨k, _, hxk⟩ := hxt; exact Set.mem_iUnion.2 ⟨k, hxk⟩
          · simp only [S, Set.mem_iUnion] at hxS
            obtain ⟨k, hxk⟩ := hxS
            have hk_ge : N ≤ k := by
              by_contra hlt; apply hxt
              simp only [t, Set.mem_iUnion, Finset.mem_range]
              exact ⟨k, Nat.lt_of_not_le hlt, hxk⟩
            exact Set.mem_iUnion₂.2 ⟨k, hk_ge, hxk⟩
        have htend_meas : Tendsto (fun N ↦ μIcc (t N ∆ S)) atTop (𝓝 0) :=
          tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
            (tendsto_measure_biUnion_Ici_zero_of_pairwise_disjoint
              (fun k ↦ (hs k).nullMeasurableSet) hdisj)
            (fun _ ↦ zero_le) (fun N ↦ measure_mono (ht_diff N))
        have htend_lp : Tendsto
            (fun N ↦ indicatorConstLp (μ := μIcc) 1 (ht N) (measure_ne_top μIcc _) (1 : ℝ))
            atTop (𝓝 (indicatorConstLp (μ := μIcc) 1 hS (measure_ne_top μIcc _) (1 : ℝ))) :=
          tendsto_indicatorConstLp_set ENNReal.one_ne_top htend_meas
        have htend_phi : Tendsto
            (fun N ↦ ∑ k ∈ Finset.range N,
              φ i (indicatorConstLp (μ := μIcc) 1 (hs k) (measure_ne_top μIcc _) (1 : ℝ)))
            atTop
              (𝓝 (φ i (indicatorConstLp (μ := μIcc) 1 hS (measure_ne_top μIcc _) (1 : ℝ)))) := by
          have heq : ∀ N, ∑ k ∈ Finset.range N,
              φ i (indicatorConstLp (μ := μIcc) 1 (hs k) (measure_ne_top μIcc _) (1 : ℝ)) =
              φ i (indicatorConstLp (μ := μIcc) 1 (ht N) (measure_ne_top μIcc _) (1 : ℝ)) :=
            fun N ↦ by
            rw [← map_sum, ← indicatorConstLp_iUnion_range hs hdisj N]
          simp_rw [heq]
          exact ((WeakDual.toStrongDual (φ i)).continuous.tendsto _).comp htend_lp
        have htend_enn : Tendsto
            (fun N ↦ ∑ k ∈ Finset.range N, ENNReal.ofReal
              (φ i (indicatorConstLp (μ := μIcc) 1 (hs k) (measure_ne_top μIcc _) (1 : ℝ))))
            atTop (𝓝 (ENNReal.ofReal
              (φ i (indicatorConstLp (μ := μIcc) 1 hS (measure_ne_top μIcc _) (1 : ℝ))))) := by
          have heq : ∀ N, ∑ k ∈ Finset.range N, ENNReal.ofReal
              (φ i (indicatorConstLp (μ := μIcc) 1 (hs k) (measure_ne_top μIcc _) (1 : ℝ))) =
              ENNReal.ofReal (∑ k ∈ Finset.range N,
                φ i (indicatorConstLp (μ := μIcc) 1 (hs k) (measure_ne_top μIcc _) (1 : ℝ))) :=
            fun N ↦ ofReal_sum_of_nonneg (Finset.range N) fun k _ ↦
              hpos i _ (indicatorConstLp_coeFn_nonneg (hs k))
          simp_rw [heq]
          exact ENNReal.tendsto_ofReal htend_phi
        exact tendsto_nhds_unique htend_enn (ENNReal.tendsto_nat_tsum _))
  have hν_apply : ∀ (i : ι) {s : Set ℝ} (hs : MeasurableSet s),
      ν i s = ENNReal.ofReal (φ i (indicatorConstLp 1 hs (measure_ne_top μIcc s) 1)) :=
    fun i {s} hs ↦ Measure.ofMeasurable_apply s hs
  have hν_le : ∀ i, ν i ≤ μIcc := fun i ↦ Measure.le_intro fun s hs _ ↦ by
    rw [hν_apply i hs]
    have hphi_le : φ i (indicatorConstLp 1 hs (measure_ne_top μIcc s) 1) ≤ μIcc.real s := by
      calc φ i (indicatorConstLp 1 hs (measure_ne_top μIcc s) 1)
          = ∑ j ∈ ({i} : Finset ι), φ j (indicatorConstLp 1 hs (measure_ne_top μIcc s) 1) :=
            (Finset.sum_singleton _ _).symm
        _ ≤ ∫ t, (indicatorConstLp 1 hs (measure_ne_top μIcc s) (1 : ℝ)) t ∂μIcc :=
            hsum {i} _ (indicatorConstLp_coeFn_nonneg hs)
        _ = μIcc.real s := integral_indicatorConstLp_one hs
    calc ENNReal.ofReal (φ i (indicatorConstLp 1 hs (measure_ne_top μIcc s) 1))
        ≤ ENNReal.ofReal (μIcc.real s) := ENNReal.ofReal_le_ofReal hphi_le
      _ = μIcc s := ENNReal.ofReal_toReal (measure_ne_top μIcc s)
  have hν_fin : ∀ i, IsFiniteMeasure (ν i) := fun i ↦ isFiniteMeasure_of_le μIcc (hν_le i)
  have hν_ac : ∀ i, ν i ≪ μIcc := fun i ↦ (hν_le i).absolutelyContinuous
  let h : ι → ℝ → ℝ := fun i t ↦ min ((ν i).rnDeriv μIcc t).toReal 1
  have hh_meas : ∀ i, Measurable (h i) := fun i ↦
    ((Measure.measurable_rnDeriv (ν i) μIcc).ennreal_toReal).min measurable_const
  have hh_bounds : ∀ i t, 0 ≤ h i t ∧ h i t ≤ 1 := fun i t ↦
    ⟨le_min ENNReal.toReal_nonneg zero_le_one, min_le_right _ _⟩
  have hh_ae : ∀ i, h i =ᵐ[μIcc] fun t ↦ ((ν i).rnDeriv μIcc t).toReal := fun i ↦ by
    filter_upwards [Measure.rnDeriv_le_one_of_le (hν_le i)] with t ht
    change min ((ν i).rnDeriv μIcc t).toReal 1 = ((ν i).rnDeriv μIcc t).toReal
    exact min_eq_left (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using ht))
  have hh_repr : ∀ i (x : lpUnitInterval ℝ 1), φ i x = ∫ t, h i t * (x : ℝ → ℝ) t ∂μIcc := by
    intro i
    let Φ₁ : StrongDual ℝ (lpUnitInterval ℝ 1) := WeakDual.toStrongDual (φ i)
    have hΦ₂_int : ∀ x : lpUnitInterval ℝ 1, Integrable (fun t ↦ h i t * (x : ℝ → ℝ) t) μIcc :=
      fun x ↦ (L1.integrable_coeFn x).bdd_mul (hh_meas i).aestronglyMeasurable
        (Eventually.of_forall fun t ↦ by
          rw [Real.norm_of_nonneg (hh_bounds i t).1]; exact (hh_bounds i t).2)
    let Φ₂ : StrongDual ℝ (lpUnitInterval ℝ 1) :=
      LinearMap.mkContinuous
        { toFun := fun x ↦ ∫ t, h i t * (x : ℝ → ℝ) t ∂μIcc
          map_add' := fun x y ↦ by
            have hae : (fun t ↦ h i t * ((x + y : lpUnitInterval ℝ 1) : ℝ → ℝ) t) =ᵐ[μIcc]
                fun t ↦ h i t * (x : ℝ → ℝ) t + h i t * (y : ℝ → ℝ) t := by
              filter_upwards [Lp.coeFn_add x y] with t ht; rw [ht, Pi.add_apply, mul_add]
            rw [integral_congr_ae hae, integral_add (hΦ₂_int x) (hΦ₂_int y)]
          map_smul' := fun c x ↦ by
            have hae : (fun t ↦ h i t * ((c • x : lpUnitInterval ℝ 1) : ℝ → ℝ) t) =ᵐ[μIcc]
                fun t ↦ c * (h i t * (x : ℝ → ℝ) t) := by
              filter_upwards [Lp.coeFn_smul c x] with t ht
              rw [ht, Pi.smul_apply, smul_eq_mul, mul_left_comm]
            rw [RingHom.id_apply, smul_eq_mul, integral_congr_ae hae, integral_const_mul] }
        1
        fun x ↦ by
          rw [one_mul, Real.norm_eq_abs, ← integral_abs_coeFn_eq_norm x]
          calc |∫ t, h i t * (x : ℝ → ℝ) t ∂μIcc|
              ≤ ∫ t, |h i t * (x : ℝ → ℝ) t| ∂μIcc := abs_integral_le_integral_abs
            _ ≤ ∫ t, |(x : ℝ → ℝ) t| ∂μIcc :=
                integral_mono (hΦ₂_int x).norm (L1.integrable_coeFn x).norm fun t ↦ by
                  rw [abs_mul, abs_of_nonneg (hh_bounds i t).1]
                  exact mul_le_of_le_one_left (abs_nonneg _) (hh_bounds i t).2
    have hagree : ∀ x : lpUnitInterval ℝ 1, Φ₁ x = Φ₂ x := by
      refine Lp.induction ENNReal.one_ne_top (fun x ↦ Φ₁ x = Φ₂ x) ?_ ?_ ?_
      · intro c s hs _
        rw [Lp.simpleFunc.coe_indicatorConst, indicatorConstLp_smul_one hs c, map_smul, map_smul]
        congr 1
        have h1 : Φ₁ (indicatorConstLp 1 hs (measure_ne_top μIcc s) 1) = ((ν i) s).toReal := by
          change φ i (indicatorConstLp 1 hs (measure_ne_top μIcc s) 1) = _
          rw [hν_apply i hs, ENNReal.toReal_ofReal (hpos i _ (indicatorConstLp_coeFn_nonneg hs))]
        have h2 : ((ν i) s).toReal = ∫ t in s, h i t ∂μIcc := by
          have := hν_fin i
          have hreal : ((ν i) s).toReal = (ν i).real s := rfl
          rw [hreal, ← Measure.setIntegral_toReal_rnDeriv' (hν_ac i) hs]
          exact integral_congr_ae (ae_restrict_of_ae (hh_ae i).symm)
        have h3 : ∫ t in s, h i t ∂μIcc =
            Φ₂ (indicatorConstLp 1 hs (measure_ne_top μIcc s) 1) := by
          change ∫ t in s, h i t ∂μIcc =
            ∫ t, h i t * (indicatorConstLp 1 hs (measure_ne_top μIcc s) (1 : ℝ)) t ∂μIcc
          rw [← integral_indicator hs]
          refine integral_congr_ae ?_
          filter_upwards [indicatorConstLp_coeFn (μ := μIcc) (p := 1) (hs := hs)
            (hμs := measure_ne_top μIcc s) (c := (1 : ℝ))] with t ht
          rw [ht]; by_cases hts : t ∈ s <;> simp [hts]
        exact h1.trans (h2.trans h3)
      · intro u v _ _ _ hhu hhv; simp only [map_add, hhu, hhv]
      · exact isClosed_eq Φ₁.continuous Φ₂.continuous
    exact hagree
  have hsum_ae : ∀ᵐ t ∂μIcc, Summable (fun i ↦ h i t) ∧ ∑' i, h i t ≤ 1 := by
    have hfin_ae : ∀ s : Finset ι, (fun t ↦ ∑ i ∈ s, h i t) ≤ᵐ[μIcc] 1 := fun s ↦ by
      have hs_meas : Measurable (fun t ↦ ∑ i ∈ s, h i t) :=
        Finset.measurable_sum s fun i _ ↦ hh_meas i
      have hs_int : Integrable (fun t ↦ ∑ i ∈ s, h i t) μIcc :=
        integrable_sum_finset s _ fun i _ ↦
          Integrable.of_mem_Icc 0 1 (hh_meas i).aemeasurable
            (Eventually.of_forall fun t ↦ hh_bounds i t)
      refine ae_le_one_of_forall_setIntegral_le hs_meas hs_int fun E hE ↦ ?_
      have hint_E : ∀ i ∈ s, ∫ t in E, h i t ∂μIcc =
          φ i (indicatorConstLp 1 hE (measure_ne_top μIcc E) 1) := fun i _ ↦ by
        rw [hh_repr i, ← integral_indicator hE]
        refine integral_congr_ae ?_
        filter_upwards [indicatorConstLp_coeFn (μ := μIcc) (p := 1) (hs := hE)
          (hμs := measure_ne_top μIcc E) (c := (1 : ℝ))] with t ht
        rw [ht]; by_cases htE : t ∈ E <;> simp [htE]
      calc ∫ t in E, (∑ i ∈ s, h i t) ∂μIcc
          = ∑ i ∈ s, ∫ t in E, h i t ∂μIcc :=
            setIntegral_sum_finset s E _ fun i _ ↦
              (Integrable.of_mem_Icc 0 1 (hh_meas i).aemeasurable
                (Eventually.of_forall fun t ↦ hh_bounds i t)).integrableOn
        _ = ∑ i ∈ s, φ i (indicatorConstLp 1 hE (measure_ne_top μIcc E) 1) :=
            Finset.sum_congr rfl hint_E
        _ ≤ ∫ t, (indicatorConstLp 1 hE (measure_ne_top μIcc E) (1 : ℝ)) t ∂μIcc :=
            hsum s _ (indicatorConstLp_coeFn_nonneg hE)
        _ = μIcc.real E := integral_indicatorConstLp_one hE
    filter_upwards [ae_all_iff.2 hfin_ae] with t ht
    have hnn : (0 : ι → ℝ) ≤ fun i ↦ h i t := fun i ↦ (hh_bounds i t).1
    exact ⟨summable_of_sum_le hnn ht, Real.tsum_le_of_sum_le hnn ht⟩
  exact ⟨h, hh_meas, hh_bounds, hh_repr, hsum_ae⟩

/-! ### Section 3: Extreme-point dichotomy via atomlessness of Lebesgue measure -/

private lemma exists_nonzero_orthogonal_fin2 (a : Fin 2 → ℝ) :
    ∃ c : Fin 2 → ℝ, c ≠ 0 ∧ ∑ k : Fin 2, c k * a k = 0 := by
  by_cases ha0 : a 0 ≠ 0
  · refine ⟨![-a 1, a 0], ?_, ?_⟩
    · intro hc; exact ha0 (by simpa using congrFun hc 1)
    · simp [Fin.sum_univ_two]; ring
  · refine ⟨![1, 0], ?_, ?_⟩
    · intro hc; exact (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congrFun hc 0)
    · simp [Fin.sum_univ_two, not_ne_iff.1 ha0]

private lemma exists_nonzero_orthogonal_fin3 (a b : Fin 3 → ℝ) :
    ∃ c : Fin 3 → ℝ, c ≠ 0 ∧ (∑ k : Fin 3, c k * a k = 0) ∧ (∑ k : Fin 3, c k * b k = 0) := by
  let u : Fin 3 → ℝ :=
    ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]
  by_cases hu : u ≠ 0
  · refine ⟨u, hu, ?_, ?_⟩ <;> simp [u, Fin.sum_univ_three] <;> ring
  · rw [not_ne_iff] at hu
    have hu0 : a 1 * b 2 - a 2 * b 1 = 0 := congrFun hu 0
    have hu1 : a 2 * b 0 - a 0 * b 2 = 0 := congrFun hu 1
    have hu2 : a 0 * b 1 - a 1 * b 0 = 0 := congrFun hu 2
    by_cases ha0 : a 0 ≠ 0
    · refine ⟨![-a 1, a 0, 0], fun hc ↦ ha0 (by simpa using congrFun hc 1), ?_, ?_⟩
      · simp [Fin.sum_univ_three]; ring
      · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul, add_zero]
        have hmul : a 0 * (-a 1 * b 0 + a 0 * b 1) = 0 := by linear_combination a 0 * hu2
        exact (mul_eq_zero.1 hmul).resolve_left ha0
    · rw [not_ne_iff] at ha0
      by_cases ha1 : a 1 ≠ 0
      · refine ⟨![0, -a 2, a 1], fun hc ↦ ha1 (by simpa using congrFun hc 2), ?_, ?_⟩
        · simp [Fin.sum_univ_three, ha0]; ring
        · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul, zero_add]
          have hmul : a 1 * (-a 2 * b 1 + a 1 * b 2) = 0 := by linear_combination a 1 * hu0
          exact (mul_eq_zero.1 hmul).resolve_left ha1
      · rw [not_ne_iff] at ha1
        by_cases ha2 : a 2 ≠ 0
        · refine ⟨![1, 0, 0], fun hc ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congrFun hc 0),
            by simp [Fin.sum_univ_three, ha0], ?_⟩
          simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_mul, zero_mul, add_zero]
          rw [ha0, zero_mul, sub_zero] at hu1
          exact (mul_eq_zero.1 hu1).resolve_left ha2
        · rw [not_ne_iff] at ha2
          by_cases hb0 : b 0 ≠ 0
          · refine ⟨![-b 1, b 0, 0], fun hc ↦ hb0 (by simpa using congrFun hc 1),
              by simp [Fin.sum_univ_three, ha0, ha1], by simp [Fin.sum_univ_three]; ring⟩
          · refine ⟨![1, 0, 0], fun hc ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congrFun hc 0),
              by simp [Fin.sum_univ_three, ha0], by simp [Fin.sum_univ_three, not_ne_iff.1 hb0]⟩

private lemma dualFunc_of_bounded_exists {g : ℝ → ℝ} (hg_meas : Measurable g) {M : ℝ} (_hM : 0 ≤ M)
    (hg_bnd : ∀ t, |g t| ≤ M) :
    ∃ ψ : StrongDual ℝ (lpUnitInterval ℝ 1),
      ∀ x : lpUnitInterval ℝ 1, ψ x = ∫ t, g t * (x : ℝ → ℝ) t ∂μIcc := by
  have hint : ∀ x : lpUnitInterval ℝ 1, Integrable (fun t ↦ g t * (x : ℝ → ℝ) t) μIcc :=
    fun x ↦ (L1.integrable_coeFn x).bdd_mul hg_meas.aestronglyMeasurable
      (Eventually.of_forall fun t ↦ by simpa [Real.norm_eq_abs] using hg_bnd t)
  refine ⟨LinearMap.mkContinuous
    { toFun := fun x ↦ ∫ t, g t * (x : ℝ → ℝ) t ∂μIcc
      map_add' := fun x y ↦ by
        have hae : (fun t ↦ g t * ((x + y : lpUnitInterval ℝ 1) : ℝ → ℝ) t) =ᵐ[μIcc]
            fun t ↦ g t * (x : ℝ → ℝ) t + g t * (y : ℝ → ℝ) t := by
          filter_upwards [Lp.coeFn_add x y] with t ht; rw [ht, Pi.add_apply, mul_add]
        rw [integral_congr_ae hae, integral_add (hint x) (hint y)]
      map_smul' := fun c x ↦ by
        have hae : (fun t ↦ g t * ((c • x : lpUnitInterval ℝ 1) : ℝ → ℝ) t) =ᵐ[μIcc]
            fun t ↦ c * (g t * (x : ℝ → ℝ) t) := by
          filter_upwards [Lp.coeFn_smul c x] with t ht
          rw [ht, Pi.smul_apply, smul_eq_mul, mul_left_comm]
        rw [RingHom.id_apply, smul_eq_mul, integral_congr_ae hae, integral_const_mul] }
    M
    fun x ↦ by
      rw [Real.norm_eq_abs, ← integral_abs_coeFn_eq_norm x]
      calc |∫ t, g t * (x : ℝ → ℝ) t ∂μIcc|
          ≤ ∫ t, |g t * (x : ℝ → ℝ) t| ∂μIcc := abs_integral_le_integral_abs
        _ ≤ ∫ t, M * |(x : ℝ → ℝ) t| ∂μIcc :=
            integral_mono (hint x).norm ((L1.integrable_coeFn x).norm.const_mul M) fun t ↦ by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hg_bnd t) (abs_nonneg _)
        _ = M * ∫ t, |(x : ℝ → ℝ) t| ∂μIcc := integral_const_mul M _,
    fun _ ↦ rfl⟩

private lemma exists_partition_fin_of_pos {k : ℕ} (hk : 0 < k) {E : Set ℝ} (hEm : MeasurableSet E)
    (hE_pos : 0 < μIcc E) :
    ∃ B : Fin k → Set ℝ, (∀ j, MeasurableSet (B j)) ∧ Pairwise (Disjoint on B) ∧
      (∀ j, B j ⊆ E) ∧ (∀ j, 0 < μIcc (B j)) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let w : Fin k → ℝ≥0∞ := fun _ ↦ μIcc E / k
  have hsum : ∑ j ∈ (Finset.univ : Finset (Fin k)), w j = μIcc E := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_div_cancel (Nat.cast_ne_zero.2 hk.ne') (ENNReal.natCast_ne_top k)
  obtain ⟨B, hBm, hBdisj, hBU, hBmeas⟩ :=
    IsAtomless.exists_disjoint_biUnion_eq_of_sum_eq (μ := μIcc) hEm (measure_lt_top μIcc E)
      (Finset.univ_nonempty (α := Fin k)) hsum
  refine ⟨B, fun j ↦ hBm j (Finset.mem_univ j),
    fun i j hij ↦ hBdisj (Finset.mem_univ i) (Finset.mem_univ j) hij,
    fun j x hx ↦ hBU ▸ Set.mem_biUnion (Finset.mem_univ j) hx, fun j ↦ ?_⟩
  rw [hBmeas j (Finset.mem_univ j)]
  exact ENNReal.div_pos hE_pos.ne' (ENNReal.natCast_ne_top k)

private lemma integral_stepFun_abs_eq_zero {k : ℕ} {B : Fin k → Set ℝ}
    (hBm : ∀ j, MeasurableSet (B j)) (d : Fin k → ℝ)
    (idx : lpUnitInterval ℝ 1) (horth : ∑ j, d j * ∫ t in B j, |(idx : ℝ → ℝ) t| ∂μIcc = 0) :
    ∫ t, (∑ j, (B j).indicator (fun _ ↦ d j) t) *
      ((|idx| : lpUnitInterval ℝ 1) : ℝ → ℝ) t ∂μIcc = 0 := by
  have hae : (fun t ↦ (∑ j, (B j).indicator (fun _ ↦ d j) t) *
      ((|idx| : lpUnitInterval ℝ 1) : ℝ → ℝ) t) =ᵐ[μIcc]
      fun t ↦ ∑ j, (B j).indicator (fun s ↦ d j * |(idx : ℝ → ℝ) s|) t := by
    filter_upwards [coeFn_abs_ae idx] with t ht
    rw [ht, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases htj : t ∈ B j <;> simp [htj]
  rw [integral_congr_ae hae,
    integral_sum_finset Finset.univ
      (fun j t ↦ (B j).indicator (fun s ↦ d j * |(idx : ℝ → ℝ) s|) t)
      fun j _ ↦ ((L1.integrable_coeFn idx).norm.const_mul (d j)).indicator (hBm j)]
  have hterm : ∀ j : Fin k,
      ∫ t, (B j).indicator (fun s ↦ d j * |(idx : ℝ → ℝ) s|) t ∂μIcc =
        d j * ∫ t in B j, |(idx : ℝ → ℝ) t| ∂μIcc := fun j ↦ by
    rw [integral_indicator (hBm j), integral_const_mul]
  simp_rw [hterm]
  exact horth

private lemma exists_stepFun_data {k : ℕ} (hk : 0 < k) {E : Set ℝ} (hEm : MeasurableSet E)
    (hE_pos : 0 < μIcc E) {η : ℝ} (hη : 0 < η)
    (P : (Fin k → Set ℝ) → (Fin k → ℝ) → Prop)
    (horth : ∀ B : Fin k → Set ℝ, ∃ d : Fin k → ℝ, d ≠ 0 ∧ (∀ j, |d j| ≤ η) ∧ P B d) :
    ∃ (B : Fin k → Set ℝ) (d : Fin k → ℝ) (g : ℝ → ℝ),
      Measurable g ∧ (∀ t, |g t| ≤ η) ∧ (∀ t, t ∉ E → g t = 0) ∧
      (∃ x : lpUnitInterval ℝ 1, ∫ t, g t * (x : ℝ → ℝ) t ∂μIcc ≠ 0) ∧ P B d ∧
      ∀ idx : lpUnitInterval ℝ 1,
        (∑ j, d j * ∫ t in B j, |(idx : ℝ → ℝ) t| ∂μIcc = 0) →
        ∫ t, g t * ((|idx| : lpUnitInterval ℝ 1) : ℝ → ℝ) t ∂μIcc = 0 := by
  classical
  obtain ⟨B, hBm, hBdisj, hBsub, hBpos⟩ := exists_partition_fin_of_pos hk hEm hE_pos
  obtain ⟨d, hd_ne, hd_bnd, hP⟩ := horth B
  let g : ℝ → ℝ := fun t ↦ ∑ j : Fin k, (B j).indicator (fun _ ↦ d j) t
  have hg_meas : Measurable g :=
    Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.indicator (hBm j)
  have hg_bnd : ∀ t, |g t| ≤ η := fun t ↦ by
    dsimp [g]
    by_cases hex : ∃ j : Fin k, t ∈ B j
    · obtain ⟨j₀, hj₀⟩ := hex
      have hsingle : ∑ j : Fin k, (B j).indicator (fun _ ↦ d j) t = d j₀ := by
        rw [Finset.sum_eq_single j₀]
        · simp [hj₀]
        · intro j _ hne; simp [Set.disjoint_left.1 (hBdisj hne.symm) hj₀]
        · intro h; exact absurd (Finset.mem_univ j₀) h
      rw [hsingle]; exact hd_bnd j₀
    · push Not at hex
      have h0 : ∑ j : Fin k, (B j).indicator (fun _ ↦ d j) t = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp [hex j]
      rw [h0, abs_zero]; exact hη.le
  have hg_out : ∀ t, t ∉ E → g t = 0 := fun t ht ↦
    Finset.sum_eq_zero fun j _ ↦ by
      have hnot : t ∉ B j := fun h ↦ ht (hBsub j h)
      simp [hnot]
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.1 hd_ne
  refine ⟨B, d, g, hg_meas, hg_bnd, hg_out,
    ⟨indicatorConstLp 1 (hBm j₀) (measure_ne_top μIcc (B j₀)) 1, ?_⟩, hP,
    fun idx horth_idx ↦ integral_stepFun_abs_eq_zero hBm d idx horth_idx⟩
  have hae : (fun t ↦ g t *
      (indicatorConstLp (μ := μIcc) 1 (hBm j₀) (measure_ne_top μIcc (B j₀)) (1 : ℝ)) t) =ᵐ[μIcc]
      (B j₀).indicator (fun _ ↦ d j₀) := by
    filter_upwards [indicatorConstLp_coeFn (μ := μIcc) (p := 1) (hs := hBm j₀)
      (hμs := measure_ne_top μIcc (B j₀)) (c := (1 : ℝ))] with t ht
    rw [ht]
    by_cases htj : t ∈ B j₀
    · have hsingle : g t = d j₀ := by
        dsimp [g]; rw [Finset.sum_eq_single j₀]
        · simp [htj]
        · intro j _ hne; simp [Set.disjoint_left.1 (hBdisj hne.symm) htj]
        · intro h; exact absurd (Finset.mem_univ j₀) h
      simp [htj, hsingle]
    · simp [htj]
  rw [integral_congr_ae hae, integral_indicator (hBm j₀), setIntegral_const, smul_eq_mul]
  exact mul_ne_zero (ENNReal.toReal_pos (hBpos j₀).ne' (measure_ne_top μIcc _)).ne' hj₀

private lemma dor_ae_zero_or_one_of_extremePoint {ι : Type*} [Countable ι]
    {f : ι → lpUnitInterval ℝ 1} {θ : ℝ} {φ : ι → WeakDual ℝ (lpUnitInterval ℝ 1)}
    (hφ_ext : φ ∈ (dorDualSet f θ).extremePoints ℝ)
    {h : ι → ℝ → ℝ} (hh_meas : ∀ i, Measurable (h i)) (hh_bnd : ∀ i t, 0 ≤ h i t ∧ h i t ≤ 1)
    (hh_repr : ∀ i (x : lpUnitInterval ℝ 1), φ i x = ∫ t, h i t * (x : ℝ → ℝ) t ∂μIcc)
    (hh_sum : ∀ᵐ t ∂μIcc, Summable (fun i ↦ h i t) ∧ ∑' i, h i t ≤ 1) :
    ∀ i, ∀ᵐ t ∂μIcc, h i t = 0 ∨ h i t = 1 := by
  classical
  have hφ : φ ∈ dorDualSet f θ := hφ_ext.1
  let S_enn : ℝ → ℝ≥0∞ := fun t ↦ ∑' j : ι, ENNReal.ofReal (h j t)
  have hS_enn_meas : Measurable S_enn := by
    have heq : S_enn = fun t ↦ ⨆ s : Finset ι, ∑ j ∈ s, ENNReal.ofReal (h j t) := by
      ext t; exact tsum_eq_iSup_sum
    rw [heq]
    exact Measurable.iSup fun s ↦ Finset.measurable_sum s fun j _ ↦ (hh_meas j).ennreal_ofReal
  let S : ℝ → ℝ := fun t ↦ (S_enn t).toReal
  have hS_meas : Measurable S := hS_enn_meas.ennreal_toReal
  have hS_ae : ∀ᵐ t ∂μIcc, S t = ∑' j : ι, h j t ∧ S t ≤ 1 := by
    filter_upwards [hh_sum] with t ⟨hsumm, hle⟩
    have henn : S_enn t = ENNReal.ofReal (∑' j : ι, h j t) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun j ↦ (hh_bnd j t).1) hsumm).symm
    have heqS : S t = ∑' j : ι, h j t := by
      simp only [S, henn, ENNReal.toReal_ofReal (tsum_nonneg fun j ↦ (hh_bnd j t).1)]
    exact ⟨heqS, heqS ▸ hle⟩
  intro i₀
  by_contra hnot
  let E : Set ℝ := {t | 0 < h i₀ t ∧ h i₀ t < 1 ∧ S t = ∑' j : ι, h j t ∧ S t ≤ 1}
  have hE_pos : 0 < μIcc E := by
    rw [pos_iff_ne_zero]; intro hE0; apply hnot
    have hae0 : ∀ᵐ t ∂μIcc, t ∉ E := ae_iff.2 (by simpa [E] using hE0)
    filter_upwards [hae0, hS_ae] with t ht ⟨hSt, hSle⟩
    by_contra hne; push Not at hne
    have h01 := hh_bnd i₀ t
    exact ht ⟨lt_of_le_of_ne h01.1 (Ne.symm hne.1), lt_of_le_of_ne h01.2 hne.2, hSt, hSle⟩
  let E_fam : ℕ → Set ℝ :=
    fun m ↦ {t | (1 : ℝ) / (m + 1) ≤ h i₀ t ∧ h i₀ t ≤ 1 - (1 : ℝ) / (m + 1) ∧
      S t = ∑' j : ι, h j t ∧ S t ≤ 1}
  have hE_sub : E ⊆ ⋃ m : ℕ, E_fam m := by
    intro t ⟨h0, h1, hSt, hSle⟩
    obtain ⟨m₁, hm₁⟩ := exists_nat_one_div_lt h0
    obtain ⟨m₂, hm₂⟩ := exists_nat_one_div_lt (sub_pos.2 h1)
    let m := max m₁ m₂
    refine Set.mem_iUnion.2 ⟨m, ?_, ?_, hSt, hSle⟩
    · refine le_trans ?_ hm₁.le; gcongr; exact le_max_left m₁ m₂
    · have h2 : (1 : ℝ) / (m + 1) < 1 - h i₀ t := by
        refine lt_of_le_of_lt ?_ hm₂; gcongr; exact le_max_right m₁ m₂
      linarith
  obtain ⟨m₀, hm₀⟩ := exists_measure_pos_of_not_measure_iUnion_null
    (ne_of_gt (lt_of_lt_of_le hE_pos (measure_mono hE_sub)))
  let δ : ℝ := (1 : ℝ) / (m₀ + 1)
  have hδ : 0 < δ := by positivity
  let E₀ : Set ℝ := {t | δ ≤ h i₀ t ∧ h i₀ t ≤ 1 - δ ∧ S t ≤ 1}
  have hE₀m : MeasurableSet E₀ :=
    (measurableSet_le measurable_const (hh_meas i₀)).inter
      ((measurableSet_le (hh_meas i₀) measurable_const).inter
        (measurableSet_le hS_meas measurable_const))
  have hE₀_pos : 0 < μIcc E₀ :=
    lt_of_lt_of_le hm₀ (measure_mono fun t ⟨h1, h2, _, h4⟩ ↦ ⟨h1, h2, h4⟩)
  have hE₀_ae : ∀ᵐ t ∂μIcc, t ∈ E₀ → S t = ∑' j : ι, h j t := by
    filter_upwards [hS_ae] with t ⟨hSt, _⟩ _; exact hSt
  have hcontradict : ∀ {E₁ : Set ℝ} {η : ℝ} (hη : 0 < η) (g : ℝ → ℝ)
      (hg_meas : Measurable g) (hg_bnd : ∀ t, |g t| ≤ η) (hg_out : ∀ t, t ∉ E₁ → g t = 0)
      (hg_nz : ∃ x : lpUnitInterval ℝ 1, ∫ t, g t * (x : ℝ → ℝ) t ∂μIcc ≠ 0)
      (j_opt : Option ι)
      (hE₁_sub : E₁ ⊆ E₀)
      (hE₁_i₀ : ∀ t ∈ E₁, η ≤ h i₀ t)
      (hE₁_sum : ∀ t ∈ E₁, j_opt = none → S t ≤ 1 - η)
      (hE₁_j₀ : ∀ j₀, j_opt = some j₀ → j₀ ≠ i₀ ∧ ∀ t ∈ E₁, η ≤ h j₀ t)
      (horth_i₀ : ∫ t, g t * ((|f i₀| : lpUnitInterval ℝ 1) : ℝ → ℝ) t ∂μIcc = 0)
      (horth_j₀ : ∀ j₀, j_opt = some j₀ →
        ∫ t, g t * ((|f j₀| : lpUnitInterval ℝ 1) : ℝ → ℝ) t ∂μIcc = 0),
      False := by
    intro E₁ η hη g hg_meas hg_bnd hg_out ⟨x₀, hx₀⟩ j_opt hE₁_sub hE₁_i₀ hE₁_sum hE₁_j₀
      horth_i₀ horth_j₀
    obtain ⟨ψ, hψ⟩ := dualFunc_of_bounded_exists hg_meas hη.le hg_bnd
    let Δ : ι → WeakDual ℝ (lpUnitInterval ℝ 1) := fun i ↦
      if i = i₀ then StrongDual.toWeakDual ψ else
        if j_opt = some i then -StrongDual.toWeakDual ψ else 0
    have hΔ_ne : Δ ≠ 0 := by
      intro hΔ0
      have hvx := congrArg (fun L : WeakDual ℝ (lpUnitInterval ℝ 1) ↦ L x₀) (congrFun hΔ0 i₀)
      simp only [Δ, ↓reduceIte, StrongDual.toWeakDual_apply, hψ, Pi.zero_apply] at hvx
      exact hx₀ hvx
    have hpert : ∀ sign : ℝ, sign = 1 ∨ sign = -1 → φ + sign • Δ ∈ dorDualSet f θ := by
      intro sign hsign
      have hsign_abs : |sign| = 1 := by rcases hsign with rfl | rfl <;> norm_num
      have hsign_g_bnd : ∀ t, |sign * g t| ≤ η := fun t ↦ by
        rw [abs_mul, hsign_abs, one_mul]; exact hg_bnd t
      refine ⟨fun i x hx ↦ ?_, fun s x hx ↦ ?_, fun i ↦ ?_⟩
      · have hint_i : Integrable (fun t ↦ h i t * (x : ℝ → ℝ) t) μIcc :=
          (L1.integrable_coeFn x).bdd_mul (hh_meas i).aestronglyMeasurable
            (Eventually.of_forall fun t ↦ by
              rw [Real.norm_of_nonneg (hh_bnd i t).1]; exact (hh_bnd i t).2)
        have hint_g : Integrable (fun t ↦ g t * (x : ℝ → ℝ) t) μIcc :=
          (L1.integrable_coeFn x).bdd_mul hg_meas.aestronglyMeasurable
            (Eventually.of_forall fun t ↦ by simpa [Real.norm_eq_abs] using hg_bnd t)
        by_cases hi : i = i₀
        · subst hi
          have hval : (φ + sign • Δ) i x = ∫ t, (h i t + sign * g t) * (x : ℝ → ℝ) t ∂μIcc := by
            have hΔi : Δ i = StrongDual.toWeakDual ψ := by simp [Δ]
            change φ i x + sign * Δ i x = _
            rw [hΔi, StrongDual.toWeakDual_apply, hh_repr i, hψ, ← integral_const_mul,
              ← integral_add hint_i (hint_g.const_mul sign)]
            exact integral_congr_ae (Eventually.of_forall fun t ↦ by ring)
          rw [hval]
          refine integral_nonneg_of_ae ?_
          filter_upwards [hx] with t hxt
          refine mul_nonneg ?_ hxt
          by_cases ht1 : t ∈ E₁
          · have := abs_le.1 (hsign_g_bnd t); linarith [hE₁_i₀ t ht1]
          · rw [hg_out t ht1, mul_zero, add_zero]; exact (hh_bnd i t).1
        · by_cases hj : j_opt = some i
          · have hval : (φ + sign • Δ) i x = ∫ t, (h i t - sign * g t) * (x : ℝ → ℝ) t ∂μIcc := by
              have hΔi : Δ i = -StrongDual.toWeakDual ψ := by simp [Δ, hi, hj]
              change φ i x + sign * Δ i x = _
              rw [hΔi]
              change φ i x + sign * (-(StrongDual.toWeakDual ψ x)) = _
              rw [StrongDual.toWeakDual_apply, hh_repr i,
                hψ, mul_neg, ← sub_eq_add_neg, ← integral_const_mul,
                ← integral_sub hint_i (hint_g.const_mul sign)]
              exact integral_congr_ae (Eventually.of_forall fun t ↦ by ring)
            rw [hval]
            refine integral_nonneg_of_ae ?_
            filter_upwards [hx] with t hxt
            refine mul_nonneg ?_ hxt
            by_cases ht1 : t ∈ E₁
            · have := abs_le.1 (hsign_g_bnd t); linarith [(hE₁_j₀ i hj).2 t ht1]
            · rw [hg_out t ht1, mul_zero, sub_zero]; exact (hh_bnd i t).1
          · have hΔi : Δ i = 0 := by simp [Δ, hi, hj]
            change φ i x + sign * Δ i x ≥ 0
            rw [hΔi]; change φ i x + sign * 0 ≥ 0; rw [mul_zero, add_zero]; exact hφ.1 i x hx
      · have hint_s : Integrable (fun t ↦ (∑ i ∈ s, h i t) * (x : ℝ → ℝ) t) μIcc :=
          (L1.integrable_coeFn x).bdd_mul
            (Finset.measurable_sum s fun i _ ↦ hh_meas i).aestronglyMeasurable
            (Eventually.of_forall fun t ↦ by
              rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦ (hh_bnd i t).1)]
              exact Finset.sum_le_card_nsmul s _ 1 fun i _ ↦ (hh_bnd i t).2)
        have hint_g : Integrable (fun t ↦ g t * (x : ℝ → ℝ) t) μIcc :=
          (L1.integrable_coeFn x).bdd_mul hg_meas.aestronglyMeasurable
            (Eventually.of_forall fun t ↦ by simpa [Real.norm_eq_abs] using hg_bnd t)
        have hint_each : ∀ i ∈ s, Integrable (fun t ↦ h i t * (x : ℝ → ℝ) t) μIcc := fun i _ ↦
          (L1.integrable_coeFn x).bdd_mul (hh_meas i).aestronglyMeasurable
            (Eventually.of_forall fun t ↦ by
              rw [Real.norm_of_nonneg (hh_bnd i t).1]; exact (hh_bnd i t).2)
        have hstep_sum : ∀ (c_sign : ℝ) (hsum_eq : ∑ i ∈ s, (φ + sign • Δ) i x =
              ∫ t, ((∑ i ∈ s, h i t + c_sign * g t) * (x : ℝ → ℝ) t) ∂μIcc)
            (hcoef_bound : ∀ t, (0 : ℝ) ≤ (x : ℝ → ℝ) t →
              (Summable (fun k ↦ h k t) ∧ ∑' k, h k t ≤ 1) →
              (t ∈ E₀ → S t = ∑' k, h k t) → ∑ i ∈ s, h i t + c_sign * g t ≤ 1),
            ∑ i ∈ s, (φ + sign • Δ) i x ≤ ∫ t, (x : ℝ → ℝ) t ∂μIcc := by
          intro c_sign hsum_eq hcoef_bound
          rw [hsum_eq]
          refine integral_mono_ae ((hint_s.add (hint_g.const_mul c_sign)).congr
            (Eventually.of_forall fun t ↦ by
              change (∑ i ∈ s, h i t) * (x : ℝ → ℝ) t + c_sign * (g t * (x : ℝ → ℝ) t) = _
              ring)) (L1.integrable_coeFn x) ?_
          filter_upwards [hx, hh_sum, hE₀_ae] with t hxt htsum hSt
          calc (∑ i ∈ s, h i t + c_sign * g t) * (x : ℝ → ℝ) t ≤ 1 * (x : ℝ → ℝ) t :=
                mul_le_mul_of_nonneg_right (hcoef_bound t hxt htsum hSt) hxt
            _ = (x : ℝ → ℝ) t := one_mul _
        rcases j_opt with _ | j₀
        · by_cases hi₀ : i₀ ∈ s
          · refine hstep_sum sign ?_ fun t _ ⟨hsumm, htsum⟩ hSt ↦ ?_
            · have hΔs : ∑ i ∈ s, (sign • Δ) i x = sign * ψ x := by
                rw [← Finset.sum_erase_add s _ hi₀]
                have h0 : ∑ i ∈ s.erase i₀, (sign • Δ) i x = 0 :=
                  Finset.sum_eq_zero fun i hi ↦ by
                    have hne := Finset.ne_of_mem_erase hi
                    have hΔi : Δ i = 0 := by simp [Δ, hne]
                    change sign * Δ i x = 0; rw [hΔi]; change sign * 0 = 0; ring
                rw [h0, zero_add]; change sign * Δ i₀ x = _; simp [Δ]
              have hterm : ∀ i, (φ + sign • Δ) i x = φ i x + (sign • Δ) i x := fun _ ↦ rfl
              have hs_eq : (∑ i ∈ s, ∫ t, h i t * (x : ℝ → ℝ) t ∂μIcc) =
                  ∫ t, (∑ i ∈ s, h i t) * (x : ℝ → ℝ) t ∂μIcc := by
                rw [← integral_sum_finset s _ hint_each]
                exact integral_congr_ae (Eventually.of_forall fun t ↦ (Finset.sum_mul _ _ _).symm)
              simp_rw [hterm]
              rw [Finset.sum_add_distrib, hΔs]
              simp_rw [hh_repr, hψ, ← integral_const_mul]
              rw [hs_eq, ← integral_add hint_s (hint_g.const_mul sign)]
              exact integral_congr_ae (Eventually.of_forall fun t ↦ by ring)
            · by_cases ht1 : t ∈ E₁
              · have hS1 : S t ≤ 1 - η := hE₁_sum t ht1 rfl
                rw [hSt (hE₁_sub ht1)] at hS1
                have hs_le : ∑ i ∈ s, h i t ≤ ∑' k : ι, h k t :=
                  hsumm.sum_le_tsum s fun k _ ↦ (hh_bnd k t).1
                have := abs_le.1 (hsign_g_bnd t); linarith
              · rw [hg_out t ht1, mul_zero, add_zero]
                exact (hsumm.sum_le_tsum s fun k _ ↦ (hh_bnd k t).1).trans htsum
          · have heq : ∑ i ∈ s, (φ + sign • Δ) i x = ∑ i ∈ s, φ i x :=
              Finset.sum_congr rfl fun i hi ↦ by
                have hne : i ≠ i₀ := fun h ↦ hi₀ (h ▸ hi)
                have hΔi : Δ i = 0 := by simp [Δ, hne]
                change φ i x + sign * Δ i x = φ i x; rw [hΔi]; change φ i x + sign * 0 = φ i x; ring
            rw [heq]; exact hφ.2.1 s x hx
        · have hj₀_ne : j₀ ≠ i₀ := (hE₁_j₀ j₀ rfl).1
          by_cases hi₀ : i₀ ∈ s <;> by_cases hj₀ : j₀ ∈ s
          · have heq : ∑ i ∈ s, (φ + sign • Δ) i x = ∑ i ∈ s, φ i x := by
              have hterm : ∀ i, (φ + sign • Δ) i x = φ i x + (sign • Δ) i x := fun _ ↦ rfl
              simp_rw [hterm]
              rw [Finset.sum_add_distrib, add_eq_left]
              have hΔ_eq : ∀ i, (sign • Δ) i x =
                  (if i = i₀ then sign * ψ x else 0) + (if i = j₀ then -(sign * ψ x) else 0) :=
                fun i ↦ by
                  change sign * Δ i x = _
                  by_cases hi : i = i₀
                  · subst hi
                    simp [Δ, hj₀_ne.symm]
                  · by_cases hj : i = j₀
                    · subst hj
                      simp only [Δ, hj₀_ne, ↓reduceIte, zero_add]
                      change sign * (-(ψ x)) = -(sign * ψ x); ring
                    · simp only [Δ, hi, hj, Ne.symm hj, Option.some.injEq, ↓reduceIte, add_zero]
                      change sign * 0 = 0; ring
              simp_rw [hΔ_eq, Finset.sum_add_distrib]
              simp [hi₀, hj₀]
            rw [heq]; exact hφ.2.1 s x hx
          · refine hstep_sum sign ?_ fun t _ ⟨hsumm, htsum⟩ hSt ↦ ?_
            · have hΔs : ∑ i ∈ s, (sign • Δ) i x = sign * ψ x := by
                rw [← Finset.sum_erase_add s _ hi₀]
                have h0 : ∑ i ∈ s.erase i₀, (sign • Δ) i x = 0 :=
                  Finset.sum_eq_zero fun i hi ↦ by
                    have hni : i ≠ i₀ := Finset.ne_of_mem_erase hi
                    have hnj : j₀ ≠ i := fun h ↦ hj₀ (h ▸ Finset.mem_of_mem_erase hi)
                    have hΔi : Δ i = 0 := by simp [Δ, hni, hnj]
                    change sign * Δ i x = 0; rw [hΔi]; change sign * 0 = 0; ring
                rw [h0, zero_add]; change sign * Δ i₀ x = _; simp [Δ]
              have hterm : ∀ i, (φ + sign • Δ) i x = φ i x + (sign • Δ) i x := fun _ ↦ rfl
              have hs_eq : (∑ i ∈ s, ∫ t, h i t * (x : ℝ → ℝ) t ∂μIcc) =
                  ∫ t, (∑ i ∈ s, h i t) * (x : ℝ → ℝ) t ∂μIcc := by
                rw [← integral_sum_finset s _ hint_each]
                exact integral_congr_ae (Eventually.of_forall fun t ↦ (Finset.sum_mul _ _ _).symm)
              simp_rw [hterm]
              rw [Finset.sum_add_distrib, hΔs]
              simp_rw [hh_repr, hψ, ← integral_const_mul]
              rw [hs_eq, ← integral_add hint_s (hint_g.const_mul sign)]
              exact integral_congr_ae (Eventually.of_forall fun t ↦ by ring)
            · by_cases ht1 : t ∈ E₁
              · have hle_sum : ∑ i ∈ s, h i t + h j₀ t ≤ ∑' k : ι, h k t := by
                  have heq : ∑ i ∈ insert j₀ s, h i t = ∑ i ∈ s, h i t + h j₀ t := by
                    rw [Finset.sum_insert hj₀, add_comm]
                  rw [← heq]
                  exact hsumm.sum_le_tsum (insert j₀ s) fun k _ ↦ (hh_bnd k t).1
                have htsum' : ∑' k : ι, h k t ≤ 1 := hSt (hE₁_sub ht1) ▸ (hE₁_sub ht1).2.2
                have := abs_le.1 (hsign_g_bnd t); linarith [(hE₁_j₀ j₀ rfl).2 t ht1]
              · rw [hg_out t ht1, mul_zero, add_zero]
                exact (hsumm.sum_le_tsum s fun k _ ↦ (hh_bnd k t).1).trans htsum
          · refine hstep_sum (-sign) ?_ fun t _ ⟨hsumm, htsum⟩ hSt ↦ ?_
            · have hΔs : ∑ i ∈ s, (sign • Δ) i x = (-sign) * ψ x := by
                rw [← Finset.sum_erase_add s _ hj₀]
                have h0 : ∑ i ∈ s.erase j₀, (sign • Δ) i x = 0 :=
                  Finset.sum_eq_zero fun i hi ↦ by
                    have hnj : j₀ ≠ i := (Finset.ne_of_mem_erase hi).symm
                    have hni : i ≠ i₀ := fun h ↦ hi₀ (h ▸ Finset.mem_of_mem_erase hi)
                    have hΔi : Δ i = 0 := by simp [Δ, hni, hnj]
                    change sign * Δ i x = 0; rw [hΔi]; change sign * 0 = 0; ring
                rw [h0, zero_add]
                have hΔj : Δ j₀ = -StrongDual.toWeakDual ψ := by simp [Δ, hj₀_ne]
                change sign * Δ j₀ x = _
                rw [hΔj]
                change sign * (-ψ x) = -sign * ψ x
                ring
              have hterm : ∀ i, (φ + sign • Δ) i x = φ i x + (sign • Δ) i x := fun _ ↦ rfl
              have hs_eq : (∑ i ∈ s, ∫ t, h i t * (x : ℝ → ℝ) t ∂μIcc) =
                  ∫ t, (∑ i ∈ s, h i t) * (x : ℝ → ℝ) t ∂μIcc := by
                rw [← integral_sum_finset s _ hint_each]
                exact integral_congr_ae (Eventually.of_forall fun t ↦ (Finset.sum_mul _ _ _).symm)
              simp_rw [hterm]
              rw [Finset.sum_add_distrib, hΔs]
              simp_rw [hh_repr, hψ, ← integral_const_mul]
              rw [hs_eq, ← integral_add hint_s (hint_g.const_mul (-sign))]
              exact integral_congr_ae (Eventually.of_forall fun t ↦ by ring)
            · by_cases ht1 : t ∈ E₁
              · have hle_sum : ∑ i ∈ s, h i t + h i₀ t ≤ ∑' k : ι, h k t := by
                  have heq : ∑ i ∈ insert i₀ s, h i t = ∑ i ∈ s, h i t + h i₀ t := by
                    rw [Finset.sum_insert hi₀, add_comm]
                  rw [← heq]
                  exact hsumm.sum_le_tsum (insert i₀ s) fun k _ ↦ (hh_bnd k t).1
                have htsum' : ∑' k : ι, h k t ≤ 1 := hSt (hE₁_sub ht1) ▸ (hE₁_sub ht1).2.2
                have := abs_le.1 (hsign_g_bnd t); linarith [hE₁_i₀ t ht1]
              · rw [hg_out t ht1, mul_zero, add_zero]
                exact (hsumm.sum_le_tsum s fun k _ ↦ (hh_bnd k t).1).trans htsum
          · have heq : ∑ i ∈ s, (φ + sign • Δ) i x = ∑ i ∈ s, φ i x :=
              Finset.sum_congr rfl fun i hi ↦ by
                have hni : i ≠ i₀ := fun h ↦ hi₀ (h ▸ hi)
                have hnj : j₀ ≠ i := fun h ↦ hj₀ (h ▸ hi)
                have hΔi : Δ i = 0 := by simp [Δ, hni, hnj]
                change φ i x + sign * Δ i x = φ i x; rw [hΔi]; change φ i x + sign * 0 = φ i x; ring
            rw [heq]; exact hφ.2.1 s x hx
      · by_cases hi : i = i₀
        · subst hi
          have h0 : ψ |f i| = 0 := by rw [hψ]; exact horth_i₀
          have hΔi : Δ i = StrongDual.toWeakDual ψ := by simp [Δ]
          change θ ^ 2 ≤ φ i |f i| + sign * Δ i |f i|
          rw [hΔi]; change θ ^ 2 ≤ φ i |f i| + sign * ψ |f i|
          rw [h0, mul_zero, add_zero]; exact hφ.2.2 i
        · by_cases hj : j_opt = some i
          · have h0 : ψ |f i| = 0 := by rw [hψ]; exact horth_j₀ i hj
            have hΔi : Δ i = -StrongDual.toWeakDual ψ := by simp [Δ, hi, hj]
            change θ ^ 2 ≤ φ i |f i| + sign * Δ i |f i|
            rw [hΔi]; change θ ^ 2 ≤ φ i |f i| + sign * (-ψ |f i|)
            rw [h0, neg_zero, mul_zero, add_zero]; exact hφ.2.2 i
          · have hΔi : Δ i = 0 := by simp [Δ, hi, hj]
            change θ ^ 2 ≤ φ i |f i| + sign * Δ i |f i|
            rw [hΔi]; change θ ^ 2 ≤ φ i |f i| + sign * 0
            rw [mul_zero, add_zero]; exact hφ.2.2 i
    have hplus := hpert 1 (Or.inl rfl)
    have hminus := hpert (-1) (Or.inr rfl)
    have hseg : φ ∈ openSegment ℝ (φ + (1 : ℝ) • Δ) (φ + (-1 : ℝ) • Δ) :=
      ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num, by norm_num, by
        ext i : 1
        refine ContinuousLinearMap.ext fun x ↦ ?_
        change (1 / 2 : ℝ) * (φ i x + 1 * Δ i x) + (1 / 2 : ℝ) * (φ i x + (-1) * Δ i x) = φ i x
        ring⟩
    have heq := (mem_extremePoints.1 hφ_ext).2 (φ + (1 : ℝ) • Δ) hplus (φ + (-1 : ℝ) • Δ)
      hminus hseg
    have hΔ0 : Δ = 0 := by
      have := heq.1; rw [one_smul] at this; exact add_eq_left.1 this
    exact hΔ_ne hΔ0
  by_cases hcase1 : 0 < μIcc (E₀ ∩ {t | S t < 1})
  · let F_fam : ℕ → Set ℝ := fun m ↦ E₀ ∩ {t | S t ≤ 1 - (1 : ℝ) / (m + 1)}
    have hF_sub : E₀ ∩ {t | S t < 1} ⊆ ⋃ m : ℕ, F_fam m := by
      intro t ⟨htE, htS⟩
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 htS)
      have hm' : (1 : ℝ) / (m + 1) < 1 - S t := hm
      exact Set.mem_iUnion.2 ⟨m, htE, Set.mem_ofPred_eq.mpr (by linarith)⟩
    obtain ⟨m₁, hm₁_pos⟩ := exists_measure_pos_of_not_measure_iUnion_null
      (ne_of_gt (lt_of_lt_of_le hcase1 (measure_mono hF_sub)))
    let η : ℝ := min δ ((1 : ℝ) / (m₁ + 1))
    have hη : 0 < η := lt_min hδ (by positivity)
    let E₁ : Set ℝ := F_fam m₁
    have hE₁m : MeasurableSet E₁ := hE₀m.inter (measurableSet_le hS_meas measurable_const)
    obtain ⟨_, d, g, hg_meas, hg_bnd, hg_out, hg_nz, hsum_i₀, hd_orth⟩ :=
      exists_stepFun_data two_pos hE₁m hm₁_pos hη
        (fun B d ↦ ∑ k : Fin 2, d k * ∫ t in B k, |(f i₀ : ℝ → ℝ) t| ∂μIcc = 0)
        fun B ↦ by
          obtain ⟨c, hc_ne, hca⟩ :=
            exists_nonzero_orthogonal_fin2 fun k ↦ ∫ t in B k, |(f i₀ : ℝ → ℝ) t| ∂μIcc
          let M : ℝ := max |c 0| |c 1|
          have hM_pos : 0 < M := by
            by_contra hle; push Not at hle
            have hc0 : c 0 = 0 :=
              abs_eq_zero.1 (le_antisymm ((le_max_left _ _).trans hle) (abs_nonneg _))
            have hc1 : c 1 = 0 :=
              abs_eq_zero.1 (le_antisymm ((le_max_right _ _).trans hle) (abs_nonneg _))
            exact hc_ne (funext fun k ↦ by fin_cases k <;> assumption)
          refine ⟨fun k ↦ (η / M) * c k, fun hd0 ↦ hc_ne (funext fun k ↦
              (mul_eq_zero.1 (congrFun hd0 k)).resolve_left (div_pos hη hM_pos).ne'),
            fun k ↦ ?_, ?_⟩
          · rw [abs_mul, abs_of_nonneg (div_nonneg hη.le hM_pos.le)]
            have hck : |c k| ≤ M := by
              fin_cases k <;> [exact le_max_left _ _; exact le_max_right _ _]
            calc (η / M) * |c k| ≤ (η / M) * M := by gcongr
              _ = η := div_mul_cancel₀ η hM_pos.ne'
          · calc ∑ k : Fin 2, ((η / M) * c k) * ∫ t in B k, |(f i₀ : ℝ → ℝ) t| ∂μIcc
                = (η / M) * ∑ k : Fin 2, c k * ∫ t in B k, |(f i₀ : ℝ → ℝ) t| ∂μIcc := by
                  simp_rw [mul_assoc]; rw [← Finset.mul_sum]
              _ = (η / M) * 0 := by rw [hca]
              _ = 0 := mul_zero _
    exact hcontradict hη g hg_meas hg_bnd hg_out hg_nz none
      (fun _ ht ↦ ht.1)
      (fun t ht ↦ le_trans (min_le_left _ _) ht.1.1)
      (fun t ht _ ↦ by
        have hmin : η ≤ (1 : ℝ) / (m₁ + 1) := min_le_right _ _
        have hS : S t ≤ 1 - (1 : ℝ) / (m₁ + 1) := ht.2
        linarith)
      (fun _ h ↦ nomatch h)
      (hd_orth (f i₀) hsum_i₀)
      (fun _ h ↦ nomatch h)
  · rw [not_lt, nonpos_iff_eq_zero] at hcase1
    let N_null : Set ℝ := {t | ¬(S t = ∑' j : ι, h j t ∧ S t ≤ 1)}
    have hN_null : μIcc N_null = 0 := ae_iff.1 hS_ae
    have hE₀_diff_null : μIcc (E₀ \ {t | S t = 1}) = 0 := by
      have hsub_diff : E₀ \ {t | S t = 1} ⊆ E₀ ∩ {t | S t < 1} :=
        fun t ht ↦ ⟨ht.1, Set.mem_ofPred_eq.mpr (lt_of_le_of_ne ht.1.2.2 ht.2)⟩
      exact measure_mono_null hsub_diff hcase1
    have hE₀_eq1_pos : 0 < μIcc ((E₀ ∩ {t | S t = 1}) \ N_null) := by
      have hsub : E₀ ⊆ ((E₀ ∩ {t | S t = 1}) \ N_null) ∪ (E₀ \ {t | S t = 1}) ∪ N_null := by
        intro t ht
        by_cases hN : t ∈ N_null
        · exact Or.inr hN
        · by_cases hS1 : S t = 1
          · exact Or.inl (Or.inl ⟨⟨ht, hS1⟩, hN⟩)
          · exact Or.inl (Or.inr ⟨ht, hS1⟩)
      have hle1 : μIcc E₀ ≤
          μIcc (((E₀ ∩ {t | S t = 1}) \ N_null) ∪ (E₀ \ {t | S t = 1})) + μIcc N_null :=
        (measure_mono hsub).trans (measure_union_le _ _)
      have hle2 : μIcc (((E₀ ∩ {t | S t = 1}) \ N_null) ∪ (E₀ \ {t | S t = 1})) ≤
          μIcc ((E₀ ∩ {t | S t = 1}) \ N_null) + μIcc (E₀ \ {t | S t = 1}) :=
        measure_union_le _ _
      have hle : μIcc E₀ ≤
          μIcc ((E₀ ∩ {t | S t = 1}) \ N_null) + μIcc (E₀ \ {t | S t = 1}) + μIcc N_null :=
        hle1.trans (add_le_add_left hle2 _)
      rw [hE₀_diff_null, hN_null, add_zero, add_zero] at hle
      exact lt_of_lt_of_le hE₀_pos hle
    let Idx := {p : ι × ℕ // p.1 ≠ i₀}
    let G_fam : Idx → Set ℝ :=
      fun p ↦ E₀ ∩ {t | (1 : ℝ) / (p.1.2 + 1) ≤ h p.1.1 t}
    have hG_sub : (E₀ ∩ {t | S t = 1}) \ N_null ⊆ ⋃ p : Idx, G_fam p := by
      intro t ⟨⟨htE, htS1⟩, htN⟩
      rw [Set.mem_ofPred_eq, not_not] at htN
      have hex_j : ∃ j₀ : ι, j₀ ≠ i₀ ∧ 0 < h j₀ t := by
        by_contra hall; push Not at hall
        have hzero_other : ∀ j : ι, j ≠ i₀ → h j t = 0 := fun j hj ↦
          le_antisymm (hall j hj) (hh_bnd j t).1
        have htsum_eq : ∑' j : ι, h j t = h i₀ t := by
          rw [tsum_eq_single i₀ hzero_other]
        have hSt1 : S t = 1 := htS1
        have hSt_eq : S t = ∑' j : ι, h j t := htN.1
        have hle1 : h i₀ t ≤ 1 - δ := htE.2.1
        linarith
      obtain ⟨j₀, hj₀_ne, hj₀_pos⟩ := hex_j
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hj₀_pos
      exact Set.mem_iUnion.2 ⟨⟨(j₀, m), hj₀_ne⟩, htE, hm.le⟩
    obtain ⟨p₀, hp₀_pos⟩ := exists_measure_pos_of_not_measure_iUnion_null
      (ne_of_gt (lt_of_lt_of_le hE₀_eq1_pos (measure_mono hG_sub)))
    let j₀ : ι := p₀.1.1
    have hj₀_ne : j₀ ≠ i₀ := p₀.2
    let m₂ : ℕ := p₀.1.2
    let η : ℝ := min δ ((1 : ℝ) / (m₂ + 1))
    have hη : 0 < η := lt_min hδ (by positivity)
    let E₁ : Set ℝ := G_fam p₀
    have hE₁m : MeasurableSet E₁ :=
      hE₀m.inter (measurableSet_le measurable_const (hh_meas j₀))
    obtain ⟨_, d, g, hg_meas, hg_bnd, hg_out, hg_nz, ⟨hsum_i₀, hsum_j₀⟩, hd_orth⟩ :=
      exists_stepFun_data (by norm_num : 0 < 3) hE₁m hp₀_pos hη
        (fun B d ↦
          (∑ k : Fin 3, d k * ∫ t in B k, |(f i₀ : ℝ → ℝ) t| ∂μIcc = 0) ∧
          (∑ k : Fin 3, d k * ∫ t in B k, |(f j₀ : ℝ → ℝ) t| ∂μIcc = 0))
        fun B ↦ by
          obtain ⟨c, hc_ne, hca, hcb⟩ := exists_nonzero_orthogonal_fin3
            (fun k ↦ ∫ t in B k, |(f i₀ : ℝ → ℝ) t| ∂μIcc)
            (fun k ↦ ∫ t in B k, |(f j₀ : ℝ → ℝ) t| ∂μIcc)
          let M : ℝ := max (max |c 0| |c 1|) |c 2|
          have hM_pos : 0 < M := by
            by_contra hle; push Not at hle
            have h01 : max |c 0| |c 1| ≤ 0 := (le_max_left _ _).trans hle
            have hc0 : c 0 = 0 :=
              abs_eq_zero.1 (le_antisymm ((le_max_left _ _).trans h01) (abs_nonneg _))
            have hc1 : c 1 = 0 :=
              abs_eq_zero.1 (le_antisymm ((le_max_right _ _).trans h01) (abs_nonneg _))
            have hc2 : c 2 = 0 :=
              abs_eq_zero.1 (le_antisymm ((le_max_right _ _).trans hle) (abs_nonneg _))
            exact hc_ne (funext fun k ↦ by fin_cases k <;> assumption)
          refine ⟨fun k ↦ (η / M) * c k, fun hd0 ↦ hc_ne (funext fun k ↦
              (mul_eq_zero.1 (congrFun hd0 k)).resolve_left (div_pos hη hM_pos).ne'),
            fun k ↦ ?_, ?_, ?_⟩
          · rw [abs_mul, abs_of_nonneg (div_nonneg hη.le hM_pos.le)]
            have hck : |c k| ≤ M := by
              fin_cases k
              · exact (le_max_left _ _).trans (le_max_left _ _)
              · exact (le_max_right _ _).trans (le_max_left _ _)
              · exact le_max_right _ _
            calc (η / M) * |c k| ≤ (η / M) * M := by gcongr
              _ = η := div_mul_cancel₀ η hM_pos.ne'
          · calc ∑ k : Fin 3, ((η / M) * c k) * ∫ t in B k, |(f i₀ : ℝ → ℝ) t| ∂μIcc
                = (η / M) * ∑ k : Fin 3, c k * ∫ t in B k, |(f i₀ : ℝ → ℝ) t| ∂μIcc := by
                  simp_rw [mul_assoc]; rw [← Finset.mul_sum]
              _ = (η / M) * 0 := by rw [hca]
              _ = 0 := mul_zero _
          · calc ∑ k : Fin 3, ((η / M) * c k) * ∫ t in B k, |(f j₀ : ℝ → ℝ) t| ∂μIcc
                = (η / M) * ∑ k : Fin 3, c k * ∫ t in B k, |(f j₀ : ℝ → ℝ) t| ∂μIcc := by
                  simp_rw [mul_assoc]; rw [← Finset.mul_sum]
              _ = (η / M) * 0 := by rw [hcb]
              _ = 0 := mul_zero _
    exact hcontradict hη g hg_meas hg_bnd hg_out hg_nz (some j₀)
      (fun _ ht ↦ ht.1)
      (fun t ht ↦ le_trans (min_le_left _ _) ht.1.1)
      (fun _ _ h ↦ nomatch h)
      (fun j' hj ↦ by cases hj; exact ⟨hj₀_ne, fun t ht ↦ le_trans (min_le_right _ _) ht.2⟩)
      (hd_orth (f i₀) hsum_i₀)
      (fun j' hj ↦ by cases hj; exact hd_orth (f j₀) hsum_j₀)

local instance instDorLocallyConvexWeakDual :
    LocallyConvexSpace ℝ (WeakDual ℝ (lpUnitInterval ℝ 1)) :=
  inferInstanceAs <| LocallyConvexSpace ℝ (WeakBilin (topDualPairing ℝ (lpUnitInterval ℝ 1)))

private lemma exists_disjoint_sets_of_dorDualSet_nonempty {ι : Type*} [Countable ι]
    (f : ι → lpUnitInterval ℝ 1) {θ : ℝ} (hne : (dorDualSet f θ).Nonempty) :
    ∃ A : ι → Set ℝ, (∀ i, MeasurableSet (A i)) ∧ Pairwise (Disjoint on A) ∧
      (∀ i, A i ⊆ Set.Icc (0 : ℝ) 1) ∧
      ∀ i, θ ^ 2 ≤ ∫ t in A i, |(f i : ℝ → ℝ) t| ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  classical
  obtain ⟨φ, hφ_ext⟩ := (dorDualSet_isCompact f θ).extremePoints_nonempty hne
  obtain ⟨h, hh_meas, hh_bnd, hh_repr, hh_sum⟩ := exists_density_of_mem_dorDualSet hφ_ext.1
  have h01 := dor_ae_zero_or_one_of_extremePoint hφ_ext hh_meas hh_bnd hh_repr hh_sum
  let A₀ : ι → Set ℝ := fun i ↦ {t ∈ Set.Icc (0 : ℝ) 1 | h i t = 1}
  have hA₀m : ∀ i, MeasurableSet (A₀ i) := fun i ↦
    measurableSet_Icc.inter (measurableSet_eq_fun (hh_meas i) measurable_const)
  have hA₀_disj : ∀ i j, i ≠ j → μIcc (A₀ i ∩ A₀ j) = 0 := fun i j hij ↦ by
    have hsub : A₀ i ∩ A₀ j ⊆ {t | ¬ (Summable (fun k ↦ h k t) ∧ ∑' k, h k t ≤ 1)} := by
      intro t ⟨hti, htj⟩ ⟨hsumm, hle⟩
      have h2 : h i t + h j t ≤ ∑' k, h k t := by
        rw [← Finset.sum_pair (f := fun k ↦ h k t) hij]
        exact hsumm.sum_le_tsum {i, j} fun k _ ↦ (hh_bnd k t).1
      rw [hti.2, htj.2] at h2; linarith
    exact measure_mono_null hsub (ae_iff.1 hh_sum)
  let A : ι → Set ℝ := fun i ↦ A₀ i \ ⋃ (j : ι) (_ : j ≠ i), A₀ j
  refine ⟨A, fun i ↦ (hA₀m i).diff
      (MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦ hA₀m j),
    fun i j hij ↦ Set.disjoint_left.2 fun t hti htj ↦
      hti.2 (Set.mem_iUnion₂.2 ⟨j, hij.symm, htj.1⟩),
    fun i _ ht ↦ ht.1.1, fun i ↦ ?_⟩
  have hdiff_null : μIcc (A₀ i \ A i) = 0 := by
    have hsub : A₀ i \ A i ⊆ ⋃ (j : ι) (_ : j ≠ i), (A₀ i ∩ A₀ j) := by
      intro t ⟨ht1, ht2⟩
      simp only [A, Set.mem_sdiff, not_and, not_not] at ht2
      obtain ⟨j, hj, htj⟩ := Set.mem_iUnion₂.1 (ht2 ht1)
      exact Set.mem_iUnion₂.2 ⟨j, hj, ht1, htj⟩
    refine measure_mono_null hsub ?_
    rw [measure_iUnion_null_iff]; intro j
    rw [measure_iUnion_null_iff]; intro hj
    exact hA₀_disj i j hj.symm
  have hIcc_ae : ∀ᵐ t ∂μIcc, t ∈ Set.Icc (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Icc
  have hae_A : ∀ᵐ t ∂μIcc, t ∈ A i ↔ t ∈ A₀ i := by
    have hnot_diff : ∀ᵐ t ∂μIcc, t ∉ A₀ i \ A i := by
      rw [ae_iff]
      exact measure_mono_null (fun t ht ↦ by simpa [Set.mem_sdiff] using ht) hdiff_null
    filter_upwards [hnot_diff] with t ht
    constructor
    · exact fun h ↦ h.1
    · intro h; by_contra hna; exact ht ⟨h, hna⟩
  have hae_ind : (fun t ↦ h i t * ((|f i| : lpUnitInterval ℝ 1) : ℝ → ℝ) t) =ᵐ[μIcc]
      (A i).indicator (fun t ↦ |(f i : ℝ → ℝ) t|) := by
    filter_upwards [h01 i, hIcc_ae, hae_A, coeFn_abs_ae (f i)] with t ht01 htIcc htA htabs
    rw [htabs]
    rcases ht01 with h0 | h1
    · have hnot : t ∉ A i := fun hti ↦ by linarith [(htA.1 hti).2, h0]
      simp [h0, hnot]
    · have hmem : t ∈ A i := htA.2 ⟨htIcc, h1⟩
      simp [h1, hmem]
  have hAm : MeasurableSet (A i) :=
    (hA₀m i).diff (MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦ hA₀m j)
  calc θ ^ 2 ≤ φ i |f i| := hφ_ext.1.2.2 i
    _ = ∫ t, h i t * ((|f i| : lpUnitInterval ℝ 1) : ℝ → ℝ) t ∂μIcc := hh_repr i |f i|
    _ = ∫ t, (A i).indicator (fun t ↦ |(f i : ℝ → ℝ) t|) t ∂μIcc := integral_congr_ae hae_ind
    _ = ∫ t in A i, |(f i : ℝ → ℝ) t| ∂μIcc := integral_indicator hAm

end DorDisjointHelpers

/-! ### Section 4: Public finite and countable Dor disjointness theorems -/

/-- **Dor's disjointness lemma (finite version)** in `L¹([0, 1]; ℝ)` (L. E. Dor, *On projections
in `L₁`*, Ann. of Math. **102** (1975), 463--474): if `f₀, ..., f_{n-1} ∈ L¹([0, 1]; ℝ)` satisfy
`‖fᵢ‖₁ ≤ 1` and `θ ∑ |aᵢ| ≤ ‖∑ aᵢ fᵢ‖₁` for all scalar combinations `a : Fin n → ℝ`, then there
exist pairwise disjoint measurable sets `A₀, ..., A_{n-1} ⊆ [0, 1]` such that
`θ² ≤ ∫_{Aᵢ} |fᵢ(t)| dt` for every `i`. -/
theorem dor_disjoint_sets_fin {n : ℕ} (f : Fin n → lpUnitInterval ℝ 1) {θ : ℝ} (hθ : 0 ≤ θ)
    (hf_norm : ∀ i, ‖f i‖ ≤ 1)
    (hf_l1 : ∀ a : Fin n → ℝ, θ * ∑ i, |a i| ≤ ‖∑ i, a i • f i‖) :
    ∃ A : Fin n → Set ℝ, (∀ i, MeasurableSet (A i)) ∧ Pairwise (Disjoint on A) ∧
      (∀ i, A i ⊆ Set.Icc (0 : ℝ) 1) ∧
      ∀ i, θ ^ 2 ≤ ∫ t in A i, |(f i : ℝ → ℝ) t| ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  by_cases hn : n = 0
  · subst hn
    exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  · have : NeZero n := ⟨hn⟩
    rcases eq_or_lt_of_le hθ with rfl | hθ_pos
    · exact ⟨fun _ ↦ ∅, fun _ ↦ MeasurableSet.empty, fun _ _ _ ↦ disjoint_empty _,
        fun _ ↦ Set.empty_subset _, fun _ ↦ by simp⟩
    · exact exists_disjoint_sets_of_dorDualSet_nonempty f
        (dorDualSet_fin_nonempty f hθ_pos hf_norm hf_l1)

/-- **Dor's disjointness lemma (countable version)** in `L¹([0, 1]; ℝ)` (L. E. Dor, *On
projections in `L₁`*, Ann. of Math. **102** (1975), 463--474): if `(fᵢ)_{i ∈ ℕ}` in
`L¹([0, 1]; ℝ)` satisfies `‖fᵢ‖₁ ≤ 1` for all `i` and `θ ∑_{i < n} |aᵢ| ≤ ‖∑_{i < n} aᵢ fᵢ‖₁`
for all `n : ℕ` and `a : Fin n → ℝ`, then there exist pairwise disjoint measurable sets
`Aᵢ ⊆ [0, 1]` such that `θ² ≤ ∫_{Aᵢ} |fᵢ(t)| dt` for every `i`. -/
theorem dor_disjoint_sets (f : ℕ → lpUnitInterval ℝ 1) {θ : ℝ} (hθ : 0 ≤ θ)
    (hf_norm : ∀ i, ‖f i‖ ≤ 1)
    (hf_l1 : ∀ (n : ℕ) (a : Fin n → ℝ), θ * ∑ i, |a i| ≤ ‖∑ i, a i • f i‖) :
    ∃ A : ℕ → Set ℝ, (∀ i, MeasurableSet (A i)) ∧ Pairwise (Disjoint on A) ∧
      (∀ i, A i ⊆ Set.Icc (0 : ℝ) 1) ∧
      ∀ i, θ ^ 2 ≤ ∫ t in A i, |(f i : ℝ → ℝ) t| ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  rcases eq_or_lt_of_le hθ with rfl | hθ_pos
  · exact ⟨fun _ ↦ ∅, fun _ ↦ MeasurableSet.empty, fun _ _ _ ↦ disjoint_empty _,
      fun _ ↦ Set.empty_subset _, fun _ ↦ by simp⟩
  · exact exists_disjoint_sets_of_dorDualSet_nonempty f
      (dorDualSet_nat_nonempty f hθ_pos hf_norm hf_l1)

end MeasureTheory

end
