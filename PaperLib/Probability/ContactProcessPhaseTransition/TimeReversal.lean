module

public import PaperLib.Probability.ContactProcessPhaseTransition.PoissonShift

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Measure-Preserving Finite-Horizon Time Reversal of the Canonical Poisson Graphical Space

This module constructs an explicit measurable, measure-preserving time-reversal operator on the
canonical Poisson graphical probability space `ProbabilityTheory.ContactGraphicalSample` over any
finite horizon `[0, T]`, together with almost-sure pathwise agreement with `HarrisEnv.timeRev` and
distributional self-duality for the backward (dual) infected set process.

## Main declarations

* `ProbabilityTheory.timeRevStream`, `ProbabilityTheory.measurable_timeRevStream`,
  `ProbabilityTheory.measurePreserving_timeRevStream`: single-stream horizon-`u` time reversal of
  unit-rate exponential inter-arrival streams via an exact piecewise-affine involution on each
  arrival-count slice, preserving `poissonStreamMeasure`.
* `ProbabilityTheory.timeRevSample`, `ProbabilityTheory.measurable_timeRevSample`,
  `ProbabilityTheory.measurePreserving_timeRevSample`: graphical-space horizon-`T` time reversal
  reversing recovery streams on `[0, T]` and directed arrow streams on `[0, rate * T]` while
  swapping `(u, v) ↔ (v, u)`, preserving `contactGraphicalMeasure V`.
* `ProbabilityTheory.hasOpenPath_timeRevSample_iff`,
  `ProbabilityTheory.ae_hasOpenPath_timeRevSample_iff`,
  `ProbabilityTheory.ae_infectedSet_timeRevSample_eq`: deterministic and almost-sure agreement of
  open infection paths and infected sets on `[0, T]` under `timeRevSample`.
* `ProbabilityTheory.dualInfectedSet`,
  `ProbabilityTheory.ae_dualInfectedSet_eq_infectedSet_timeRevSample`,
  `ProbabilityTheory.measureReal_dual_event_eq`,
  `ProbabilityTheory.measureReal_dualInfectedSet_eq`,
  `ProbabilityTheory.hasOpenPath_inter_dualInfectedSet_iff`: backward (dual) infected set process,
  simultaneous law equality across `[0, t]`, and pathwise forward-backward intersection duality.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory SimpleGraph TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Finite-dimensional affine involution on arrival-count slices -/

section AffineSlice

private def revLinearFun (m : ℕ) (v : Fin (m + 2) → ℝ) (i : Fin (m + 2)) : ℝ :=
  if i.val = 0 then -∑ j : Fin (m + 1), v j.castSucc
  else if h : i.val < m + 1 then v ⟨m + 1 - i.val, by omega⟩
  else v 0 + ∑ j : Fin (m + 2), v j

private def revLinear (m : ℕ) : (Fin (m + 2) → ℝ) →ₗ[ℝ] (Fin (m + 2) → ℝ) where
  toFun := revLinearFun m
  map_add' x y := by
    ext i; dsimp [revLinearFun]
    split_ifs <;> simp [Finset.sum_add_distrib, add_assoc, add_left_comm, add_comm]
  map_smul' c x := by
    ext i; dsimp [revLinearFun]
    split_ifs <;> simp [Finset.mul_sum, mul_add]

private def revShift (u : ℝ) (m : ℕ) (i : Fin (m + 2)) : ℝ :=
  if i.val = 0 then u else if i.val < m + 1 then 0 else -u

private def revPrefix (u : ℝ) : (n : ℕ) → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)
  | 0, v => v
  | m + 1, v => revLinear m v + revShift u m

private lemma sum_castSucc_revShift (u : ℝ) (m : ℕ) :
    ∑ j : Fin (m + 1), revShift u m j.castSucc = u := by
  rw [Fin.sum_univ_succ, Finset.sum_eq_zero fun _ _ ↦ by simp [revShift]]; simp [revShift]

private lemma sum_univ_revShift (u : ℝ) (m : ℕ) :
    ∑ j : Fin (m + 2), revShift u m j = 0 := by
  rw [Fin.sum_univ_castSucc, sum_castSucc_revShift]; simp [revShift]

private lemma sum_castSucc_revLinear (m : ℕ) (v : Fin (m + 2) → ℝ) :
    ∑ j : Fin (m + 1), revLinear m v j.castSucc = -v 0 := by
  rw [Fin.sum_univ_succ]
  have hmid : ∑ j : Fin m, revLinear m v j.succ.castSucc = ∑ j : Fin m, v j.succ.castSucc := by
    refine Fintype.sum_equiv Fin.revPerm _ _ fun j ↦ ?_
    change revLinearFun m v j.succ.castSucc = v (Fin.revPerm j).succ.castSucc
    have hj0 : (j.succ.castSucc : Fin (m + 2)).val ≠ 0 := by simp
    have hjl : (j.succ.castSucc : Fin (m + 2)).val < m + 1 := by simp [Fin.is_lt]
    simp only [revLinearFun, hj0, ↓reduceIte, hjl, ↓reduceDIte]
    exact congrArg v (Fin.ext (by simp [Fin.val_rev]; omega))
  have h0 : revLinear m v (0 : Fin (m + 1)).castSucc = -∑ j : Fin (m + 1), v j.castSucc := by
    simp [revLinear, revLinearFun]
  rw [h0, hmid, Fin.sum_univ_succ, Fin.castSucc_zero]; ring

private lemma sum_univ_revLinear (m : ℕ) (v : Fin (m + 2) → ℝ) :
    ∑ j : Fin (m + 2), revLinear m v j = ∑ j : Fin (m + 2), v j := by
  rw [Fin.sum_univ_castSucc, sum_castSucc_revLinear]
  have hlast : revLinear m v (Fin.last (m + 1)) = v 0 + ∑ j : Fin (m + 2), v j := by
    simp [revLinear, revLinearFun]
  rw [hlast]; ring

private lemma revLinear_comp_self (m : ℕ) : (revLinear m).comp (revLinear m) = LinearMap.id := by
  refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
  change revLinearFun m (revLinear m v) i = v i
  by_cases hi0 : i.val = 0
  · obtain rfl : i = 0 := Fin.ext hi0; simp [revLinearFun, sum_castSucc_revLinear]
  · by_cases hil : i.val < m + 1
    · simp only [revLinearFun, hi0, ↓reduceIte, hil, ↓reduceDIte]
      change revLinearFun m v ⟨m + 1 - i.val, _⟩ = v i
      have h1 : m + 1 - i.val ≠ 0 := by omega
      have h2 : m + 1 - i.val < m + 1 := by omega
      simp only [revLinearFun, h1, ↓reduceIte, h2, ↓reduceDIte]
      exact congrArg v (Fin.ext (by dsimp; omega))
    · obtain rfl : i = Fin.last (m + 1) := Fin.ext (by have := i.is_lt; simp; omega)
      have h0 : revLinear m v 0 = -∑ j : Fin (m + 1), v j.castSucc := by
        simp [revLinear, revLinearFun]
      simp only [revLinearFun, Fin.val_last, Nat.succ_ne_zero, ↓reduceIte, lt_self_iff_false,
        ↓reduceDIte, sum_univ_revLinear, h0]
      rw [Fin.sum_univ_castSucc (f := v)]; ring

private lemma revLinear_revShift (u : ℝ) (m : ℕ) :
    revLinear m (revShift u m) = -revShift u m := by
  ext i; change revLinearFun m (revShift u m) i = -revShift u m i
  by_cases hi0 : i.val = 0
  · simp only [revLinearFun, hi0, ↓reduceIte, sum_castSucc_revShift]; simp [revShift, hi0]
  · by_cases hil : i.val < m + 1
    · have h1 : m + 1 - i.val ≠ 0 := by omega
      have h2 : m + 1 - i.val < m + 1 := by omega
      simp only [revLinearFun, hi0, ↓reduceIte, hil, ↓reduceDIte]; simp [revShift, hi0, hil, h1, h2]
    · have h0 : revShift u m 0 = u := by simp [revShift]
      simp only [revLinearFun, hi0, ↓reduceIte, hil, ↓reduceDIte, sum_univ_revShift, h0, add_zero]
      simp [revShift, hi0, hil]

private lemma revPrefix_revPrefix (u : ℝ) (n : ℕ) (v : Fin (n + 1) → ℝ) :
    revPrefix u n (revPrefix u n v) = v := by
  cases n with
  | zero => rfl
  | succ m =>
    have hid : revLinear m (revLinear m v) = v := LinearMap.congr_fun (revLinear_comp_self m) v
    simp only [revPrefix, map_add, hid, revLinear_revShift, add_assoc, neg_add_cancel, add_zero]

private lemma sum_castSucc_revPrefix (u : ℝ) (m : ℕ) (v : Fin (m + 2) → ℝ) :
    ∑ j : Fin (m + 1), revPrefix u (m + 1) v j.castSucc = u - v 0 := by
  simp only [revPrefix, Pi.add_apply, Finset.sum_add_distrib, sum_castSucc_revLinear,
    sum_castSucc_revShift]; ring

private lemma sum_univ_revPrefix (u : ℝ) (m : ℕ) (v : Fin (m + 2) → ℝ) :
    ∑ j : Fin (m + 2), revPrefix u (m + 1) v j = ∑ j : Fin (m + 2), v j := by
  simp only [revPrefix, Pi.add_apply, Finset.sum_add_distrib, sum_univ_revLinear,
    sum_univ_revShift, add_zero]

private lemma measurable_revPrefix (u : ℝ) (n : ℕ) : Measurable (revPrefix u n) := by
  cases n with
  | zero => exact measurable_id
  | succ m => exact (LinearMap.continuous_on_pi (revLinear m)).measurable.add measurable_const

private lemma measurePreserving_revPrefix_volume (u : ℝ) (n : ℕ) :
    MeasurePreserving (revPrefix u n) volume volume := by
  cases n with
  | zero => exact MeasurePreserving.id _
  | succ m =>
    refine ⟨measurable_revPrefix u (m + 1), ?_⟩
    have hdet_sq : LinearMap.det (revLinear m) * LinearMap.det (revLinear m) = 1 := by
      rw [← LinearMap.det_comp, revLinear_comp_self, LinearMap.det_id]
    have hdet_ne : LinearMap.det (revLinear m) ≠ 0 := fun h0 ↦ by simp [h0] at hdet_sq
    have habs : |(LinearMap.det (revLinear m))⁻¹| = 1 := by
      rcases mul_self_eq_one_iff.mp hdet_sq with h | h <;> simp [h]
    have hlin : Measure.map (revLinear m) (volume : Measure (Fin (m + 2) → ℝ)) = volume := by
      rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi hdet_ne, habs, ENNReal.ofReal_one,
        one_smul]
    rw [show revPrefix u (m + 1) = (· + revShift u m) ∘ revLinear m from rfl,
      ← Measure.map_map (measurable_add_const (revShift u m))
        (LinearMap.continuous_on_pi (revLinear m)).measurable,
      hlin, (measurePreserving_add_right volume (revShift u m)).map_eq]

private def sliceDomain (u : ℝ) : (n : ℕ) → Set (Fin (n + 1) → ℝ)
  | 0 => {v | 0 < v 0 ∧ u < v 0}
  | m + 1 =>
    {v | (∀ i, 0 < v i) ∧ (∑ i : Fin (m + 1), v i.castSucc) < u ∧ u < ∑ i : Fin (m + 2), v i}

private lemma measurableSet_sliceDomain (u : ℝ) (n : ℕ) : MeasurableSet (sliceDomain u n) := by
  cases n with
  | zero =>
    exact (measurableSet_lt measurable_const (measurable_pi_apply 0)).inter
      (measurableSet_lt measurable_const (measurable_pi_apply 0))
  | succ m =>
    have hpos : MeasurableSet {v : Fin (m + 2) → ℝ | ∀ i, 0 < v i} := by
      rw [show {v : Fin (m + 2) → ℝ | ∀ i, 0 < v i} = ⋂ i, {v | 0 < v i} from by ext; simp]
      exact MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const (measurable_pi_apply i)
    exact hpos.inter <|
      (measurableSet_lt (Finset.measurable_sum (Finset.univ : Finset (Fin (m + 1)))
        fun i _ ↦ measurable_pi_apply (X := fun _ : Fin (m + 2) ↦ ℝ) i.castSucc)
        measurable_const).inter
      (measurableSet_lt measurable_const (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i))

private lemma revPrefix_mem_sliceDomain {u : ℝ} {n : ℕ} {v : Fin (n + 1) → ℝ}
    (hv : v ∈ sliceDomain u n) : revPrefix u n v ∈ sliceDomain u n := by
  cases n with
  | zero => exact hv
  | succ m =>
    rcases hv with ⟨hpos, hlt, hgt⟩
    refine ⟨fun i ↦ ?_, by rw [sum_castSucc_revPrefix]; linarith [hpos 0],
      by rw [sum_univ_revPrefix]; exact hgt⟩
    change revLinearFun m v i + revShift u m i > 0
    by_cases hi0 : i.val = 0
    · simp only [revLinearFun, revShift, hi0, ↓reduceIte]; linarith
    · by_cases hil : i.val < m + 1
      · simp only [revLinearFun, revShift, hi0, ↓reduceIte, hil, ↓reduceDIte, add_zero]
        exact hpos _
      · simp only [revLinearFun, revShift, hi0, ↓reduceIte, hil, ↓reduceDIte]; linarith [hpos 0]

private lemma pi_expMeasure_eq_withDensity (k : ℕ) :
    Measure.pi (fun _ : Fin k ↦ expMeasure 1) =
      volume.withDensity (fun x : Fin k → ℝ ↦ ∏ i : Fin k, exponentialPDF 1 (x i)) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  induction k with
  | zero =>
    refine Measure.pi_eq fun s _ ↦ ?_
    rw [withDensity_apply _ (MeasurableSet.univ_pi fun i ↦ Fin.elim0 i),
      show Set.univ.pi s = Set.univ from by ext x; simp]; simp [volume_pi]
  | succ k ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0
    have hmp_exp := (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ expMeasure 1) 0).symm
    have hmp_vol : MeasurePreserving e.symm
        ((volume : Measure ℝ).prod (volume : Measure (Fin k → ℝ)))
        (volume : Measure (Fin (k + 1) → ℝ)) := by
      simpa only [volume_pi] using
        (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ (volume : Measure ℝ)) 0).symm
    have hpdf : Measurable (exponentialPDF 1) := (measurable_exponentialPDFReal 1).ennreal_ofReal
    have hm1 : Measurable (fun x : Fin k → ℝ ↦ ∏ i : Fin k, exponentialPDF 1 (x i)) :=
      Finset.measurable_prod _ fun i _ ↦ hpdf.comp (measurable_pi_apply i)
    have hm2 : Measurable (fun x : Fin (k + 1) → ℝ ↦ ∏ i : Fin (k + 1), exponentialPDF 1 (x i)) :=
      Finset.measurable_prod _ fun i _ ↦ hpdf.comp (measurable_pi_apply i)
    ext s hs
    rw [← hmp_exp.map_eq, Measure.map_apply e.symm.measurable hs, ih,
      TauCeti.Probability.expMeasure_eq_withDensity 1, prod_withDensity hpdf hm1,
      withDensity_apply _ (e.symm.measurable hs), withDensity_apply _ hs, ← hmp_vol.map_eq,
      setLIntegral_map hs hm2 e.symm.measurable]
    exact setLIntegral_congr_fun (e.symm.measurable hs) fun p _ ↦ by
      rw [Fin.prod_univ_succ]; simp [e]

private lemma measurePreserving_revPrefix_expMeasure (u : ℝ) (n : ℕ) :
    MeasurePreserving (revPrefix u n)
      ((Measure.pi fun _ : Fin (n + 1) ↦ expMeasure 1).restrict (sliceDomain u n))
      ((Measure.pi fun _ : Fin (n + 1) ↦ expMeasure 1).restrict (sliceDomain u n)) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  cases n with
  | zero => exact MeasurePreserving.id _
  | succ m =>
    refine ⟨measurable_revPrefix u (m + 1), ?_⟩
    let g : (Fin (m + 2) → ℝ) → ℝ≥0∞ := fun x ↦ ∏ i : Fin (m + 2), exponentialPDF 1 (x i)
    have hg_meas : Measurable g := Finset.measurable_prod _ fun i _ ↦
      (measurable_exponentialPDFReal 1).ennreal_ofReal.comp (measurable_pi_apply i)
    have hD : MeasurableSet (sliceDomain u (m + 1)) := measurableSet_sliceDomain u (m + 1)
    have hg_eq : ∀ v ∈ sliceDomain u (m + 1), g (revPrefix u (m + 1) v) = g v := fun v hv ↦ by
      have hval : ∀ x : Fin (m + 2) → ℝ, (∀ i, 0 < x i) →
          g x = ENNReal.ofReal (Real.exp (-∑ i : Fin (m + 2), x i)) := fun x hx ↦ by
        rw [show g x = ∏ i : Fin (m + 2), ENNReal.ofReal (Real.exp (-x i)) from
            Finset.prod_congr rfl fun i _ ↦ by
              rw [exponentialPDF_of_nonneg (hx i).le, one_mul, one_mul],
          ← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ Real.exp_nonneg _),
          ← Real.exp_sum, Finset.sum_neg_distrib]
      rw [hval _ (revPrefix_mem_sliceDomain hv).1, hval _ hv.1, sum_univ_revPrefix]
    ext A hA
    rw [Measure.map_apply (measurable_revPrefix u (m + 1)) hA,
      Measure.restrict_apply (measurable_revPrefix u (m + 1) hA), Measure.restrict_apply hA]
    have hpre : revPrefix u (m + 1) ⁻¹' A ∩ sliceDomain u (m + 1) =
        revPrefix u (m + 1) ⁻¹' (A ∩ sliceDomain u (m + 1)) := by
      ext v; simp only [Set.mem_inter_iff, Set.mem_preimage]
      exact ⟨fun ⟨ha, hd⟩ ↦ ⟨ha, revPrefix_mem_sliceDomain hd⟩, fun ⟨ha, hd⟩ ↦
        ⟨ha, by simpa only [revPrefix_revPrefix] using revPrefix_mem_sliceDomain hd⟩⟩
    rw [hpre, pi_expMeasure_eq_withDensity (m + 2),
      withDensity_apply _ (measurable_revPrefix u (m + 1) (hA.inter hD)),
      withDensity_apply _ (hA.inter hD)]
    have hcongr : ∫⁻ x in revPrefix u (m + 1) ⁻¹' (A ∩ sliceDomain u (m + 1)), g x ∂volume =
        ∫⁻ x in revPrefix u (m + 1) ⁻¹' (A ∩ sliceDomain u (m + 1)),
          g (revPrefix u (m + 1) x) ∂volume :=
      setLIntegral_congr_fun (measurable_revPrefix u (m + 1) (hA.inter hD)) fun x hx ↦
        (hg_eq x (by simpa only [revPrefix_revPrefix] using revPrefix_mem_sliceDomain hx.2)).symm
    rw [hcongr, ← lintegral_indicator (measurable_revPrefix u (m + 1) (hA.inter hD)),
      ← lintegral_indicator (hA.inter hD)]
    have hind : ∀ x, (revPrefix u (m + 1) ⁻¹' (A ∩ sliceDomain u (m + 1))).indicator
        (fun x ↦ g (revPrefix u (m + 1) x)) x =
        (A ∩ sliceDomain u (m + 1)).indicator g (revPrefix u (m + 1) x) := fun x ↦ by
      by_cases hx : revPrefix u (m + 1) x ∈ A ∩ sliceDomain u (m + 1) <;>
        simp only [Set.indicator, Set.mem_preimage, hx, ↓reduceIte]
    simp_rw [hind]
    exact (measurePreserving_revPrefix_volume u (m + 1)).lintegral_comp
      (hg_meas.indicator (hA.inter hD))

end AffineSlice

/-! ### Prefix-tail factorization and single-stream time reversal -/

section SingleStreamReversal

private def splitStream (n : ℕ) : (ℕ → ℝ) ≃ᵐ (Fin (n + 1) → ℝ) × (ℕ → ℝ) where
  toFun w := (fun i : Fin (n + 1) ↦ w i, fun k ↦ w (n + 1 + k))
  invFun p k := if hk : k < n + 1 then p.1 ⟨k, hk⟩ else p.2 (k - (n + 1))
  left_inv w := by
    ext k; by_cases hk : k < n + 1
    · simp [hk]
    · simp only [hk, ↓reduceDIte]; congr 1; omega
  right_inv p := by
    ext k
    · change (if hk : k.val < n + 1 then p.1 ⟨k.val, hk⟩ else p.2 (k.val - (n + 1))) = p.1 k
      rw [dite_eq_left k.is_lt]
    · change (if hk : n + 1 + k < n + 1 then p.1 ⟨n + 1 + k, hk⟩
        else p.2 (n + 1 + k - (n + 1))) = p.2 k
      rw [dite_eq_right (by omega), Nat.add_sub_cancel_left]
  measurable_toFun :=
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val).prodMk
      (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (n + 1 + k))
  measurable_invFun := measurable_pi_iff.mpr fun k ↦ by
    change Measurable fun p : (Fin (n + 1) → ℝ) × (ℕ → ℝ) ↦
      if hk : k < n + 1 then p.1 ⟨k, hk⟩ else p.2 (k - (n + 1))
    by_cases hk : k < n + 1
    · simp only [hk, ↓reduceDIte]; exact (measurable_pi_apply (⟨k, hk⟩ : Fin (n + 1))).comp
        measurable_fst
    · simp only [hk, ↓reduceDIte]; exact (measurable_pi_apply (k - (n + 1))).comp measurable_snd

private lemma measurePreserving_splitStream (n : ℕ) :
    MeasurePreserving (splitStream n) poissonStreamMeasure
      ((Measure.pi fun _ : Fin (n + 1) ↦ expMeasure 1).prod poissonStreamMeasure) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  refine MeasurePreserving.symm (e := (splitStream n).symm) ⟨(splitStream n).symm.measurable, ?_⟩
  rw [poissonStreamMeasure_def]
  refine Measure.eq_infinitePi (fun _ : ℕ ↦ expMeasure 1) fun s A hA ↦ ?_
  classical
  let B : Fin (n + 1) → Set ℝ := fun i ↦ if i.val ∈ s then A i.val else Set.univ
  let sTail : Finset ℕ := (s.filter fun k ↦ ¬ k < n + 1).image (· - (n + 1))
  let C : ℕ → Set ℝ := fun k ↦ A (n + 1 + k)
  have hC : ∀ k ∈ sTail, MeasurableSet (C k) := fun k hk ↦ by
    rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
    have hjn := (Finset.mem_filter.mp hj).2
    dsimp [C]; rw [show n + 1 + (j - (n + 1)) = j by omega]; exact hA j
  have hpre : (splitStream n).symm ⁻¹' (s : Set ℕ).pi A =
      (Set.univ.pi B) ×ˢ ((sTail : Set ℕ).pi C) := by
    ext ⟨p, q⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Set.mem_univ,
      forall_const]
    refine ⟨fun h ↦ ⟨fun i ↦ ?_, fun k hk ↦ ?_⟩, fun ⟨hp, hq⟩ k hk ↦ ?_⟩
    · dsimp [B]; split_ifs with hi
      · have hi' := h i.val hi
        change (if hk : i.val < n + 1 then p ⟨i.val, hk⟩ else q (i.val - (n + 1))) ∈ A i.val at hi'
        simpa [i.is_lt] using hi'
      · trivial
    · rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
      rcases Finset.mem_filter.mp hj with ⟨hjs, hjn⟩
      have hj' := h j hjs
      change (if hk : j < n + 1 then p ⟨j, hk⟩ else q (j - (n + 1))) ∈ A j at hj'
      simpa only [hjn, ↓reduceDIte, C, show n + 1 + (j - (n + 1)) = j by omega] using hj'
    · change (if hkn : k < n + 1 then p ⟨k, hkn⟩ else q (k - (n + 1))) ∈ A k
      by_cases hkn : k < n + 1
      · simpa only [hkn, ↓reduceDIte, B, hk, ↓reduceIte] using hp ⟨k, hkn⟩
      · have hmem : k - (n + 1) ∈ sTail :=
          Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨hk, hkn⟩, rfl⟩
        simpa only [hkn, ↓reduceDIte, C, show n + 1 + (k - (n + 1)) = k by omega] using
          hq (k - (n + 1)) hmem
  rw [Measure.map_apply (splitStream n).symm.measurable
    (MeasurableSet.pi s.countable_toSet fun i _ ↦ hA i), hpre, Measure.prod_prod,
    Measure.pi_pi, Measure.infinitePi_pi _ hC]
  have hhead : ∏ i : Fin (n + 1), expMeasure 1 (B i) =
      ∏ k ∈ s.filter (· < n + 1), expMeasure 1 (A k) := by
    rw [show ∏ i : Fin (n + 1), expMeasure 1 (B i) =
        ∏ k ∈ Finset.range (n + 1), if k ∈ s then expMeasure 1 (A k) else 1 from by
      rw [← Fin.prod_univ_eq_prod_range fun k ↦ if k ∈ s then expMeasure 1 (A k) else 1]
      exact Finset.prod_congr rfl fun i _ ↦ by dsimp [B]; split_ifs <;> simp,
      ← Finset.prod_filter]
    congr 1; ext k; simp [Finset.mem_range, and_comm]
  have htail : ∏ k ∈ sTail, expMeasure 1 (C k) =
      ∏ k ∈ s.filter (fun k ↦ ¬ k < n + 1), expMeasure 1 (A k) := by
    rw [Finset.prod_image]
    · exact Finset.prod_congr rfl fun j hj ↦ by
        have hjn := (Finset.mem_filter.mp hj).2
        simp [C, show n + 1 + (j - (n + 1)) = j by omega]
    · intro a ha b hb hab
      have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; dsimp at hab; omega
  rw [hhead, htail, Finset.prod_filter_mul_prod_filter_not]

/-- Horizon-`u` time reversal of a single unit-rate exponential inter-arrival stream `w`, reversing
the arrivals in `(0, u)` via an exact affine involution on the first `streamCount u w + 1`
inter-arrival times while leaving the unused tail unchanged. -/
def timeRevStream (u : ℝ≥0) (w : ℕ → ℝ) (k : ℕ) : ℝ :=
  let n := streamCount u w
  if n = 0 then w k
  else if k = 0 then (u : ℝ) - ∑ j ∈ Finset.range n, w j
  else if k < n then w (n - k)
  else if k = n then w 0 + (∑ j ∈ Finset.range (n + 1), w j) - (u : ℝ)
  else w k

/-- Definitional expansion of `timeRevStream`. -/
theorem timeRevStream_def (u : ℝ≥0) (w : ℕ → ℝ) (k : ℕ) :
    timeRevStream u w k =
      let n := streamCount u w
      if n = 0 then w k
      else if k = 0 then (u : ℝ) - ∑ j ∈ Finset.range n, w j
      else if k < n then w (n - k)
      else if k = n then w 0 + (∑ j ∈ Finset.range (n + 1), w j) - (u : ℝ)
      else w k := rfl

private lemma measurable_nat_case {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {g : α → ℕ} (hg : Measurable g) {F : ℕ → α → β} (hF : ∀ n, Measurable (F n)) :
    Measurable fun x ↦ F (g x) x := fun s hs ↦ by
  rw [show (fun x ↦ F (g x) x) ⁻¹' s = ⋃ n : ℕ, (g ⁻¹' {n} ∩ F n ⁻¹' s) from by
    ext x; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    exact ⟨fun hx ↦ ⟨g x, rfl, hx⟩, fun ⟨n, hn, hx⟩ ↦ hn ▸ hx⟩]
  exact MeasurableSet.iUnion fun n ↦ (hg (measurableSet_singleton n)).inter (hF n hs)

/-- `timeRevStream u` is measurable for every horizon `u : ℝ≥0`. -/
theorem measurable_timeRevStream (u : ℝ≥0) : Measurable (timeRevStream u) := by
  refine measurable_pi_iff.mpr fun k ↦
    measurable_nat_case (g := streamCount u) (F := fun n w ↦
      if n = 0 then w k else if k = 0 then (u : ℝ) - ∑ j ∈ Finset.range n, w j
      else if k < n then w (n - k)
      else if k = n then w 0 + (∑ j ∈ Finset.range (n + 1), w j) - (u : ℝ) else w k)
      (measurable_streamCount u) fun n ↦ ?_
  split_ifs
  · exact measurable_pi_apply k
  · exact measurable_const.sub (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j)
  · exact measurable_pi_apply (n - k)
  · exact ((measurable_pi_apply 0).add
      (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j)).sub measurable_const
  · exact measurable_pi_apply k

private lemma streamPartialSum_eq_sum_fin {w : ℕ → ℝ} {n : ℕ} (hpos : ∀ i : Fin n, 0 < w i.val) :
    streamPartialSum n w = ∑ i : Fin n, w i.val := by
  rw [Fin.sum_univ_eq_sum_range w n]
  exact Finset.sum_congr rfl fun k hk ↦ max_eq_left (hpos ⟨k, Finset.mem_range.mp hk⟩).le

private lemma streamCount_eq_of_mem_slice {u : ℝ≥0} {n : ℕ} {w : ℕ → ℝ}
    (htend : Tendsto (fun k ↦ arrival streamNNReal k w) atTop atTop)
    (hw : (fun i : Fin (n + 1) ↦ w i) ∈ sliceDomain (u : ℝ) n) :
    streamCount u w = n := by
  have hle : streamPartialSum n w ≤ (u : ℝ) := by
    cases n with
    | zero => simp
    | succ m => rw [streamPartialSum_eq_sum_fin fun i ↦ hw.1 i.castSucc]; exact hw.2.1.le
  have hgt : (u : ℝ) < streamPartialSum (n + 1) w := by
    cases n with
    | zero =>
      have h0 : 0 < w 0 := hw.1
      have hu : (u : ℝ) < w 0 := hw.2
      simpa only [streamPartialSum_succ, streamPartialSum_zero, zero_add, max_eq_left h0.le]
        using hu
    | succ m => rw [streamPartialSum_eq_sum_fin hw.1]; exact hw.2.2
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt'
  · exact not_lt_of_ge hle (lt_streamPartialSum_of_streamCount_lt htend u hlt)
  · exact not_le_of_gt hgt (streamPartialSum_le_of_le_streamCount htend u (Nat.succ_le_of_lt hgt'))

private lemma timeRevStream_eq_split_revPrefix {u : ℝ≥0} {w : ℕ → ℝ} {n : ℕ}
    (hcnt : streamCount u w = n) :
    timeRevStream u w =
      (splitStream n).symm (revPrefix (u : ℝ) n (splitStream n w).1, (splitStream n w).2) := by
  ext k
  change timeRevStream u w k =
    if hk : k < n + 1 then revPrefix (u : ℝ) n (fun i : Fin (n + 1) ↦ w i) ⟨k, hk⟩
    else w (n + 1 + (k - (n + 1)))
  cases n with
  | zero =>
    simp only [timeRevStream_def, hcnt, ↓reduceIte, revPrefix]
    by_cases hk : k < 1
    · simp [hk]
    · simp only [hk, ↓reduceDIte]; congr 1; omega
  | succ m =>
    have hs1 : ∑ j : Fin (m + 1), w j.castSucc = ∑ j ∈ Finset.range (m + 1), w j := by
      simpa only [Fin.val_castSucc] using Fin.sum_univ_eq_sum_range w (m + 1)
    have hs2 : ∑ j : Fin (m + 2), w j = ∑ j ∈ Finset.range (m + 2), w j :=
      Fin.sum_univ_eq_sum_range w (m + 2)
    by_cases hk : k < m + 2
    · simp only [hk, ↓reduceDIte]
      change timeRevStream u w k =
        revLinearFun m (fun i : Fin (m + 2) ↦ w i) ⟨k, hk⟩ + revShift (u : ℝ) m ⟨k, hk⟩
      by_cases hk0 : k = 0
      · simp only [timeRevStream_def, hcnt, Nat.succ_ne_zero, ↓reduceIte, hk0, revLinearFun,
          revShift, hs1]; ring
      · by_cases hkm : k < m + 1
        · simp [timeRevStream_def, hcnt, hk0, hkm, revLinearFun, revShift]
        · obtain rfl : k = m + 1 := by omega
          simp only [timeRevStream_def, hcnt, Nat.succ_ne_zero, ↓reduceIte, lt_self_iff_false,
            revLinearFun, revShift, ↓reduceDIte, hs2, Fin.val_zero]; ring
    · simp only [timeRevStream_def, hcnt, Nat.succ_ne_zero, ↓reduceIte, show k ≠ 0 by omega,
        show ¬ k < m + 1 by omega, show k ≠ m + 1 by omega, hk, ↓reduceDIte]
      congr 1; omega

/-- Single-stream horizon-`u` time reversal preserves `poissonStreamMeasure`. -/
theorem measurePreserving_timeRevStream (u : ℝ≥0) :
    MeasurePreserving (timeRevStream u) poissonStreamMeasure poissonStreamMeasure := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  refine ⟨measurable_timeRevStream u, ?_⟩
  let E : ℕ → Set (ℕ → ℝ) := fun n ↦ splitStream n ⁻¹' (sliceDomain (u : ℝ) n ×ˢ Set.univ)
  have hE_meas : ∀ n, MeasurableSet (E n) := fun n ↦
    (splitStream n).measurable ((measurableSet_sliceDomain (u : ℝ) n).prod MeasurableSet.univ)
  have hE_disj : Pairwise (Function.onFun Disjoint E) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    refine Set.disjoint_left.mpr fun w hi hj ↦ ?_
    have hgt_i : (u : ℝ) < streamPartialSum (i + 1) w := by
      cases i with
      | zero =>
        have h0 : 0 < w 0 := hi.1.1
        have hu : (u : ℝ) < w 0 := hi.1.2
        simpa only [streamPartialSum_succ, streamPartialSum_zero, zero_add, max_eq_left h0.le]
          using hu
      | succ m => rw [streamPartialSum_eq_sum_fin hi.1.1]; exact hi.1.2.2
    have hlt_j : streamPartialSum j w < (u : ℝ) := by
      cases j with
      | zero => omega
      | succ m => rw [streamPartialSum_eq_sum_fin fun k ↦ hj.1.1 k.castSucc]; exact hj.1.2.1
    exact not_lt_of_ge (monotone_streamPartialSum w (Nat.succ_le_of_lt hlt)) (hlt_j.trans hgt_i)
  have hE_ae : ∀ᵐ w ∂poissonStreamMeasure, w ∈ ⋃ n : ℕ, E n := by
    have hno : ∀ᵐ w ∂poissonStreamMeasure, ∀ k : ℕ, streamArrival 1 k w ≠ (u : ℝ) :=
      ae_all_iff.mpr fun k ↦ by
        rw [ae_iff, show {w : ℕ → ℝ | ¬ streamArrival 1 k w ≠ (u : ℝ)} =
            {w | streamArrival 1 k w = (u : ℝ)} from by ext; simp]
        exact poissonStreamMeasure_streamArrival_eq_zero one_pos k (u : ℝ)
    filter_upwards [ae_pos_poissonStreamMeasure, ae_tendsto_arrival_streamNNReal, hno]
      with w hpos htend hne
    refine Set.mem_iUnion.mpr ⟨streamCount u w, ?_⟩
    cases hn : streamCount u w with
    | zero =>
      have hgt : (u : ℝ) < streamPartialSum 1 w :=
        lt_streamPartialSum_of_streamCount_lt htend u (by omega)
      refine ⟨⟨hpos 0, ?_⟩, trivial⟩
      change (u : ℝ) < w 0
      simpa [streamPartialSum_succ, max_eq_left (hpos 0).le] using hgt
    | succ m =>
      have hle := streamPartialSum_le_of_le_streamCount htend u (k := m + 1) (by omega)
      have hneq : streamPartialSum (m + 1) w ≠ (u : ℝ) := by simpa [streamArrival_def] using hne m
      have hgt := lt_streamPartialSum_of_streamCount_lt htend u (k := m + 2) (by omega)
      refine ⟨⟨fun i ↦ hpos i.val, ?_, ?_⟩, trivial⟩
      · change (∑ i : Fin (m + 1), w i.val) < (u : ℝ)
        rw [← streamPartialSum_eq_sum_fin fun i ↦ hpos i.val]; exact lt_of_le_of_ne hle hneq
      · change (u : ℝ) < ∑ i : Fin (m + 2), w i.val
        rw [← streamPartialSum_eq_sum_fin fun i ↦ hpos i.val]; exact hgt
  ext A hA
  rw [Measure.map_apply (measurable_timeRevStream u) hA]
  have hsplit : ∀ {S : Set (ℕ → ℝ)}, MeasurableSet S →
      poissonStreamMeasure S = ∑' n : ℕ, poissonStreamMeasure (S ∩ E n) := fun {S} hS ↦ by
    have hae : S =ᵐ[poissonStreamMeasure] ⋃ n : ℕ, (S ∩ E n) := by
      filter_upwards [hE_ae] with w hw
      simp only [Set.mem_iUnion, Set.mem_inter_iff] at hw ⊢
      exact ⟨fun h ↦ let ⟨n, hn⟩ := hw; ⟨n, h, hn⟩, fun ⟨_, h, _⟩ ↦ h⟩
    rw [measure_congr hae, measure_iUnion (fun _ _ hij ↦
      (hE_disj hij).mono Set.inter_subset_right Set.inter_subset_right)
      fun n ↦ hS.inter (hE_meas n)]
  rw [hsplit (measurable_timeRevStream u hA), hsplit hA]
  refine tsum_congr fun n ↦ ?_
  let Tn := (splitStream n).symm ∘ Prod.map (revPrefix (u : ℝ) n) id ∘ splitStream n
  have hae_n : timeRevStream u ⁻¹' A ∩ E n =ᵐ[poissonStreamMeasure] Tn ⁻¹' A ∩ E n := by
    filter_upwards [ae_tendsto_arrival_streamNNReal] with w htend
    refine and_congr_left fun hEw ↦ ?_
    rw [Set.mem_preimage, Set.mem_preimage,
      timeRevStream_eq_split_revPrefix (streamCount_eq_of_mem_slice htend hEw.1)]; rfl
  rw [measure_congr hae_n]
  let B := (splitStream n).symm ⁻¹' A
  have hB : MeasurableSet B := (splitStream n).symm.measurable hA
  have hD : MeasurableSet (sliceDomain (u : ℝ) n ×ˢ (Set.univ : Set (ℕ → ℝ))) :=
    (measurableSet_sliceDomain (u : ℝ) n).prod MeasurableSet.univ
  have hmp_prod := (measurePreserving_revPrefix_expMeasure (u : ℝ) n).prod
    (MeasurePreserving.id (μ := poissonStreamMeasure))
  have hLHS : poissonStreamMeasure (Tn ⁻¹' A ∩ E n) =
      (((Measure.pi fun _ : Fin (n + 1) ↦ expMeasure 1).restrict (sliceDomain (u : ℝ) n)).prod
        poissonStreamMeasure) (Prod.map (revPrefix (u : ℝ) n) id ⁻¹' B) := by
    rw [show Tn ⁻¹' A ∩ E n = splitStream n ⁻¹'
        (Prod.map (revPrefix (u : ℝ) n) id ⁻¹' B ∩ (sliceDomain (u : ℝ) n ×ˢ Set.univ)) from rfl,
      ← Measure.map_apply (splitStream n).measurable
        (((measurable_revPrefix (u : ℝ) n).prodMap measurable_id hB).inter hD),
      (measurePreserving_splitStream n).map_eq, ← Measure.restrict_apply
        ((measurable_revPrefix (u : ℝ) n).prodMap measurable_id hB),
      ← Measure.prod_restrict, Measure.restrict_univ]
  have hRHS : poissonStreamMeasure (A ∩ E n) =
      (((Measure.pi fun _ : Fin (n + 1) ↦ expMeasure 1).restrict (sliceDomain (u : ℝ) n)).prod
        poissonStreamMeasure) B := by
    rw [show A ∩ E n = splitStream n ⁻¹' (B ∩ (sliceDomain (u : ℝ) n ×ˢ Set.univ)) from by
        ext w; simp [B, E],
      ← Measure.map_apply (splitStream n).measurable (hB.inter hD),
      (measurePreserving_splitStream n).map_eq, ← Measure.restrict_apply hB,
      ← Measure.prod_restrict, Measure.restrict_univ]
  rw [hLHS, hRHS, hmp_prod.measure_preimage hB.nullMeasurableSet]

private lemma streamPartialSum_timeRevStream_lt {u : ℝ≥0} {w : ℕ → ℝ}
    (hpos : ∀ k, 0 < w k)
    (htend : Tendsto (fun k ↦ arrival streamNNReal k w) atTop atTop)
    (hno : ∀ k, streamPartialSum (k + 1) w ≠ (u : ℝ))
    {j : ℕ} (hj : j < streamCount u w) :
    streamPartialSum (j + 1) (timeRevStream u w) =
      (u : ℝ) - streamPartialSum (streamCount u w - j) w := by
  obtain ⟨m, hm⟩ : ∃ m, streamCount u w = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  have hlt_u : streamPartialSum (m + 1) w < (u : ℝ) :=
    lt_of_le_of_ne (streamPartialSum_le_of_le_streamCount htend u (by omega)) (hno m)
  have hsum_w : ∀ k, ∑ i ∈ Finset.range k, w i = streamPartialSum k w := fun k ↦
    Finset.sum_congr rfl fun i _ ↦ (max_eq_left (hpos i).le).symm
  induction j with
  | zero =>
    have h0 : timeRevStream u w 0 = (u : ℝ) - streamPartialSum (m + 1) w := by
      simp [timeRevStream_def, hm, hsum_w]
    rw [streamPartialSum_succ, streamPartialSum_zero, zero_add, h0,
      max_eq_left (sub_nonneg.mpr hlt_u.le), hm, Nat.sub_zero]
  | succ j ih =>
    have hstep : timeRevStream u w (j + 1) = w (m - j) := by
      simp only [timeRevStream_def, hm, Nat.succ_ne_zero, ↓reduceIte, show j + 1 < m + 1 by omega]
      congr 1; omega
    rw [streamPartialSum_succ (j + 1), ih (by omega), hstep, max_eq_left (hpos (m - j)).le,
      show streamCount u w - j = (m - j) + 1 by omega,
      show streamCount u w - (j + 1) = m - j by omega,
      streamPartialSum_succ (m - j), max_eq_left (hpos (m - j)).le]; ring

private lemma lt_streamPartialSum_timeRevStream_ge {u : ℝ≥0} {w : ℕ → ℝ}
    (hpos : ∀ k, 0 < w k)
    (htend : Tendsto (fun k ↦ arrival streamNNReal k w) atTop atTop)
    (hno : ∀ k, streamPartialSum (k + 1) w ≠ (u : ℝ))
    {j : ℕ} (hj : streamCount u w ≤ j) :
    (u : ℝ) < streamPartialSum (j + 1) (timeRevStream u w) := by
  refine lt_of_lt_of_le ?_
    (monotone_streamPartialSum (timeRevStream u w) (Nat.add_le_add_right hj 1))
  cases hn : streamCount u w with
  | zero =>
    have h0 : timeRevStream u w 0 = w 0 := by simp [timeRevStream_def, hn]
    simpa [streamPartialSum_succ, h0] using
      lt_streamPartialSum_of_streamCount_lt htend u (k := 1) (by omega)
  | succ m =>
    have hgt := lt_streamPartialSum_of_streamCount_lt htend u (k := m + 2) (by omega)
    have hprev' : streamPartialSum (m + 1) (timeRevStream u w) = (u : ℝ) - w 0 := by
      simpa [show streamCount u w - m = 1 by omega, streamPartialSum_succ,
        max_eq_left (hpos 0).le] using streamPartialSum_timeRevStream_lt hpos htend hno (j := m)
          (by omega)
    have hsum_w : ∑ i ∈ Finset.range (m + 2), w i = streamPartialSum (m + 2) w :=
      Finset.sum_congr rfl fun i _ ↦ (max_eq_left (hpos i).le).symm
    have hlast : timeRevStream u w (m + 1) = w 0 + streamPartialSum (m + 2) w - (u : ℝ) := by
      simp [timeRevStream_def, hn, hsum_w]
    have hlast_pos : 0 < timeRevStream u w (m + 1) := by linarith [hpos 0]
    change (u : ℝ) < streamPartialSum (m + 1 + 1) (timeRevStream u w)
    rw [streamPartialSum_succ (m + 1), hprev', max_eq_left hlast_pos.le, hlast]; linarith

private lemma mem_range_streamArrival_timeRevStream_iff {w : ℕ → ℝ}
    (hpos : ∀ k, 0 < w k)
    (htend : Tendsto (fun k ↦ arrival streamNNReal k w) atTop atTop)
    {r T : ℝ} (hr : 0 < r) (hT : 0 ≤ T) (hno : ∀ k, streamArrival r k w ≠ T)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτT : τ ≤ T) :
    (∃ j : ℕ, streamArrival r j (timeRevStream (Real.toNNReal (r * T)) w) = τ) ↔
      ∃ k : ℕ, streamArrival r k w = T - τ := by
  set u : ℝ≥0 := Real.toNNReal (r * T)
  have hu : (u : ℝ) = r * T := Real.coe_toNNReal (r * T) (mul_nonneg hr.le hT)
  have hno_ps : ∀ k, streamPartialSum (k + 1) w ≠ (u : ℝ) := fun k heq ↦ hno k <| by
    simp only [streamArrival_def, hr, ↓reduceIte, heq, hu, mul_div_cancel_left₀ _ hr.ne']
  constructor
  · rintro ⟨j, hj⟩
    simp only [streamArrival_def, hr, ↓reduceIte] at hj
    have hj_ps : streamPartialSum (j + 1) (timeRevStream u w) = r * τ := by
      rw [← hj]; field_simp [hr.ne']
    have hj_lt : j < streamCount u w := by
      by_contra hge
      have hgt := lt_streamPartialSum_timeRevStream_ge hpos htend hno_ps (not_lt.mp hge)
      rw [hj_ps, hu] at hgt; nlinarith
    have hrev := streamPartialSum_timeRevStream_lt hpos htend hno_ps hj_lt
    refine ⟨streamCount u w - 1 - j, ?_⟩
    simp only [streamArrival_def, hr, ↓reduceIte,
      show streamCount u w - 1 - j + 1 = streamCount u w - j by omega]
    rw [show streamPartialSum (streamCount u w - j) w = r * (T - τ) by linarith,
      mul_div_cancel_left₀ _ hr.ne']
  · rintro ⟨k, hk⟩
    simp only [streamArrival_def, hr, ↓reduceIte] at hk
    have hk_ps : streamPartialSum (k + 1) w = r * (T - τ) := by rw [← hk]; field_simp [hr.ne']
    have hk_lt : k < streamCount u w := by
      by_contra hge
      have hgt := lt_streamPartialSum_of_streamCount_lt htend u (Nat.lt_succ_of_le (not_lt.mp hge))
      rw [hk_ps, hu] at hgt; nlinarith
    have hrev := streamPartialSum_timeRevStream_lt hpos htend hno_ps
      (j := streamCount u w - 1 - k) (by omega)
    rw [show streamCount u w - (streamCount u w - 1 - k) = k + 1 by omega, hk_ps, hu] at hrev
    refine ⟨streamCount u w - 1 - k, ?_⟩
    simp only [streamArrival_def, hr, ↓reduceIte,
      show streamPartialSum (streamCount u w - 1 - k + 1) (timeRevStream u w) = r * τ by linarith,
      mul_div_cancel_left₀ _ hr.ne']

end SingleStreamReversal

/-! ### Graphical-space time reversal and dual infected sets -/

section GraphicalReversal

/-- Horizon-`T` time-reversal operator on `ContactGraphicalSample V`, reversing every vertex
recovery stream on `[0, T]` and every ordered-pair arrow stream on `[0, rate * T]` while swapping
arrow directions `(u, v) ↔ (v, u)`. -/
def timeRevSample {V : Type*} (rate T : ℝ) (ω : ContactGraphicalSample V) :
    ContactGraphicalSample V
  | .inl u => timeRevStream (Real.toNNReal T) (ω (.inl u))
  | .inr (u, v) => timeRevStream (Real.toNNReal (rate * T)) (ω (.inr (v, u)))

/-- Definitional expansion of `timeRevSample`. -/
theorem timeRevSample_def {V : Type*} (rate T : ℝ) (ω : ContactGraphicalSample V) :
    timeRevSample rate T ω = fun i ↦ match i with
      | .inl u => timeRevStream (Real.toNNReal T) (ω (.inl u))
      | .inr (u, v) => timeRevStream (Real.toNNReal (rate * T)) (ω (.inr (v, u))) := by
  ext i k; rcases i with u | ⟨u, v⟩ <;> rfl

/-- Evaluation of `timeRevSample rate T ω` on a vertex recovery clock index `.inl u`. -/
@[simp, grind =]
theorem timeRevSample_inl {V : Type*} (rate T : ℝ) (ω : ContactGraphicalSample V) (u : V) :
    timeRevSample rate T ω (.inl u) = timeRevStream (Real.toNNReal T) (ω (.inl u)) := rfl

/-- Evaluation of `timeRevSample rate T ω` on a directed arrow clock index `.inr (u, v)`. -/
@[simp, grind =]
theorem timeRevSample_inr {V : Type*} (rate T : ℝ) (ω : ContactGraphicalSample V) (u v : V) :
    timeRevSample rate T ω (.inr (u, v)) =
      timeRevStream (Real.toNNReal (rate * T)) (ω (.inr (v, u))) := rfl

/-- `timeRevSample rate T` is measurable for all `rate, T : ℝ`. -/
theorem measurable_timeRevSample {V : Type*} (rate T : ℝ) :
    Measurable (timeRevSample (V := V) rate T) :=
  measurable_pi_iff.mpr fun i ↦ match i with
    | .inl u => (measurable_timeRevStream _).comp (measurable_pi_apply (Sum.inl u))
    | .inr (u, v) => (measurable_timeRevStream _).comp (measurable_pi_apply (Sum.inr (v, u)))

/-- Horizon-`T` time reversal `timeRevSample rate T` preserves `contactGraphicalMeasure V`. -/
theorem measurePreserving_timeRevSample {V : Type*} (rate T : ℝ) :
    MeasurePreserving (timeRevSample (V := V) rate T)
      (contactGraphicalMeasure V) (contactGraphicalMeasure V) := by
  let swapIdx : ContactStreamIndex V ≃ ContactStreamIndex V :=
    Equiv.sumCongr (Equiv.refl V) (Equiv.prodComm V V)
  let f : ContactStreamIndex V → (ℕ → ℝ) → (ℕ → ℝ) := fun i ↦ match i with
    | .inl _ => timeRevStream (Real.toNNReal T)
    | .inr _ => timeRevStream (Real.toNNReal (rate * T))
  have hf : ∀ i, Measurable (f i) := fun i ↦ by cases i <;> exact measurable_timeRevStream _
  have hswap : MeasurePreserving (fun (ω : ContactGraphicalSample V) i ↦ ω (swapIdx i))
      (contactGraphicalMeasure V) (contactGraphicalMeasure V) :=
    ⟨measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (swapIdx i), by
      rw [contactGraphicalMeasure_def, Measure.map_infinitePi_infinitePi_of_inj swapIdx.injective]⟩
  have hrev : MeasurePreserving (fun (ω : ContactGraphicalSample V) i ↦ f i (ω i))
      (contactGraphicalMeasure V) (contactGraphicalMeasure V) :=
    ⟨measurable_pi_iff.mpr fun i ↦ (hf i).comp (measurable_pi_apply i), by
      rw [contactGraphicalMeasure_def, Measure.infinitePi_map_pi _ hf]
      congr 1; funext i; cases i <;> exact (measurePreserving_timeRevStream _).map_eq⟩
  rw [show timeRevSample (V := V) rate T =
      (fun ω i ↦ f i (ω i)) ∘ fun ω i ↦ ω (swapIdx i) from by
    ext ω i k; rcases i with u | ⟨u, v⟩ <;> rfl]
  exact hrev.comp hswap

private lemma hasOpenPath_of_agree_Icc {V : Type*} {G : SimpleGraph V} {rate T : ℝ}
    {ω₁ ω₂ : HarrisEnv V}
    (hrec : ∀ x τ, τ ∈ Set.Icc 0 T → (τ ∈ ω₁.recoveries x ↔ τ ∈ ω₂.recoveries x))
    (harr : ∀ x y τ, τ ∈ Set.Icc 0 T →
      (ω₁.HasActiveArrow G rate x y τ ↔ ω₂.HasActiveArrow G rate x y τ))
    {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ T) {u v : V}
    (hp : ω₁.HasOpenPath G rate s u t v) : ω₂.HasOpenPath G rate s u t v := by
  induction hp with
  | @residence a b x hab hfree =>
    refine .residence hab ((HarrisEnv.isRecoveryFree_iff _ _ _ _).mpr fun τ hτ ↦ ?_)
    rw [← hrec x τ ⟨hs.trans hτ.1, hτ.2.trans ht⟩]
    exact (HarrisEnv.isRecoveryFree_iff _ _ _ _).mp hfree τ hτ
  | @arrowStep a m b x y z ham hmb hfree ha _ ih =>
    refine .arrowStep ham hmb ((HarrisEnv.isRecoveryFree_iff _ _ _ _).mpr fun τ hτ ↦ ?_)
      ((harr x y m ⟨hs.trans ham, hmb.trans ht⟩).mp ha) (ih (hs.trans ham) ht)
    rw [← hrec x τ ⟨hs.trans hτ.1, hτ.2.trans (hmb.trans ht)⟩]
    exact (HarrisEnv.isRecoveryFree_iff _ _ _ _).mp hfree τ hτ

/-- Deterministic finite-horizon pathwise agreement: on any nonexplosive positive sample `ω` with
no marks at time `T`, open paths in `timeRevSample rate T ω` on `[0, T]` coincide with reversed
open paths in `ω`. -/
theorem hasOpenPath_timeRevSample_iff {V : Type*} {G : SimpleGraph V} {rate T : ℝ}
    (hrate : 0 < rate) (hT : 0 ≤ T) {ω : ContactGraphicalSample V}
    (hω : ω ∈ goodGraphicalSet V)
    (hno : (∀ u : V, T ∉ (canonicalHarrisEnv rate ω).recoveries u) ∧
      (∀ u v : V, (T, 0) ∉ (canonicalHarrisEnv rate ω).arrows u v))
    {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ T) {u v : V} :
    (canonicalHarrisEnv rate (timeRevSample rate T ω)).HasOpenPath G rate s u t v ↔
      (canonicalHarrisEnv rate ω).HasOpenPath G rate (T - t) v (T - s) u := by
  have hrec : ∀ x τ, τ ∈ Set.Icc 0 T →
      (τ ∈ (canonicalHarrisEnv rate (timeRevSample rate T ω)).recoveries x ↔
        τ ∈ ((canonicalHarrisEnv rate ω).timeRev T).recoveries x) := fun x τ hτ ↦ by
    simpa [mem_recoveries_canonicalHarrisEnv_iff, recoveryArrival_def, one_mul] using
      mem_range_streamArrival_timeRevStream_iff (hω (.inl x)).1 (hω (.inl x)).2
        one_pos hT (fun k hk ↦ hno.1 x ⟨k, hk⟩) hτ.1 hτ.2
  have harr : ∀ x y τ, τ ∈ Set.Icc 0 T →
      ((canonicalHarrisEnv rate (timeRevSample rate T ω)).HasActiveArrow G rate x y τ ↔
        ((canonicalHarrisEnv rate ω).timeRev T).HasActiveArrow G rate x y τ) := fun x y τ hτ ↦ by
    rw [HarrisEnv.hasActiveArrow_timeRev_iff, hasActiveArrow_canonicalHarrisEnv_iff,
      hasActiveArrow_canonicalHarrisEnv_iff, timeRevSample_inr, G.adj_comm]
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
      mem_range_streamArrival_timeRevStream_iff (hω (.inr (y, x))).1 (hω (.inr (y, x))).2
        hrate hT (fun k hk ↦ hno.2 y x ⟨k, Prod.ext hk rfl⟩) hτ.1 hτ.2
  have hiff : (canonicalHarrisEnv rate (timeRevSample rate T ω)).HasOpenPath G rate s u t v ↔
      ((canonicalHarrisEnv rate ω).timeRev T).HasOpenPath G rate s u t v :=
    ⟨hasOpenPath_of_agree_Icc hrec harr hs ht,
      hasOpenPath_of_agree_Icc (fun x τ hτ ↦ (hrec x τ hτ).symm)
        (fun x y τ hτ ↦ (harr x y τ hτ).symm) hs ht⟩
  rw [hiff]
  simpa only [sub_sub_cancel] using HarrisEnv.hasOpenPath_timeRev_iff
    (ω := canonicalHarrisEnv rate ω) (G := G) (rate := rate) (T := T)
    (s := T - t) (t := T - s) (u := v) (v := u)

/-- Almost-sure finite-horizon pathwise time reversal on countable graphs: for `0 < rate` and
`0 ≤ T`, almost surely every open path in `timeRevSample rate T ω` inside `[0, T]` coincides with
the corresponding reversed open path in `ω`. -/
theorem ae_hasOpenPath_timeRevSample_iff {V : Type*} [Countable V] (G : SimpleGraph V)
    {rate T : ℝ} (hrate : 0 < rate) (hT : 0 ≤ T) :
    ∀ᵐ ω ∂(contactGraphicalMeasure V), ∀ ⦃s t : ℝ⦄ ⦃u v : V⦄,
      0 ≤ s → t ≤ T →
      ((canonicalHarrisEnv rate (timeRevSample rate T ω)).HasOpenPath G rate s u t v ↔
        (canonicalHarrisEnv rate ω).HasOpenPath G rate (T - t) v (T - s) u) := by
  filter_upwards [ae_mem_goodGraphicalSet (V := V),
    ae_noMarkAt_canonicalHarrisEnv (V := V) rate hT] with ω hω hno s t u v hs ht
  exact hasOpenPath_timeRevSample_iff hrate hT hω hno hs ht

/-- Dual (backward) infected set from target subset `B` at horizon `t` after backward duration `s`,
consisting of all vertices `y` admitting an open path `(t - s, y) ⇝ (t, x)` to some `x ∈ B`. -/
def dualInfectedSet {V : Type*} (G : SimpleGraph V) (rate t s : ℝ) (B : Set V)
    (ω : ContactGraphicalSample V) : Set V :=
  {y | ∃ x ∈ B, (canonicalHarrisEnv rate ω).HasOpenPath G rate (t - s) y t x}

/-- Definitional expansion of `dualInfectedSet`. -/
theorem dualInfectedSet_def {V : Type*} (G : SimpleGraph V) (rate t s : ℝ) (B : Set V)
    (ω : ContactGraphicalSample V) :
    dualInfectedSet G rate t s B ω =
      {y | ∃ x ∈ B, (canonicalHarrisEnv rate ω).HasOpenPath G rate (t - s) y t x} := rfl

/-- Membership characterization for `dualInfectedSet`. -/
@[simp, grind =]
theorem mem_dualInfectedSet_iff {V : Type*} (G : SimpleGraph V) (rate t s : ℝ) (B : Set V)
    (ω : ContactGraphicalSample V) (y : V) :
    y ∈ dualInfectedSet G rate t s B ω ↔
      ∃ x ∈ B, (canonicalHarrisEnv rate ω).HasOpenPath G rate (t - s) y t x := Iff.rfl

/-- Almost-sure simultaneous identification of the dual infected set process with the forward
infected set process under `timeRevSample rate t` across all `s ∈ [0, t]` and all `B : Set V`. -/
theorem ae_dualInfectedSet_eq_infectedSet_timeRevSample {V : Type*} [Countable V]
    (G : SimpleGraph V) {rate t : ℝ} (hrate : 0 < rate) (ht : 0 ≤ t) :
    ∀ᵐ ω ∂(contactGraphicalMeasure V), ∀ s ∈ Set.Icc 0 t, ∀ B : Set V,
      dualInfectedSet G rate t s B ω =
        (canonicalHarrisEnv rate (timeRevSample rate t ω)).infectedSet G rate B s := by
  filter_upwards [ae_hasOpenPath_timeRevSample_iff G hrate ht] with ω hω s hs B
  ext y
  simp only [mem_dualInfectedSet_iff, HarrisEnv.mem_infectedSet]
  refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
  simpa only [sub_zero] using (hω (s := 0) (t := s) (u := x) (v := y) le_rfl hs.2).symm

/-- Almost-sure horizon-`T` identification of the time-reversed infected set with vertices having an
open path to `B` by time `T`. -/
theorem ae_infectedSet_timeRevSample_eq {V : Type*} [Countable V] (G : SimpleGraph V)
    {rate T : ℝ} (hrate : 0 < rate) (hT : 0 ≤ T) :
    ∀ᵐ ω ∂(contactGraphicalMeasure V), ∀ B : Set V,
      (canonicalHarrisEnv rate (timeRevSample rate T ω)).infectedSet G rate B T =
        {x | ∃ y ∈ B, (canonicalHarrisEnv rate ω).HasOpenPath G rate 0 x T y} := by
  filter_upwards [ae_dualInfectedSet_eq_infectedSet_timeRevSample G hrate hT] with ω hω B
  simpa only [dualInfectedSet_def, sub_self] using (hω T ⟨hT, le_rfl⟩ B).symm

/-- Law equality for any measurable event depending only on the trajectory `(s, B) ↦ ξ_s^B` over
`s ∈ [0, t]`: replacing the forward infected set process by the dual infected set process preserves
its probability under `contactGraphicalMeasure V`. -/
theorem measureReal_dual_event_eq {V : Type*} [Countable V] (G : SimpleGraph V)
    {rate t : ℝ} (hrate : 0 < rate) (ht : 0 ≤ t)
    {P : (ℝ → Set V → Set V) → Prop}
    (hP : MeasurableSet {ω | P fun s B ↦ (canonicalHarrisEnv rate ω).infectedSet G rate B s})
    (hloc : ∀ f g : ℝ → Set V → Set V,
      (∀ s ∈ Set.Icc 0 t, ∀ B, f s B = g s B) → (P f ↔ P g)) :
    (contactGraphicalMeasure V).real {ω | P fun s B ↦ dualInfectedSet G rate t s B ω} =
      (contactGraphicalMeasure V).real
        {ω | P fun s B ↦ (canonicalHarrisEnv rate ω).infectedSet G rate B s} := by
  have hae : {ω | P fun s B ↦ dualInfectedSet G rate t s B ω} =ᵐ[contactGraphicalMeasure V]
      timeRevSample rate t ⁻¹'
        {ω | P fun s B ↦ (canonicalHarrisEnv rate ω).infectedSet G rate B s} := by
    filter_upwards [ae_dualInfectedSet_eq_infectedSet_timeRevSample G hrate ht] with ω hω
    exact hloc _ _ hω
  rw [measureReal_congr hae,
    (measurePreserving_timeRevSample rate t).measureReal_preimage hP.nullMeasurableSet]

/-- Single-time law equality between `dualInfectedSet G rate t s B` and the forward infected set
`(canonicalHarrisEnv rate ω).infectedSet G rate B s` for any `s ∈ [0, t]`. -/
theorem measureReal_dualInfectedSet_eq {V : Type*} [Countable V] (G : SimpleGraph V)
    {rate t s : ℝ} (hrate : 0 < rate) (hs : 0 ≤ s) (hst : s ≤ t) (B : Set V)
    {Q : Set V → Prop}
    (hQ : MeasurableSet {ω | Q ((canonicalHarrisEnv rate ω).infectedSet G rate B s)}) :
    (contactGraphicalMeasure V).real {ω | Q (dualInfectedSet G rate t s B ω)} =
      (contactGraphicalMeasure V).real
        {ω | Q ((canonicalHarrisEnv rate ω).infectedSet G rate B s)} :=
  measureReal_dual_event_eq G hrate (hs.trans hst) (P := fun f ↦ Q (f s B)) hQ
    fun _ _ hfg ↦ by rw [hfg s ⟨hs, hst⟩ B]

/-- Pathwise forward-backward intersection duality: at any horizon `t ≥ 0`, a vertex `w` belongs to
the full-start infected set `ξ_t^univ` but not to `ξ_t^A` if and only if its backward dual from
`(t, w)` survives to time `0` and remains disjoint from `ξ_s^A` at every intermediate time
`s ∈ [0, t]`. -/
theorem hasOpenPath_inter_dualInfectedSet_iff {V : Type*} (G : SimpleGraph V) (rate : ℝ)
    {t : ℝ} (ht : 0 ≤ t) (A : Set V) (ω : ContactGraphicalSample V) (w : V) :
    (w ∈ (canonicalHarrisEnv rate ω).infectedSet G rate Set.univ t ∧
      w ∉ (canonicalHarrisEnv rate ω).infectedSet G rate A t) ↔
    ((dualInfectedSet G rate t t {w} ω).Nonempty ∧
      ∀ s ∈ Set.Icc 0 t,
        Disjoint ((canonicalHarrisEnv rate ω).infectedSet G rate A s)
          (dualInfectedSet G rate t (t - s) {w} ω)) := by
  constructor
  · rintro ⟨⟨y, _, hp⟩, hnotA⟩
    refine ⟨⟨y, w, rfl, by simpa only [sub_self] using hp⟩, fun s _ ↦ ?_⟩
    refine Set.disjoint_left.mpr fun z ⟨a, ha, hp₁⟩ ⟨x, hx, hp₂⟩ ↦ ?_
    rw [Set.mem_singleton_iff.mp hx, sub_sub_cancel] at hp₂
    exact hnotA ⟨a, ha, hp₁.trans hp₂⟩
  · rintro ⟨⟨y, x, hx, hp⟩, hdisj⟩
    rw [Set.mem_singleton_iff.mp hx, sub_self] at hp
    refine ⟨⟨y, Set.mem_univ y, hp⟩, fun ⟨a, ha, hpA⟩ ↦ ?_⟩
    obtain ⟨z, hp₁, hp₂⟩ := (HarrisEnv.hasOpenPath_iff_exists_mid le_rfl ht).mp hpA
    exact Set.disjoint_left.mp (hdisj 0 ⟨le_rfl, ht⟩) ⟨a, ha, hp₁⟩
      ⟨w, rfl, by simpa only [sub_zero, sub_self] using hp₂⟩

end GraphicalReversal

end ProbabilityTheory
