module

public import PaperLib.Analysis.PrimitiveEquations.PeriodicTrig
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Fourier–Sobolev Reconstruction on the Periodic Box

Trigonometric partial-sum $W^{m,2}$ reconstruction (`toWkpBox`, `toWkpExt`, `toPhys`) for all
$m \in \mathbb{N}$ on both `periodicBox L₁ L₂ h` and `extPeriodicBox L₁ L₂ h`, weak
partial-derivative and product compatibility, and the converse constructors `ofPeriodicHk`,
`ofPeriodicOddHk`, and `ofPeriodicEvenHk`.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ContDiff ENNReal RealInnerProductSpace
open PaperLib.Analysis.PDE.PrimitiveEquations

/-! ### 1. Sobolev reconstruction `toWkpBox`, `toWkpExt`, and `toPhys` -/

section SobolevReconstruction

theorem exists_trigWkpBox {L₁ L₂ h : ℝ} (m : ℕ) (u : PerH) (N : ℕ) :
    ∃ U : Wkp volume (periodicBoxOpens L₁ L₂ h) 2 m,
      (Wkp.value m U : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
        trigSum L₁ L₂ h m u N :=
  Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume)
    (Omega := periodicBoxOpens L₁ L₂ h) (p := 2) m isOpen_univ
    ((contDiff_trigSum L₁ L₂ h m u N).contDiffOn.of_le (by simp))
    (isBounded_periodicBox L₁ L₂ h).isCompact_closure subset_closure (subset_univ _)

theorem exists_trigWkpExt {L₁ L₂ h : ℝ} (m : ℕ) (u : PerH) (N : ℕ) :
    ∃ U : Wkp volume (extPeriodicBoxOpens L₁ L₂ h) 2 m,
      (Wkp.value m U : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict (extPeriodicBox L₁ L₂ h)]
        trigSum L₁ L₂ h m u N :=
  Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume)
    (Omega := extPeriodicBoxOpens L₁ L₂ h) (p := 2) m isOpen_univ
    ((contDiff_trigSum L₁ L₂ h m u N).contDiffOn.of_le (by simp))
    (isBounded_extPeriodicBox L₁ L₂ h).isCompact_closure subset_closure (subset_univ _)

private lemma norm_trigWkpBox_le {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (m : ℕ) (u : PerH) (N : ℕ) (U : Wkp volume (periodicBoxOpens L₁ L₂ h) 2 m)
    (hU : (Wkp.value m U : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
      trigSum L₁ L₂ h m u N) :
    ‖U‖ ≤ ((m + 1 : ℕ) : ℝ) * Real.sqrt (boxVol L₁ L₂ h) * ‖u‖ := by
  have h1 := Wkp.norm_le_sum_lpNorm_iteratedFDeriv_of_contDiffOn m U
    ((contDiff_trigSum L₁ L₂ h m u N).contDiffOn.of_le (by simp)) hU
  have h2 : ∑ i ∈ Finset.range (m + 1),
        lpNorm (iteratedFDeriv ℝ i (trigSum L₁ L₂ h m u N)) 2
          (volume.restrict (periodicBox L₁ L₂ h)) ≤
      ∑ _ ∈ Finset.range (m + 1), Real.sqrt (boxVol L₁ L₂ h) * ‖u‖ :=
    Finset.sum_le_sum fun i hi ↦
      lpNorm_iteratedFDeriv_trigSum_box_le hL₁ hL₂ hh (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
        u N
  refine h1.trans (h2.trans_eq ?_)
  simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

private lemma norm_trigWkpExt_le {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (m : ℕ) (u : PerH) (N : ℕ) (U : Wkp volume (extPeriodicBoxOpens L₁ L₂ h) 2 m)
    (hU : (Wkp.value m U : EuclideanSpace ℝ (Fin 3) → ℝ)
      =ᵐ[volume.restrict (extPeriodicBox L₁ L₂ h)] trigSum L₁ L₂ h m u N) :
    ‖U‖ ≤ ((m + 1 : ℕ) : ℝ) * Real.sqrt (27 * boxVol L₁ L₂ h) * ‖u‖ := by
  have h1 := Wkp.norm_le_sum_lpNorm_iteratedFDeriv_of_contDiffOn m U
    ((contDiff_trigSum L₁ L₂ h m u N).contDiffOn.of_le (by simp)) hU
  have h2 : ∑ i ∈ Finset.range (m + 1),
        lpNorm (iteratedFDeriv ℝ i (trigSum L₁ L₂ h m u N)) 2
          (volume.restrict (extPeriodicBox L₁ L₂ h)) ≤
      ∑ _ ∈ Finset.range (m + 1), Real.sqrt (27 * boxVol L₁ L₂ h) * ‖u‖ :=
    Finset.sum_le_sum fun i hi ↦
      lpNorm_iteratedFDeriv_trigSum_ext_le hL₁ hL₂ hh (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
        u N
  refine h1.trans (h2.trans_eq ?_)
  simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- Existence of the continuous linear Sobolev reconstruction map
`PerH →L[ℝ] Wkp volume (periodicBoxOpens L₁ L₂ h) 2 m` together with its trig-sum approximation
property and norm bound. -/
theorem exists_toWkpBox {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (m : ℕ) :
    ∃ T : PerH →L[ℝ] Wkp volume (periodicBoxOpens L₁ L₂ h) 2 m,
      (∀ u, ‖T u‖ ≤ ((m + 1 : ℕ) : ℝ) * Real.sqrt (boxVol L₁ L₂ h) * ‖u‖) ∧
      (∀ u, Tendsto (fun N ↦ Classical.choose (exists_trigWkpBox (L₁ := L₁) (L₂ := L₂) (h := h)
        m u N)) atTop (𝓝 (T u))) := by
  let S : ℕ → PerH → Wkp volume (periodicBoxOpens L₁ L₂ h) 2 m :=
    fun N u ↦ Classical.choose (exists_trigWkpBox (L₁ := L₁) (L₂ := L₂) (h := h) m u N)
  have hS_ae (N : ℕ) (u : PerH) :
      (Wkp.value m (S N u) : EuclideanSpace ℝ (Fin 3) → ℝ)
        =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] trigSum L₁ L₂ h m u N :=
    Classical.choose_spec (exists_trigWkpBox (L₁ := L₁) (L₂ := L₂) (h := h) m u N)
  have hS_add (N : ℕ) (u v : PerH) : S N (u + v) = S N u + S N v := by
    refine Wkp.ext m (Lp.ext ?_)
    have h1 := hS_ae N (u + v)
    have h2 : (Wkp.value m (S N u + S N v) : EuclideanSpace ℝ (Fin 3) → ℝ)
        =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
        trigSum L₁ L₂ h m u N + trigSum L₁ L₂ h m v N := by
      rw [Wkp.value_add]
      exact (Lp.coeFn_add _ _).trans ((hS_ae N u).add (hS_ae N v))
    rw [trigSum_add] at h1
    exact h1.trans h2.symm
  have hS_smul (N : ℕ) (c : ℝ) (u : PerH) : S N (c • u) = c • S N u := by
    refine Wkp.ext m (Lp.ext ?_)
    have h1 := hS_ae N (c • u)
    have h2 : (Wkp.value m (c • S N u) : EuclideanSpace ℝ (Fin 3) → ℝ)
        =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] c • trigSum L₁ L₂ h m u N := by
      rw [Wkp.value_smul]
      exact (Lp.coeFn_smul c _).trans ((hS_ae N u).const_smul c)
    rw [trigSum_smul] at h1
    exact h1.trans h2.symm
  have hS_sub (N : ℕ) (u v : PerH) : S N (u - v) = S N u - S N v := by
    rw [sub_eq_add_neg, show -v = (-1 : ℝ) • v by simp, hS_add, hS_smul]; simp [sub_eq_add_neg]
  have hS_trunc (N M : ℕ) (hNM : N ≤ M) (u : PerH) : S N u = S M (truncPerH N u) := by
    refine Wkp.ext m (Lp.ext ?_)
    refine (hS_ae N u).trans (Filter.EventuallyEq.trans ?_ (hS_ae M (truncPerH N u)).symm)
    refine Filter.Eventually.of_forall fun x ↦ ?_
    simp only [trigSum_def]
    congr 1
    have hsub : symBox N ⊆ symBox M := fun k hk ↦ by
      rw [mem_symBox_iff] at hk ⊢
      intro j
      exact ⟨by linarith [(hk j).1, show (N : ℤ) ≤ (M : ℤ) from Int.ofNat_le.mpr hNM],
        by linarith [(hk j).2, show (N : ℤ) ≤ (M : ℤ) from Int.ofNat_le.mpr hNM]⟩
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp [modeCoeff_def, hk]
    · intro k _ hk
      simp [modeCoeff_def, hk]
  set C : ℝ := ((m + 1 : ℕ) : ℝ) * Real.sqrt (boxVol L₁ L₂ h)
  have hC_nn : 0 ≤ C := by positivity
  have hS_diff_le (N₁ N₂ : ℕ) (u : PerH) :
      ‖S N₁ u - S N₂ u‖ ≤ C * ‖truncPerH N₁ u - truncPerH N₂ u‖ := by
    let M : ℕ := max N₁ N₂
    rw [hS_trunc N₁ M (le_max_left _ _) u, hS_trunc N₂ M (le_max_right _ _) u, ← hS_sub]
    exact norm_trigWkpBox_le hL₁ hL₂ hh m _ M _ (hS_ae M _)
  have hcauchy (u : PerH) : CauchySeq fun N ↦ S N u := by
    have ht : CauchySeq fun N ↦ truncPerH N u := (tendsto_truncPerH u).cauchySeq
    rw [Metric.cauchySeq_iff] at ht ⊢
    intro ε hε
    by_cases hC0 : C = 0
    · refine ⟨0, fun n _ k _ ↦ ?_⟩
      rw [dist_eq_norm]
      exact (hS_diff_le n k u).trans_lt (by rw [hC0, zero_mul]; exact hε)
    · have hCpos : 0 < C := lt_of_le_of_ne hC_nn (Ne.symm hC0)
      obtain ⟨N₀, hN₀⟩ := ht (ε / C) (div_pos hε hCpos)
      refine ⟨N₀, fun n hn k hk ↦ ?_⟩
      rw [dist_eq_norm]
      calc ‖S n u - S k u‖ ≤ C * ‖truncPerH n u - truncPerH k u‖ := hS_diff_le n k u
        _ < C * (ε / C) := by
            have := hN₀ n hn k hk
            rw [dist_eq_norm] at this
            exact mul_lt_mul_of_pos_left this hCpos
        _ = ε := mul_div_cancel₀ ε hCpos.ne'
  have hlim (u : PerH) : ∃ y, Tendsto (fun N ↦ S N u) atTop (𝓝 y) :=
    cauchySeq_tendsto_of_complete (hcauchy u)
  let f : PerH → Wkp volume (periodicBoxOpens L₁ L₂ h) 2 m := fun u ↦ Classical.choose (hlim u)
  have hf_tend (u : PerH) : Tendsto (fun N ↦ S N u) atTop (𝓝 (f u)) :=
    Classical.choose_spec (hlim u)
  have hf_add (u v : PerH) : f (u + v) = f u + f v := by
    have h1 := hf_tend (u + v)
    have h2 := (hf_tend u).add (hf_tend v)
    simp_rw [hS_add] at h1
    exact tendsto_nhds_unique h1 h2
  have hf_smul (c : ℝ) (u : PerH) : f (c • u) = c • f u := by
    have h1 := hf_tend (c • u)
    have h2 := (hf_tend u).const_smul c
    simp_rw [hS_smul] at h1
    exact tendsto_nhds_unique h1 h2
  have hf_norm (u : PerH) : ‖f u‖ ≤ C * ‖u‖ := by
    have h1 := (hf_tend u).norm
    exact le_of_tendsto h1 (Filter.Eventually.of_forall fun N ↦
      norm_trigWkpBox_le hL₁ hL₂ hh m u N (S N u) (hS_ae N u))
  let T : PerH →L[ℝ] Wkp volume (periodicBoxOpens L₁ L₂ h) 2 m :=
    LinearMap.mkContinuous
      { toFun := f
        map_add' := hf_add
        map_smul' := hf_smul }
      C hf_norm
  exact ⟨T, hf_norm, hf_tend⟩

/-- Existence of the continuous linear Sobolev reconstruction map
`PerH →L[ℝ] Wkp volume (extPeriodicBoxOpens L₁ L₂ h) 2 m` together with its trig-sum approximation
property and norm bound. -/
theorem exists_toWkpExt {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (m : ℕ) :
    ∃ T : PerH →L[ℝ] Wkp volume (extPeriodicBoxOpens L₁ L₂ h) 2 m,
      (∀ u, ‖T u‖ ≤ ((m + 1 : ℕ) : ℝ) * Real.sqrt (27 * boxVol L₁ L₂ h) * ‖u‖) ∧
      (∀ u, Tendsto (fun N ↦ Classical.choose (exists_trigWkpExt (L₁ := L₁) (L₂ := L₂) (h := h)
        m u N)) atTop (𝓝 (T u))) := by
  let S : ℕ → PerH → Wkp volume (extPeriodicBoxOpens L₁ L₂ h) 2 m :=
    fun N u ↦ Classical.choose (exists_trigWkpExt (L₁ := L₁) (L₂ := L₂) (h := h) m u N)
  have hS_ae (N : ℕ) (u : PerH) :
      (Wkp.value m (S N u) : EuclideanSpace ℝ (Fin 3) → ℝ)
        =ᵐ[volume.restrict (extPeriodicBox L₁ L₂ h)] trigSum L₁ L₂ h m u N :=
    Classical.choose_spec (exists_trigWkpExt (L₁ := L₁) (L₂ := L₂) (h := h) m u N)
  have hS_add (N : ℕ) (u v : PerH) : S N (u + v) = S N u + S N v := by
    refine Wkp.ext m (Lp.ext ?_)
    have h1 := hS_ae N (u + v)
    have h2 : (Wkp.value m (S N u + S N v) : EuclideanSpace ℝ (Fin 3) → ℝ)
        =ᵐ[volume.restrict (extPeriodicBox L₁ L₂ h)]
        trigSum L₁ L₂ h m u N + trigSum L₁ L₂ h m v N := by
      rw [Wkp.value_add]
      exact (Lp.coeFn_add _ _).trans ((hS_ae N u).add (hS_ae N v))
    rw [trigSum_add] at h1
    exact h1.trans h2.symm
  have hS_smul (N : ℕ) (c : ℝ) (u : PerH) : S N (c • u) = c • S N u := by
    refine Wkp.ext m (Lp.ext ?_)
    have h1 := hS_ae N (c • u)
    have h2 : (Wkp.value m (c • S N u) : EuclideanSpace ℝ (Fin 3) → ℝ)
        =ᵐ[volume.restrict (extPeriodicBox L₁ L₂ h)] c • trigSum L₁ L₂ h m u N := by
      rw [Wkp.value_smul]
      exact (Lp.coeFn_smul c _).trans ((hS_ae N u).const_smul c)
    rw [trigSum_smul] at h1
    exact h1.trans h2.symm
  have hS_sub (N : ℕ) (u v : PerH) : S N (u - v) = S N u - S N v := by
    rw [sub_eq_add_neg, show -v = (-1 : ℝ) • v by simp, hS_add, hS_smul]; simp [sub_eq_add_neg]
  have hS_trunc (N M : ℕ) (hNM : N ≤ M) (u : PerH) : S N u = S M (truncPerH N u) := by
    refine Wkp.ext m (Lp.ext ?_)
    refine (hS_ae N u).trans (Filter.EventuallyEq.trans ?_ (hS_ae M (truncPerH N u)).symm)
    refine Filter.Eventually.of_forall fun x ↦ ?_
    simp only [trigSum_def]
    congr 1
    have hsub : symBox N ⊆ symBox M := fun k hk ↦ by
      rw [mem_symBox_iff] at hk ⊢
      intro j
      exact ⟨by linarith [(hk j).1, show (N : ℤ) ≤ (M : ℤ) from Int.ofNat_le.mpr hNM],
        by linarith [(hk j).2, show (N : ℤ) ≤ (M : ℤ) from Int.ofNat_le.mpr hNM]⟩
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp [modeCoeff_def, hk]
    · intro k _ hk
      simp [modeCoeff_def, hk]
  set C : ℝ := ((m + 1 : ℕ) : ℝ) * Real.sqrt (27 * boxVol L₁ L₂ h)
  have hC_nn : 0 ≤ C := by positivity
  have hS_diff_le (N₁ N₂ : ℕ) (u : PerH) :
      ‖S N₁ u - S N₂ u‖ ≤ C * ‖truncPerH N₁ u - truncPerH N₂ u‖ := by
    let M : ℕ := max N₁ N₂
    rw [hS_trunc N₁ M (le_max_left _ _) u, hS_trunc N₂ M (le_max_right _ _) u, ← hS_sub]
    exact norm_trigWkpExt_le hL₁ hL₂ hh m _ M _ (hS_ae M _)
  have hcauchy (u : PerH) : CauchySeq fun N ↦ S N u := by
    have ht : CauchySeq fun N ↦ truncPerH N u := (tendsto_truncPerH u).cauchySeq
    rw [Metric.cauchySeq_iff] at ht ⊢
    intro ε hε
    by_cases hC0 : C = 0
    · refine ⟨0, fun n _ k _ ↦ ?_⟩
      rw [dist_eq_norm]
      exact (hS_diff_le n k u).trans_lt (by rw [hC0, zero_mul]; exact hε)
    · have hCpos : 0 < C := lt_of_le_of_ne hC_nn (Ne.symm hC0)
      obtain ⟨N₀, hN₀⟩ := ht (ε / C) (div_pos hε hCpos)
      refine ⟨N₀, fun n hn k hk ↦ ?_⟩
      rw [dist_eq_norm]
      calc ‖S n u - S k u‖ ≤ C * ‖truncPerH n u - truncPerH k u‖ := hS_diff_le n k u
        _ < C * (ε / C) := by
            have := hN₀ n hn k hk
            rw [dist_eq_norm] at this
            exact mul_lt_mul_of_pos_left this hCpos
        _ = ε := mul_div_cancel₀ ε hCpos.ne'
  have hlim (u : PerH) : ∃ y, Tendsto (fun N ↦ S N u) atTop (𝓝 y) :=
    cauchySeq_tendsto_of_complete (hcauchy u)
  let f : PerH → Wkp volume (extPeriodicBoxOpens L₁ L₂ h) 2 m := fun u ↦ Classical.choose (hlim u)
  have hf_tend (u : PerH) : Tendsto (fun N ↦ S N u) atTop (𝓝 (f u)) :=
    Classical.choose_spec (hlim u)
  have hf_add (u v : PerH) : f (u + v) = f u + f v := by
    have h1 := hf_tend (u + v)
    have h2 := (hf_tend u).add (hf_tend v)
    simp_rw [hS_add] at h1
    exact tendsto_nhds_unique h1 h2
  have hf_smul (c : ℝ) (u : PerH) : f (c • u) = c • f u := by
    have h1 := hf_tend (c • u)
    have h2 := (hf_tend u).const_smul c
    simp_rw [hS_smul] at h1
    exact tendsto_nhds_unique h1 h2
  have hf_norm (u : PerH) : ‖f u‖ ≤ C * ‖u‖ := by
    have h1 := (hf_tend u).norm
    exact le_of_tendsto h1 (Filter.Eventually.of_forall fun N ↦
      norm_trigWkpExt_le hL₁ hL₂ hh m u N (S N u) (hS_ae N u))
  let T : PerH →L[ℝ] Wkp volume (extPeriodicBoxOpens L₁ L₂ h) 2 m :=
    LinearMap.mkContinuous
      { toFun := f
        map_add' := hf_add
        map_smul' := hf_smul }
      C hf_norm
  exact ⟨T, hf_norm, hf_tend⟩

/-- Continuous linear Sobolev reconstruction `PerH →L[ℝ] Wkp volume (periodicBoxOpens) 2 m`. -/
def toWkpBox (L₁ L₂ h : ℝ) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (m : ℕ) :
    PerH →L[ℝ] Wkp volume (periodicBoxOpens L₁ L₂ h) 2 m :=
  Classical.choose (exists_toWkpBox hL₁ hL₂ hh m)

/-- Continuous linear Sobolev reconstruction `PerH →L[ℝ] Wkp volume (extPeriodicBoxOpens) 2 m`. -/
def toWkpExt (L₁ L₂ h : ℝ) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (m : ℕ) :
    PerH →L[ℝ] Wkp volume (extPeriodicBoxOpens L₁ L₂ h) 2 m :=
  Classical.choose (exists_toWkpExt hL₁ hL₂ hh m)

/-- Physical-space Sobolev representative reconstructed from Fourier modes at order $m$. -/
def toPhys (L₁ L₂ h : ℝ) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (m : ℕ) (u : PerH) :
    EuclideanSpace ℝ (Fin 3) → ℝ :=
  (Wkp.value m (toWkpExt L₁ L₂ h hL₁ hL₂ hh m u) : EuclideanSpace ℝ (Fin 3) → ℝ)

theorem norm_toWkpBox_le {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (m : ℕ) (u : PerH) :
    ‖toWkpBox L₁ L₂ h hL₁ hL₂ hh m u‖ ≤ ((m + 1 : ℕ) : ℝ) * Real.sqrt (boxVol L₁ L₂ h) * ‖u‖ :=
  (Classical.choose_spec (exists_toWkpBox hL₁ hL₂ hh m)).1 u

theorem norm_toWkpExt_le {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (m : ℕ) (u : PerH) :
    ‖toWkpExt L₁ L₂ h hL₁ hL₂ hh m u‖ ≤
      ((m + 1 : ℕ) : ℝ) * Real.sqrt (27 * boxVol L₁ L₂ h) * ‖u‖ :=
  (Classical.choose_spec (exists_toWkpExt hL₁ hL₂ hh m)).1 u

private lemma tendsto_trigSum_toPhys_L2_ext {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (m : ℕ) (u : PerH) :
    Tendsto (fun N ↦ lpNorm (fun x ↦ trigSum L₁ L₂ h m u N x - toPhys L₁ L₂ h hL₁ hL₂ hh m u x)
      2 (volume.restrict (extPeriodicBox L₁ L₂ h))) atTop (𝓝 0) := by
  let S : ℕ → Wkp volume (extPeriodicBoxOpens L₁ L₂ h) 2 m :=
    fun N ↦ Classical.choose (exists_trigWkpExt (L₁ := L₁) (L₂ := L₂) (h := h) m u N)
  let U : Wkp volume (extPeriodicBoxOpens L₁ L₂ h) 2 m := toWkpExt L₁ L₂ h hL₁ hL₂ hh m u
  have ht : Tendsto S atTop (𝓝 U) := (Classical.choose_spec (exists_toWkpExt hL₁ hL₂ hh m)).2 u
  have hv : Tendsto (fun N ↦ Wkp.value m (S N)) atTop (𝓝 (Wkp.value m U)) := by
    have h1 := ((Wkp.valueL m).continuous.tendsto U).comp ht
    simpa only [Function.comp_def, Wkp.valueL_apply] using h1
  have hnorm : Tendsto (fun N ↦ ‖Wkp.value m (S N) - Wkp.value m U‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using (hv.sub (tendsto_const_nhds (x := Wkp.value m U))).norm
  refine hnorm.congr fun N ↦ ?_
  have hae : ((Wkp.value m (S N) - Wkp.value m U :
        Lp ℝ 2 (volume.restrict (extPeriodicBox L₁ L₂ h))) :
        EuclideanSpace ℝ (Fin 3) → ℝ)
      =ᵐ[volume.restrict (extPeriodicBox L₁ L₂ h)]
      fun x ↦ trigSum L₁ L₂ h m u N x - toPhys L₁ L₂ h hL₁ hL₂ hh m u x := by
    refine (Lp.coeFn_sub (Wkp.value m (S N)) (Wkp.value m U)).trans ?_
    filter_upwards [Classical.choose_spec (exists_trigWkpExt (L₁ := L₁) (L₂ := L₂) (h := h) m u N)]
      with x hx
    simp only [Pi.sub_apply, S, U, toPhys, hx]
  exact Lp.norm_eq_lpNorm_of_ae_eq hae

private lemma tendsto_trigSum_toWkpBox_L2_box {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (m : ℕ) (u : PerH) :
    Tendsto (fun N ↦ lpNorm (fun x ↦ trigSum L₁ L₂ h m u N x -
        Wkp.value m (toWkpBox L₁ L₂ h hL₁ hL₂ hh m u) x)
      2 (volume.restrict (periodicBox L₁ L₂ h))) atTop (𝓝 0) := by
  let S : ℕ → Wkp volume (periodicBoxOpens L₁ L₂ h) 2 m :=
    fun N ↦ Classical.choose (exists_trigWkpBox (L₁ := L₁) (L₂ := L₂) (h := h) m u N)
  let U : Wkp volume (periodicBoxOpens L₁ L₂ h) 2 m := toWkpBox L₁ L₂ h hL₁ hL₂ hh m u
  have ht : Tendsto S atTop (𝓝 U) := (Classical.choose_spec (exists_toWkpBox hL₁ hL₂ hh m)).2 u
  have hv : Tendsto (fun N ↦ Wkp.value m (S N)) atTop (𝓝 (Wkp.value m U)) := by
    have h1 := ((Wkp.valueL m).continuous.tendsto U).comp ht
    simpa only [Function.comp_def, Wkp.valueL_apply] using h1
  have hnorm : Tendsto (fun N ↦ ‖Wkp.value m (S N) - Wkp.value m U‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using (hv.sub (tendsto_const_nhds (x := Wkp.value m U))).norm
  refine hnorm.congr fun N ↦ ?_
  have hae : ((Wkp.value m (S N) - Wkp.value m U :
        Lp ℝ 2 (volume.restrict (periodicBox L₁ L₂ h))) :
        EuclideanSpace ℝ (Fin 3) → ℝ)
      =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
      fun x ↦ trigSum L₁ L₂ h m u N x - Wkp.value m (toWkpBox L₁ L₂ h hL₁ hL₂ hh m u) x := by
    refine (Lp.coeFn_sub (Wkp.value m (S N)) (Wkp.value m U)).trans ?_
    filter_upwards [Classical.choose_spec (exists_trigWkpBox (L₁ := L₁) (L₂ := L₂) (h := h) m u N)]
      with x hx
    simp only [Pi.sub_apply, S, U, hx]
  exact Lp.norm_eq_lpNorm_of_ae_eq hae

theorem toWkpBox_value_ae_eq_toPhys {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (m : ℕ) (u : PerH) :
    (Wkp.value m (toWkpBox L₁ L₂ h hL₁ hL₂ hh m u) : EuclideanSpace ℝ (Fin 3) → ℝ)
      =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] toPhys L₁ L₂ h hL₁ hL₂ hh m u := by
  have hmem_ext : MemLp (toPhys L₁ L₂ h hL₁ hL₂ hh m u) 2 (volume.restrict (periodicBox L₁ L₂ h)) :=
    (Lp.memLp (Wkp.value m (toWkpExt L₁ L₂ h hL₁ hL₂ hh m u))).mono_measure
      (Measure.restrict_mono (periodicBox_subset_extPeriodicBox L₁ L₂ h) le_rfl)
  have hmem_box : MemLp (Wkp.value m (toWkpBox L₁ L₂ h hL₁ hL₂ hh m u)) 2
      (volume.restrict (periodicBox L₁ L₂ h)) :=
    Lp.memLp _
  have hle (N : ℕ) :
      lpNorm (fun x ↦ Wkp.value m (toWkpBox L₁ L₂ h hL₁ hL₂ hh m u) x -
          toPhys L₁ L₂ h hL₁ hL₂ hh m u x) 2 (volume.restrict (periodicBox L₁ L₂ h)) ≤
        lpNorm (fun x ↦ trigSum L₁ L₂ h m u N x -
          Wkp.value m (toWkpBox L₁ L₂ h hL₁ hL₂ hh m u) x) 2
          (volume.restrict (periodicBox L₁ L₂ h)) +
        lpNorm (fun x ↦ trigSum L₁ L₂ h m u N x -
          toPhys L₁ L₂ h hL₁ hL₂ hh m u x) 2 (volume.restrict (extPeriodicBox L₁ L₂ h)) := by
    have htrig_mem : MemLp (trigSum L₁ L₂ h m u N) 2 (volume.restrict (periodicBox L₁ L₂ h)) :=
      (contDiff_trigSum L₁ L₂ h m u N).continuous.continuousOn.memLp_restrict_of_subset_isCompact
        (isBounded_periodicBox L₁ L₂ h).isCompact_closure
        (isOpen_periodicBox L₁ L₂ h).measurableSet subset_closure 2
    have h1 : lpNorm (fun x ↦ Wkp.value m (toWkpBox L₁ L₂ h hL₁ hL₂ hh m u) x -
          toPhys L₁ L₂ h hL₁ hL₂ hh m u x) 2 (volume.restrict (periodicBox L₁ L₂ h)) ≤
        lpNorm (fun x ↦ Wkp.value m (toWkpBox L₁ L₂ h hL₁ hL₂ hh m u) x -
          trigSum L₁ L₂ h m u N x) 2 (volume.restrict (periodicBox L₁ L₂ h)) +
        lpNorm (fun x ↦ trigSum L₁ L₂ h m u N x -
          toPhys L₁ L₂ h hL₁ hL₂ hh m u x) 2 (volume.restrict (periodicBox L₁ L₂ h)) := by
      have heq : (fun x ↦ Wkp.value m (toWkpBox L₁ L₂ h hL₁ hL₂ hh m u) x -
            toPhys L₁ L₂ h hL₁ hL₂ hh m u x) =
          (fun x ↦ Wkp.value m (toWkpBox L₁ L₂ h hL₁ hL₂ hh m u) x - trigSum L₁ L₂ h m u N x) +
          (fun x ↦ trigSum L₁ L₂ h m u N x - toPhys L₁ L₂ h hL₁ hL₂ hh m u x) := by
        ext x; simp
      rw [heq]
      exact lpNorm_add_le (hmem_box.sub htrig_mem) one_le_two
    have hneg : lpNorm (fun x ↦ Wkp.value m (toWkpBox L₁ L₂ h hL₁ hL₂ hh m u) x -
          trigSum L₁ L₂ h m u N x) 2 (volume.restrict (periodicBox L₁ L₂ h)) =
        lpNorm (fun x ↦ trigSum L₁ L₂ h m u N x -
          Wkp.value m (toWkpBox L₁ L₂ h hL₁ hL₂ hh m u) x) 2
          (volume.restrict (periodicBox L₁ L₂ h)) := by
      rw [show (fun x ↦ Wkp.value m (toWkpBox L₁ L₂ h hL₁ hL₂ hh m u) x - trigSum L₁ L₂ h m u N x) =
          -(fun x ↦ trigSum L₁ L₂ h m u N x - Wkp.value m (toWkpBox L₁ L₂ h hL₁ hL₂ hh m u) x)
        from funext fun _ ↦ by simp, ← toReal_eLpNorm, ← toReal_eLpNorm, eLpNorm_neg]
    have hmono : lpNorm (fun x ↦ trigSum L₁ L₂ h m u N x - toPhys L₁ L₂ h hL₁ hL₂ hh m u x) 2
          (volume.restrict (periodicBox L₁ L₂ h)) ≤
        lpNorm (fun x ↦ trigSum L₁ L₂ h m u N x - toPhys L₁ L₂ h hL₁ hL₂ hh m u x) 2
          (volume.restrict (extPeriodicBox L₁ L₂ h)) := by
      have htrig_ext : MemLp (trigSum L₁ L₂ h m u N) 2 (volume.restrict (extPeriodicBox L₁ L₂ h)) :=
        (contDiff_trigSum L₁ L₂ h m u N).continuous.continuousOn.memLp_restrict_of_subset_isCompact
          (isBounded_extPeriodicBox L₁ L₂ h).isCompact_closure
          (isOpen_extPeriodicBox L₁ L₂ h).measurableSet subset_closure 2
      have hsub_ext : MemLp (fun x ↦ trigSum L₁ L₂ h m u N x - toPhys L₁ L₂ h hL₁ hL₂ hh m u x)
          2 (volume.restrict (extPeriodicBox L₁ L₂ h)) :=
        htrig_ext.sub (Lp.memLp _)
      rw [← toReal_eLpNorm, ← toReal_eLpNorm]
      exact ENNReal.toReal_mono hsub_ext.eLpNorm_ne_top
        (eLpNorm_mono_measure _
          (Measure.restrict_mono (periodicBox_subset_extPeriodicBox L₁ L₂ h) le_rfl))
    linarith
  have hzero : lpNorm (fun x ↦ Wkp.value m (toWkpBox L₁ L₂ h hL₁ hL₂ hh m u) x -
      toPhys L₁ L₂ h hL₁ hL₂ hh m u x) 2 (volume.restrict (periodicBox L₁ L₂ h)) = 0 := by
    have ht0 : Tendsto (fun N ↦
        lpNorm (fun x ↦ trigSum L₁ L₂ h m u N x -
          Wkp.value m (toWkpBox L₁ L₂ h hL₁ hL₂ hh m u) x) 2
          (volume.restrict (periodicBox L₁ L₂ h)) +
        lpNorm (fun x ↦ trigSum L₁ L₂ h m u N x -
          toPhys L₁ L₂ h hL₁ hL₂ hh m u x) 2 (volume.restrict (extPeriodicBox L₁ L₂ h)))
        atTop (𝓝 (0 + 0)) :=
      (tendsto_trigSum_toWkpBox_L2_box hL₁ hL₂ hh m u).add
        (tendsto_trigSum_toPhys_L2_ext hL₁ hL₂ hh m u)
    rw [add_zero] at ht0
    exact le_antisymm (ge_of_tendsto ht0 (Filter.Eventually.of_forall hle)) lpNorm_nonneg
  have he0 : eLpNorm (fun x ↦ Wkp.value m (toWkpBox L₁ L₂ h hL₁ hL₂ hh m u) x -
      toPhys L₁ L₂ h hL₁ hL₂ hh m u x) 2 (volume.restrict (periodicBox L₁ L₂ h)) = 0 := by
    rw [← toReal_eLpNorm] at hzero
    exact (ENNReal.toReal_eq_zero_iff _).mp hzero |>.resolve_right
      (hmem_box.sub hmem_ext).eLpNorm_ne_top
  have hae := (eLpNorm_eq_zero_iff (by norm_num)).mp he0
  exact hae.mono fun x hx ↦ sub_eq_zero.mp hx

theorem memPeriodicDomainHk_toPhys {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (m : ℕ) (u : PerH) :
    MemPeriodicDomainHk L₁ L₂ h m (toPhys L₁ L₂ h hL₁ hL₂ hh m u) :=
  ⟨⟨isOpen_periodicBox L₁ L₂ h, toWkpBox L₁ L₂ h hL₁ hL₂ hh m u,
      toWkpBox_value_ae_eq_toPhys hL₁ hL₂ hh m u⟩,
   ⟨isOpen_extPeriodicBox L₁ L₂ h, toWkpExt L₁ L₂ h hL₁ hL₂ hh m u, Filter.EventuallyEq.rfl⟩⟩

theorem domainHkNormSq_toPhys_le {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (m : ℕ) (u : PerH) :
    domainHkNormSq (periodicBox L₁ L₂ h) m (toPhys L₁ L₂ h hL₁ hL₂ hh m u) ≤
      ((m + 1 : ℕ) : ℝ) ^ 2 * boxVol L₁ L₂ h * ‖u‖ ^ 2 := by
  rw [domainHkNormSq_eq_norm_sq (hΩ := isOpen_periodicBox L₁ L₂ h)
    (toWkpBox L₁ L₂ h hL₁ hL₂ hh m u) (toWkpBox_value_ae_eq_toPhys hL₁ hL₂ hh m u)]
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_toWkpBox_le hL₁ hL₂ hh m u) 2
  calc ‖toWkpBox L₁ L₂ h hL₁ hL₂ hh m u‖ ^ 2
    _ ≤ (((m + 1 : ℕ) : ℝ) * Real.sqrt (boxVol L₁ L₂ h) * ‖u‖) ^ 2 := h1
    _ = ((m + 1 : ℕ) : ℝ) ^ 2 * boxVol L₁ L₂ h * ‖u‖ ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (boxVol_pos hL₁ hL₂ hh).le]

theorem isAeBoxPeriodicOnExt_toPhys {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (m : ℕ) (u : PerH) :
    IsAeBoxPeriodicOnExt L₁ L₂ h (toPhys L₁ L₂ h hL₁ hL₂ hh m u) := by
  intro n
  let f := toPhys L₁ L₂ h hL₁ hL₂ hh m u
  let a := boxShiftVec L₁ L₂ h n
  have hf_ext : MemLp f 2 (volume.restrict (extPeriodicBox L₁ L₂ h)) := Lp.memLp _
  have hf_sub : MemLp f 2 (volume.restrict (extSubBox L₁ L₂ h n)) :=
    hf_ext.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
  have hf_sh : MemLp (fun x ↦ f (x - a)) 2 (volume.restrict (extSubBox L₁ L₂ h n)) := by
    have hmp : MeasurePreserving (fun x ↦ x + (-a)) volume volume :=
      measurePreserving_add_right volume (-a)
    have hcomp : MemLp (fun x ↦ f (x + (-a))) 2 (volume.restrict (extSubBox L₁ L₂ h n)) := by
      have hopen : IsOpen (extSubBox L₁ L₂ h n) :=
        (isOpen_extPeriodicBox L₁ L₂ h).inter
          ((isOpen_periodicBox L₁ L₂ h).preimage (continuous_id.sub continuous_const))
      have hmeas : AEStronglyMeasurable (fun x ↦ f (x + (-a)))
          (volume.restrict (extSubBox L₁ L₂ h n)) := by
        obtain ⟨g, hg_sm, hg_ae⟩ := hf_ext.aestronglyMeasurable
        refine ⟨fun x ↦ g (x + (-a)),
          hg_sm.comp_measurable (continuous_add_const (-a)).measurable, ?_⟩
        rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' hopen.measurableSet]
        have hinc : {x | f (x + (-a)) ≠ g (x + (-a))} ∩ extSubBox L₁ L₂ h n ⊆
            (fun x ↦ x + (-a)) ⁻¹' ({y | f y ≠ g y} ∩ extPeriodicBox L₁ L₂ h) := by
          intro x ⟨hne, hxsub⟩
          have hx2 : x - boxShiftVec L₁ L₂ h n ∈ periodicBox L₁ L₂ h := hxsub.2
          exact ⟨hne, periodicBox_subset_extPeriodicBox L₁ L₂ h
            (by simpa only [sub_eq_add_neg] using hx2)⟩
        refine measure_mono_null hinc ?_
        rw [hmp.measure_preimage_emb (measurableEmbedding_addRight (-a))]
        have hnull := ae_iff.mp hg_ae
        rwa [Measure.restrict_apply' (isOpen_extPeriodicBox L₁ L₂ h).measurableSet] at hnull
      have hbound : eLpNorm (fun x ↦ f (x + (-a))) 2 (volume.restrict (extSubBox L₁ L₂ h n)) ≤
          eLpNorm f 2 (volume.restrict (extPeriodicBox L₁ L₂ h)) := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hmeas,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
            hf_ext.aestronglyMeasurable]
        simp only [ENNReal.toReal_ofNat]
        refine ENNReal.rpow_le_rpow ?_ (by positivity)
        have hchg := hmp.setLIntegral_comp_preimage_emb
          (measurableEmbedding_addRight (-a)) (fun y ↦ ‖f y‖ₑ ^ (2 : ℝ))
          ((fun x ↦ x + (-a)) '' extSubBox L₁ L₂ h n)
        have hpre : (fun x ↦ x + (-a)) ⁻¹' ((fun x ↦ x + (-a)) '' extSubBox L₁ L₂ h n) =
            extSubBox L₁ L₂ h n :=
          Set.preimage_image_eq _ (add_left_injective (-a))
        rw [hpre] at hchg
        rw [hchg]
        refine lintegral_mono_set fun y hy ↦ ?_
        rcases hy with ⟨x, hx, rfl⟩
        have hx2 : x - boxShiftVec L₁ L₂ h n ∈ periodicBox L₁ L₂ h := hx.2
        exact periodicBox_subset_extPeriodicBox L₁ L₂ h (by simpa only [sub_eq_add_neg] using hx2)
      exact hbound.trans_lt hf_ext.eLpNorm_lt_top
    simpa only [sub_eq_add_neg] using hcomp
  have hle (N : ℕ) :
      lpNorm (fun x ↦ f x - f (x - a)) 2 (volume.restrict (extSubBox L₁ L₂ h n)) ≤
        2 * lpNorm (fun x ↦ trigSum L₁ L₂ h m u N x - f x) 2
          (volume.restrict (extPeriodicBox L₁ L₂ h)) := by
    have htp : (fun x ↦ trigSum L₁ L₂ h m u N x) =ᵐ[volume.restrict (extSubBox L₁ L₂ h n)]
        fun x ↦ trigSum L₁ L₂ h m u N (x - a) :=
      isAeBoxPeriodicOnExt_of_isBoxPeriodic (isBoxPeriodic_trigSum hL₁ hL₂ hh m u N) n
    have htrig_mem : MemLp (trigSum L₁ L₂ h m u N) 2 (volume.restrict (extPeriodicBox L₁ L₂ h)) :=
      (contDiff_trigSum L₁ L₂ h m u N).continuous.continuousOn.memLp_restrict_of_subset_isCompact
        (isBounded_extPeriodicBox L₁ L₂ h).isCompact_closure
        (isOpen_extPeriodicBox L₁ L₂ h).measurableSet subset_closure 2
    have htrig_sub : MemLp (trigSum L₁ L₂ h m u N) 2 (volume.restrict (extSubBox L₁ L₂ h n)) :=
      htrig_mem.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
    have hsplit : (fun x ↦ f x - f (x - a)) =ᵐ[volume.restrict (extSubBox L₁ L₂ h n)]
        (fun x ↦ f x - trigSum L₁ L₂ h m u N x) +
        (fun x ↦ trigSum L₁ L₂ h m u N (x - a) - f (x - a)) := by
      filter_upwards [htp] with x hx
      simp only [Pi.add_apply]
      linarith
    have hsh_mem : MemLp (fun x ↦ trigSum L₁ L₂ h m u N (x - a) - f (x - a)) 2
        (volume.restrict (extSubBox L₁ L₂ h n)) := by
      have heq : (fun x ↦ trigSum L₁ L₂ h m u N (x - a) - f (x - a))
          =ᵐ[volume.restrict (extSubBox L₁ L₂ h n)] fun x ↦ trigSum L₁ L₂ h m u N x - f (x - a) :=
        htp.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx]
      exact (htrig_sub.sub hf_sh).ae_eq heq.symm
    have hsub_mem : MemLp (fun x ↦ f x - trigSum L₁ L₂ h m u N x) 2
        (volume.restrict (extSubBox L₁ L₂ h n)) := hf_sub.sub htrig_sub
    have hdiff_mem : MemLp (fun x ↦ trigSum L₁ L₂ h m u N x - f x) 2
        (volume.restrict (extPeriodicBox L₁ L₂ h)) := htrig_mem.sub hf_ext
    rw [lpNorm_congr_ae hsplit]
    have htri := lpNorm_add_le hsub_mem
      (g := fun x ↦ trigSum L₁ L₂ h m u N (x - a) - f (x - a)) one_le_two
    have hterm1 : lpNorm (fun x ↦ f x - trigSum L₁ L₂ h m u N x) 2
          (volume.restrict (extSubBox L₁ L₂ h n)) ≤
        lpNorm (fun x ↦ trigSum L₁ L₂ h m u N x - f x) 2
          (volume.restrict (extPeriodicBox L₁ L₂ h)) := by
      rw [show (fun x ↦ f x - trigSum L₁ L₂ h m u N x) =
          -(fun x ↦ trigSum L₁ L₂ h m u N x - f x) from funext fun _ ↦ by simp,
        ← toReal_eLpNorm, ← toReal_eLpNorm, eLpNorm_neg]
      exact ENNReal.toReal_mono hdiff_mem.eLpNorm_ne_top
        (eLpNorm_mono_measure _ (Measure.restrict_mono inter_subset_left le_rfl))
    have hterm2 : lpNorm (fun x ↦ trigSum L₁ L₂ h m u N (x - a) - f (x - a)) 2
          (volume.restrict (extSubBox L₁ L₂ h n)) ≤
        lpNorm (fun x ↦ trigSum L₁ L₂ h m u N x - f x) 2
          (volume.restrict (extPeriodicBox L₁ L₂ h)) := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm]
      refine ENNReal.toReal_mono hdiff_mem.eLpNorm_ne_top ?_
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
            hsh_mem.aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
            hdiff_mem.aestronglyMeasurable]
      simp only [ENNReal.toReal_ofNat]
      refine ENNReal.rpow_le_rpow ?_ (by positivity)
      have hmp : MeasurePreserving (fun x ↦ x + (-a)) volume volume :=
        measurePreserving_add_right volume (-a)
      have hchg := hmp.setLIntegral_comp_preimage_emb
        (measurableEmbedding_addRight (-a))
        (fun y ↦ ‖trigSum L₁ L₂ h m u N y - f y‖ₑ ^ (2 : ℝ))
        ((fun x ↦ x + (-a)) '' extSubBox L₁ L₂ h n)
      have hpre : (fun x ↦ x + (-a)) ⁻¹' ((fun x ↦ x + (-a)) '' extSubBox L₁ L₂ h n) =
          extSubBox L₁ L₂ h n :=
        Set.preimage_image_eq _ (add_left_injective (-a))
      rw [hpre] at hchg
      simp_rw [sub_eq_add_neg] at hchg ⊢
      rw [hchg]
      refine lintegral_mono_set fun y hy ↦ ?_
      rcases hy with ⟨x, hx, rfl⟩
      have hx2 : x - boxShiftVec L₁ L₂ h n ∈ periodicBox L₁ L₂ h := hx.2
      exact periodicBox_subset_extPeriodicBox L₁ L₂ h (by simpa only [sub_eq_add_neg] using hx2)
    linarith
  have ht0 := (tendsto_trigSum_toPhys_L2_ext hL₁ hL₂ hh m u).const_mul 2
  rw [mul_zero] at ht0
  have hzero : lpNorm (fun x ↦ f x - f (x - a)) 2 (volume.restrict (extSubBox L₁ L₂ h n)) = 0 :=
    le_antisymm (ge_of_tendsto ht0 (Filter.Eventually.of_forall hle)) lpNorm_nonneg
  have he0 : eLpNorm (fun x ↦ f x - f (x - a)) 2 (volume.restrict (extSubBox L₁ L₂ h n)) = 0 := by
    rw [← toReal_eLpNorm] at hzero
    exact (ENNReal.toReal_eq_zero_iff _).mp hzero |>.resolve_right
      (hf_sub.sub hf_sh).eLpNorm_ne_top
  have hae := (eLpNorm_eq_zero_iff (by norm_num)).mp he0
  exact hae.mono fun x hx ↦ sub_eq_zero.mp hx

@[simp] theorem boxFourierCoeff_toPhys {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (m : ℕ) (u : PerH) (k : Fin 3 → ℤ) :
    boxFourierCoeff L₁ L₂ h (toPhys L₁ L₂ h hL₁ hL₂ hh m u) k = modeCoeff L₁ L₂ h m u k := by
  have hfin : IsFiniteMeasure (volume.restrict (periodicBox L₁ L₂ h)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_periodicBox_lt_top L₁ L₂ h⟩
  have hmem_f : MemLp (toPhys L₁ L₂ h hL₁ hL₂ hh m u) 2 (volume.restrict (periodicBox L₁ L₂ h)) :=
    (memDomainHk_zero_iff_memLp (isOpen_periodicBox L₁ L₂ h)).mp
      ((memPeriodicDomainHk_toPhys hL₁ hL₂ hh m u).1.mono (Nat.zero_le m))
  have hdiff (N : ℕ) :
      ‖boxFourierCoeff L₁ L₂ h (trigSum L₁ L₂ h m u N) k -
          boxFourierCoeff L₁ L₂ h (toPhys L₁ L₂ h hL₁ hL₂ hh m u) k‖ ≤
        (boxVol L₁ L₂ h)⁻¹ * Real.sqrt (boxVol L₁ L₂ h) *
          lpNorm (fun x ↦ trigSum L₁ L₂ h m u N x - toPhys L₁ L₂ h hL₁ hL₂ hh m u x) 2
            (volume.restrict (extPeriodicBox L₁ L₂ h)) := by
    have htrig_mem : MemLp (trigSum L₁ L₂ h m u N) 2 (volume.restrict (periodicBox L₁ L₂ h)) :=
      (contDiff_trigSum L₁ L₂ h m u N).continuous.continuousOn.memLp_restrict_of_subset_isCompact
        (isBounded_periodicBox L₁ L₂ h).isCompact_closure
        (isOpen_periodicBox L₁ L₂ h).measurableSet subset_closure 2
    rw [← boxFourierCoeff_sub (htrig_mem.integrable one_le_two) (hmem_f.integrable one_le_two),
      boxFourierCoeff_def, boxFourierCoeffC_def, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (boxVol_pos hL₁ hL₂ hh)]
    have hint_le : ‖∫ x in periodicBox L₁ L₂ h,
          starRingEnd ℂ (boxChar L₁ L₂ h k x) *
            ((trigSum L₁ L₂ h m u N - toPhys L₁ L₂ h hL₁ hL₂ hh m u) x : ℂ)‖ ≤
        ∫ x in periodicBox L₁ L₂ h,
          ‖trigSum L₁ L₂ h m u N x - toPhys L₁ L₂ h hL₁ hL₂ hh m u x‖ := by
      calc ‖∫ x in periodicBox L₁ L₂ h,
              starRingEnd ℂ (boxChar L₁ L₂ h k x) *
                ((trigSum L₁ L₂ h m u N - toPhys L₁ L₂ h hL₁ hL₂ hh m u) x : ℂ)‖
        _ ≤ ∫ x in periodicBox L₁ L₂ h,
              ‖starRingEnd ℂ (boxChar L₁ L₂ h k x) *
                ((trigSum L₁ L₂ h m u N - toPhys L₁ L₂ h hL₁ hL₂ hh m u) x : ℂ)‖ :=
            norm_integral_le_integral_norm _
        _ = ∫ x in periodicBox L₁ L₂ h,
              ‖trigSum L₁ L₂ h m u N x - toPhys L₁ L₂ h hL₁ hL₂ hh m u x‖ := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
            simp only [Pi.sub_apply, norm_mul, starRingEnd_apply, norm_star, norm_boxChar, one_mul,
              Complex.norm_real]
    have hcs : ∫ x in periodicBox L₁ L₂ h,
          ‖trigSum L₁ L₂ h m u N x - toPhys L₁ L₂ h hL₁ hL₂ hh m u x‖ ≤
        Real.sqrt (boxVol L₁ L₂ h) *
          lpNorm (fun x ↦ trigSum L₁ L₂ h m u N x - toPhys L₁ L₂ h hL₁ hL₂ hh m u x) 2
            (volume.restrict (periodicBox L₁ L₂ h)) := by
      have hd_mem : MemLp (fun x ↦ trigSum L₁ L₂ h m u N x - toPhys L₁ L₂ h hL₁ hL₂ hh m u x) 2
          (volume.restrict (periodicBox L₁ L₂ h)) :=
        htrig_mem.sub hmem_f
      rw [lpNorm_two_eq_sqrt_integral hd_mem]
      have hsq_le : (∫ x in periodicBox L₁ L₂ h,
            ‖trigSum L₁ L₂ h m u N x - toPhys L₁ L₂ h hL₁ hL₂ hh m u x‖) ^ 2 ≤
          boxVol L₁ L₂ h * ∫ x in periodicBox L₁ L₂ h,
            ‖trigSum L₁ L₂ h m u N x - toPhys L₁ L₂ h hL₁ hL₂ hh m u x‖ ^ 2 := by
        have h1 : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ) ^ 2)
            (periodicBox L₁ L₂ h) volume :=
          integrableOn_const (volume_periodicBox_lt_top L₁ L₂ h).ne
        have h2 := hd_mem.norm.integrable_sq
        have hvol_int : ∫ _ in periodicBox L₁ L₂ h, (1 : ℝ) ^ 2 = boxVol L₁ L₂ h := by
          have hv := hasSum_sq_boxFourierCoeff hL₁ hL₂ hh
            (memLp_const (1 : ℝ) (μ := volume.restrict (periodicBox L₁ L₂ h)))
          have h10 : ∀ l : Fin 3 → ℤ, boxFourierCoeff L₁ L₂ h (fun _ ↦ 1) l =
              if l = 0 then 1 else 0 := fun l ↦ by
            have hbc := boxFourierCoeffC_boxChar hL₁ hL₂ hh 0 l
            have h0 : boxChar L₁ L₂ h 0 = fun _ ↦ (1 : ℂ) := funext (boxChar_zero L₁ L₂ h)
            rw [h0] at hbc
            simpa only [boxFourierCoeff_def, Complex.ofReal_one, eq_comm] using hbc
          have hs1 : HasSum (fun l : Fin 3 → ℤ ↦
              ‖boxFourierCoeff L₁ L₂ h (fun _ ↦ 1) l‖ ^ 2) 1 := by
            have heq : (fun l : Fin 3 → ℤ ↦ ‖boxFourierCoeff L₁ L₂ h (fun _ ↦ 1) l‖ ^ 2) =
                fun l ↦ if l = 0 then 1 else 0 := by
              ext l; rw [h10 l]; split_ifs <;> simp
            rw [heq]
            exact hasSum_ite_eq (0 : Fin 3 → ℤ) (1 : ℝ)
          have heq1 := hv.unique hs1
          have hpos := boxVol_pos hL₁ hL₂ hh
          calc ∫ _ in periodicBox L₁ L₂ h, (1 : ℝ) ^ 2
            _ = boxVol L₁ L₂ h *
                  ((boxVol L₁ L₂ h)⁻¹ * ∫ _ in periodicBox L₁ L₂ h, (1 : ℝ) ^ 2) := by
                field_simp [hpos.ne']
            _ = boxVol L₁ L₂ h := by rw [heq1, mul_one]
        have hquad (t : ℝ) :
            0 ≤ t ^ 2 * boxVol L₁ L₂ h +
              2 * t * (∫ x in periodicBox L₁ L₂ h,
                ‖trigSum L₁ L₂ h m u N x - toPhys L₁ L₂ h hL₁ hL₂ hh m u x‖) +
              ∫ x in periodicBox L₁ L₂ h,
                ‖trigSum L₁ L₂ h m u N x - toPhys L₁ L₂ h hL₁ hL₂ hh m u x‖ ^ 2 := by
          have hint_d : IntegrableOn (fun x ↦
              ‖trigSum L₁ L₂ h m u N x - toPhys L₁ L₂ h hL₁ hL₂ hh m u x‖)
              (periodicBox L₁ L₂ h) volume := hd_mem.norm.integrable one_le_two
          have hnn : 0 ≤ ∫ x in periodicBox L₁ L₂ h,
              (t * (1 : ℝ) + ‖trigSum L₁ L₂ h m u N x - toPhys L₁ L₂ h hL₁ hL₂ hh m u x‖) ^ 2 :=
            integral_nonneg fun _ ↦ sq_nonneg _
          have hexp : (fun x ↦
                (t * (1 : ℝ) + ‖trigSum L₁ L₂ h m u N x - toPhys L₁ L₂ h hL₁ hL₂ hh m u x‖) ^ 2) =
              fun x ↦ (t ^ 2 * (1 : ℝ) ^ 2 +
                (2 * t) * ‖trigSum L₁ L₂ h m u N x - toPhys L₁ L₂ h hL₁ hL₂ hh m u x‖) +
                ‖trigSum L₁ L₂ h m u N x - toPhys L₁ L₂ h hL₁ hL₂ hh m u x‖ ^ 2 := by
            ext x; ring
          have h12 : IntegrableOn (fun x ↦ t ^ 2 * (1 : ℝ) ^ 2 +
              (2 * t) * ‖trigSum L₁ L₂ h m u N x - toPhys L₁ L₂ h hL₁ hL₂ hh m u x‖)
              (periodicBox L₁ L₂ h) volume :=
            (h1.const_mul (t ^ 2)).add (hint_d.const_mul (2 * t))
          rw [hexp, integral_add h12 h2,
            integral_add (h1.const_mul (t ^ 2)) (hint_d.const_mul (2 * t)),
            integral_const_mul, integral_const_mul, hvol_int] at hnn
          exact hnn
        have hpos := boxVol_pos hL₁ hL₂ hh
        set B := ∫ x in periodicBox L₁ L₂ h,
          ‖trigSum L₁ L₂ h m u N x - toPhys L₁ L₂ h hL₁ hL₂ hh m u x‖
        set C := ∫ x in periodicBox L₁ L₂ h,
          ‖trigSum L₁ L₂ h m u N x - toPhys L₁ L₂ h hL₁ hL₂ hh m u x‖ ^ 2
        have hq := hquad (-B / boxVol L₁ L₂ h)
        have halg : (-B / boxVol L₁ L₂ h) ^ 2 * boxVol L₁ L₂ h +
            2 * (-B / boxVol L₁ L₂ h) * B + C = (boxVol L₁ L₂ h * C - B ^ 2) / boxVol L₁ L₂ h := by
          field_simp [hpos.ne']; ring
        rw [halg] at hq
        have hnum := mul_nonneg hq hpos.le
        rw [div_mul_cancel₀ _ hpos.ne'] at hnum
        linarith
      refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      rw [mul_pow, Real.sq_sqrt (boxVol_pos hL₁ hL₂ hh).le,
        Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
      exact hsq_le
    have hmono : lpNorm (fun x ↦ trigSum L₁ L₂ h m u N x - toPhys L₁ L₂ h hL₁ hL₂ hh m u x) 2
          (volume.restrict (periodicBox L₁ L₂ h)) ≤
        lpNorm (fun x ↦ trigSum L₁ L₂ h m u N x - toPhys L₁ L₂ h hL₁ hL₂ hh m u x) 2
          (volume.restrict (extPeriodicBox L₁ L₂ h)) := by
      have htrig_ext : MemLp (trigSum L₁ L₂ h m u N) 2 (volume.restrict (extPeriodicBox L₁ L₂ h)) :=
        (contDiff_trigSum L₁ L₂ h m u N).continuous.continuousOn.memLp_restrict_of_subset_isCompact
          (isBounded_extPeriodicBox L₁ L₂ h).isCompact_closure
          (isOpen_extPeriodicBox L₁ L₂ h).measurableSet subset_closure 2
      rw [← toReal_eLpNorm, ← toReal_eLpNorm]
      exact ENNReal.toReal_mono (htrig_ext.sub (Lp.memLp _)).eLpNorm_ne_top
        (eLpNorm_mono_measure _
          (Measure.restrict_mono (periodicBox_subset_extPeriodicBox L₁ L₂ h) le_rfl))
    have hpos := boxVol_pos hL₁ hL₂ hh
    calc (boxVol L₁ L₂ h)⁻¹ * ‖∫ x in periodicBox L₁ L₂ h,
            starRingEnd ℂ (boxChar L₁ L₂ h k x) *
              ((trigSum L₁ L₂ h m u N - toPhys L₁ L₂ h hL₁ hL₂ hh m u) x : ℂ)‖
      _ ≤ (boxVol L₁ L₂ h)⁻¹ * (Real.sqrt (boxVol L₁ L₂ h) *
            lpNorm (fun x ↦ trigSum L₁ L₂ h m u N x - toPhys L₁ L₂ h hL₁ hL₂ hh m u x) 2
              (volume.restrict (periodicBox L₁ L₂ h))) :=
          mul_le_mul_of_nonneg_left (hint_le.trans hcs) (inv_nonneg.mpr hpos.le)
      _ ≤ (boxVol L₁ L₂ h)⁻¹ * (Real.sqrt (boxVol L₁ L₂ h) *
            lpNorm (fun x ↦ trigSum L₁ L₂ h m u N x - toPhys L₁ L₂ h hL₁ hL₂ hh m u x) 2
              (volume.restrict (extPeriodicBox L₁ L₂ h))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmono (Real.sqrt_nonneg _))
            (inv_nonneg.mpr hpos.le)
      _ = (boxVol L₁ L₂ h)⁻¹ * Real.sqrt (boxVol L₁ L₂ h) *
            lpNorm (fun x ↦ trigSum L₁ L₂ h m u N x - toPhys L₁ L₂ h hL₁ hL₂ hh m u x) 2
              (volume.restrict (extPeriodicBox L₁ L₂ h)) := by ring
  let N₀ : ℕ := max (k 0).natAbs (max (k 1).natAbs (k 2).natAbs)
  have hk_mem : ∀ N ≥ N₀, k ∈ symBox N := fun N hN ↦ by
    rw [mem_symBox_iff]
    intro j
    have hj : (k j).natAbs ≤ N := by
      fin_cases j
      · exact (le_max_left _ _).trans hN
      · exact ((le_max_left _ _).trans (le_max_right _ _)).trans hN
      · exact ((le_max_right _ _).trans (le_max_right _ _)).trans hN
    exact abs_le.mp (by rw [← Int.natCast_natAbs]; exact Int.ofNat_le.mpr hj)
  have ht0 := (tendsto_trigSum_toPhys_L2_ext hL₁ hL₂ hh m u).const_mul
    ((boxVol L₁ L₂ h)⁻¹ * Real.sqrt (boxVol L₁ L₂ h))
  rw [mul_zero] at ht0
  have h0 : ‖modeCoeff L₁ L₂ h m u k -
      boxFourierCoeff L₁ L₂ h (toPhys L₁ L₂ h hL₁ hL₂ hh m u) k‖ ≤ 0 := by
    refine ge_of_tendsto ht0 (Filter.eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩)
    have h1 := hdiff N
    rw [boxFourierCoeff_trigSum hL₁ hL₂ hh m u N k] at h1
    simpa only [hk_mem N hN, ↓reduceIte] using h1
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp h0)).symm

theorem toPhys_ae_eq_fourierEval_box {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {m : ℕ} (hm : 2 ≤ m) (u : PerH) :
    toPhys L₁ L₂ h hL₁ hL₂ hh m u =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
      perFourierEval L₁ L₂ h m u := by
  have h1 : MemLp (toPhys L₁ L₂ h hL₁ hL₂ hh m u) 2 (volume.restrict (periodicBox L₁ L₂ h)) :=
    (memDomainHk_zero_iff_memLp (isOpen_periodicBox L₁ L₂ h)).mp
      ((memPeriodicDomainHk_toPhys hL₁ hL₂ hh m u).1.mono (Nat.zero_le m))
  have h2 : MemLp (perFourierEval L₁ L₂ h m u) 2 (volume.restrict (periodicBox L₁ L₂ h)) :=
    (continuous_perFourierEval hL₁ hL₂ hh hm u).continuousOn.memLp_restrict_of_subset_isCompact
      (isBounded_periodicBox L₁ L₂ h).isCompact_closure
      (isOpen_periodicBox L₁ L₂ h).measurableSet subset_closure 2
  refine ae_eq_of_boxFourierCoeff_eq hL₁ hL₂ hh h1 h2 fun k ↦ ?_
  rw [boxFourierCoeff_toPhys, boxFourierCoeff_fourierEval hL₁ hL₂ hh hm]

theorem toPhys_ae_eq_fourierEval_ext {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {m : ℕ} (hm : 2 ≤ m) (u : PerH) :
    toPhys L₁ L₂ h hL₁ hL₂ hh m u =ᵐ[volume.restrict (extPeriodicBox L₁ L₂ h)]
      perFourierEval L₁ L₂ h m u :=
  ae_eq_extPeriodicBox_of_periodicBox_of_isAeBoxPeriodicOnExt hh
    (isAeBoxPeriodicOnExt_toPhys hL₁ hL₂ hh m u)
    (isAeBoxPeriodicOnExt_of_isBoxPeriodic (isBoxPeriodic_perFourierEval hL₁ hL₂ hh m u))
    (toPhys_ae_eq_fourierEval_box hL₁ hL₂ hh hm u)

theorem memPeriodicDomainHk_fourierEval {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {m : ℕ} (hm : 2 ≤ m) (u : PerH) :
    MemPeriodicDomainHk L₁ L₂ h m (perFourierEval L₁ L₂ h m u) :=
  ⟨(memPeriodicDomainHk_toPhys hL₁ hL₂ hh m u).1.congr_ae
      (toPhys_ae_eq_fourierEval_box hL₁ hL₂ hh hm u),
   (memPeriodicDomainHk_toPhys hL₁ hL₂ hh m u).2.congr_ae
      (toPhys_ae_eq_fourierEval_ext hL₁ hL₂ hh hm u)⟩

theorem domainHkNormSq_fourierEval_le {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {m : ℕ} (hm : 2 ≤ m) (u : PerH) :
    domainHkNormSq (periodicBox L₁ L₂ h) m (perFourierEval L₁ L₂ h m u) ≤
      ((m + 1 : ℕ) : ℝ) ^ 2 * boxVol L₁ L₂ h * ‖u‖ ^ 2 := by
  rw [← domainHkNormSq_congr_ae (toPhys_ae_eq_fourierEval_box hL₁ hL₂ hh hm u)]
  exact domainHkNormSq_toPhys_le hL₁ hL₂ hh m u

theorem toPhys_add_ae_eq_ext {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (m : ℕ) (u v : PerH) :
    toPhys L₁ L₂ h hL₁ hL₂ hh m (u + v) =ᵐ[volume.restrict (extPeriodicBox L₁ L₂ h)]
      toPhys L₁ L₂ h hL₁ hL₂ hh m u + toPhys L₁ L₂ h hL₁ hL₂ hh m v := by
  simp only [toPhys, map_add, Wkp.value_add]
  exact Lp.coeFn_add _ _

theorem toPhys_add_ae_eq_box {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (m : ℕ) (u v : PerH) :
    toPhys L₁ L₂ h hL₁ hL₂ hh m (u + v) =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
      toPhys L₁ L₂ h hL₁ hL₂ hh m u + toPhys L₁ L₂ h hL₁ hL₂ hh m v :=
  ae_restrict_of_ae_restrict_of_subset (periodicBox_subset_extPeriodicBox L₁ L₂ h)
    (toPhys_add_ae_eq_ext hL₁ hL₂ hh m u v)

theorem toPhys_smul_ae_eq_ext {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (m : ℕ) (c : ℝ) (u : PerH) :
    toPhys L₁ L₂ h hL₁ hL₂ hh m (c • u) =ᵐ[volume.restrict (extPeriodicBox L₁ L₂ h)]
      c • toPhys L₁ L₂ h hL₁ hL₂ hh m u := by
  simp only [toPhys, map_smul, Wkp.value_smul]
  exact Lp.coeFn_smul c _

theorem toPhys_smul_ae_eq_box {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (m : ℕ) (c : ℝ) (u : PerH) :
    toPhys L₁ L₂ h hL₁ hL₂ hh m (c • u) =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
      c • toPhys L₁ L₂ h hL₁ hL₂ hh m u :=
  ae_restrict_of_ae_restrict_of_subset (periodicBox_subset_extPeriodicBox L₁ L₂ h)
    (toPhys_smul_ae_eq_ext hL₁ hL₂ hh m c u)

theorem toPhys_sub_ae_eq_ext {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (m : ℕ) (u v : PerH) :
    toPhys L₁ L₂ h hL₁ hL₂ hh m (u - v) =ᵐ[volume.restrict (extPeriodicBox L₁ L₂ h)]
      toPhys L₁ L₂ h hL₁ hL₂ hh m u - toPhys L₁ L₂ h hL₁ hL₂ hh m v := by
  simp only [toPhys, ← Wkp.valueL_apply, map_sub]
  exact Lp.coeFn_sub _ _

theorem toPhys_sub_ae_eq_box {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (m : ℕ) (u v : PerH) :
    toPhys L₁ L₂ h hL₁ hL₂ hh m (u - v) =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
      toPhys L₁ L₂ h hL₁ hL₂ hh m u - toPhys L₁ L₂ h hL₁ hL₂ hh m v :=
  ae_restrict_of_ae_restrict_of_subset (periodicBox_subset_extPeriodicBox L₁ L₂ h)
    (toPhys_sub_ae_eq_ext hL₁ hL₂ hh m u v)

theorem toPhys_embedPerH_ae_eq_box {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (u : PerH) :
    toPhys L₁ L₂ h hL₁ hL₂ hh m₁ (embedPerH L₁ L₂ h hm u)
      =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] toPhys L₁ L₂ h hL₁ hL₂ hh m₂ u := by
  have h1 : MemLp (toPhys L₁ L₂ h hL₁ hL₂ hh m₁ (embedPerH L₁ L₂ h hm u)) 2
      (volume.restrict (periodicBox L₁ L₂ h)) :=
    (memDomainHk_zero_iff_memLp (isOpen_periodicBox L₁ L₂ h)).mp
      ((memPeriodicDomainHk_toPhys hL₁ hL₂ hh m₁ _).1.mono (Nat.zero_le m₁))
  have h2 : MemLp (toPhys L₁ L₂ h hL₁ hL₂ hh m₂ u) 2 (volume.restrict (periodicBox L₁ L₂ h)) :=
    (memDomainHk_zero_iff_memLp (isOpen_periodicBox L₁ L₂ h)).mp
      ((memPeriodicDomainHk_toPhys hL₁ hL₂ hh m₂ u).1.mono (Nat.zero_le m₂))
  refine ae_eq_of_boxFourierCoeff_eq hL₁ hL₂ hh h1 h2 fun k ↦ ?_
  rw [boxFourierCoeff_toPhys, boxFourierCoeff_toPhys, modeCoeff_embedPerH]

theorem toPhys_embedPerH_ae_eq_ext {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (u : PerH) :
    toPhys L₁ L₂ h hL₁ hL₂ hh m₁ (embedPerH L₁ L₂ h hm u)
      =ᵐ[volume.restrict (extPeriodicBox L₁ L₂ h)] toPhys L₁ L₂ h hL₁ hL₂ hh m₂ u :=
  ae_eq_extPeriodicBox_of_periodicBox_of_isAeBoxPeriodicOnExt hh
    (isAeBoxPeriodicOnExt_toPhys hL₁ hL₂ hh m₁ _)
    (isAeBoxPeriodicOnExt_toPhys hL₁ hL₂ hh m₂ u)
    (toPhys_embedPerH_ae_eq_box hL₁ hL₂ hh hm u)

/-- Weak partial derivatives on `periodicBox` correspond to `derivMode`. -/
theorem weakPartialDeriv_toPhys_box_ae_eq {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (m : ℕ) (j : Fin 3) (u : PerH) :
    weakPartialDeriv (periodicBox L₁ L₂ h) j (toPhys L₁ L₂ h hL₁ hL₂ hh (m + 1) u)
      =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
    toPhys L₁ L₂ h hL₁ hL₂ hh m (derivMode L₁ L₂ h j u) := by
  have hm1 : MemPeriodicDomainHk L₁ L₂ h 1 (toPhys L₁ L₂ h hL₁ hL₂ hh (m + 1) u) :=
    ⟨(memPeriodicDomainHk_toPhys hL₁ hL₂ hh (m + 1) u).1.mono (Nat.succ_le_succ (Nat.zero_le m)),
     (memPeriodicDomainHk_toPhys hL₁ hL₂ hh (m + 1) u).2.mono (Nat.succ_le_succ (Nat.zero_le m))⟩
  have h1 : MemLp (weakPartialDeriv (periodicBox L₁ L₂ h) j (toPhys L₁ L₂ h hL₁ hL₂ hh (m + 1) u))
      2 (volume.restrict (periodicBox L₁ L₂ h)) :=
    (memDomainHk_zero_iff_memLp (isOpen_periodicBox L₁ L₂ h)).mp (hm1.1.weakPartialDeriv_mem j)
  have h2 : MemLp (toPhys L₁ L₂ h hL₁ hL₂ hh m (derivMode L₁ L₂ h j u)) 2
      (volume.restrict (periodicBox L₁ L₂ h)) :=
    (memDomainHk_zero_iff_memLp (isOpen_periodicBox L₁ L₂ h)).mp
      ((memPeriodicDomainHk_toPhys hL₁ hL₂ hh m _).1.mono (Nat.zero_le m))
  refine ae_eq_of_boxFourierCoeff_eq hL₁ hL₂ hh h1 h2 fun k ↦ ?_
  rw [boxFourierCoeff_weakPartialDeriv hL₁ hL₂ hh hm1
    (isAeBoxPeriodicOnExt_toPhys hL₁ hL₂ hh (m + 1) u) j k,
    boxFourierCoeff_toPhys, boxFourierCoeff_toPhys, modeCoeff_derivMode]

/-- Weak partial derivatives on `extPeriodicBox` correspond to `derivMode`. -/
theorem weakPartialDeriv_toPhys_ext_ae_eq {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (m : ℕ) (j : Fin 3) (u : PerH) :
    weakPartialDeriv (extPeriodicBox L₁ L₂ h) j (toPhys L₁ L₂ h hL₁ hL₂ hh (m + 1) u)
      =ᵐ[volume.restrict (extPeriodicBox L₁ L₂ h)]
    toPhys L₁ L₂ h hL₁ hL₂ hh m (derivMode L₁ L₂ h j u) := by
  have hm1 : MemPeriodicDomainHk L₁ L₂ h 1 (toPhys L₁ L₂ h hL₁ hL₂ hh (m + 1) u) :=
    ⟨(memPeriodicDomainHk_toPhys hL₁ hL₂ hh (m + 1) u).1.mono (Nat.succ_le_succ (Nat.zero_le m)),
     (memPeriodicDomainHk_toPhys hL₁ hL₂ hh (m + 1) u).2.mono (Nat.succ_le_succ (Nat.zero_le m))⟩
  refine ae_eq_extPeriodicBox_of_periodicBox_of_isAeBoxPeriodicOnExt hh
    (isAeBoxPeriodicOnExt_weakPartialDeriv_ext hm1
      (isAeBoxPeriodicOnExt_toPhys hL₁ hL₂ hh (m + 1) u) j)
    (isAeBoxPeriodicOnExt_toPhys hL₁ hL₂ hh m _) ?_
  exact (weakPartialDeriv_periodicBox_ae_eq_ext hm1 j).symm.trans
    (weakPartialDeriv_toPhys_box_ae_eq hL₁ hL₂ hh m j u)

/-- Compatibility between modal $H^2 \times L^2 \to L^2$ multiplication and pointwise products on
`periodicBox L₁ L₂ h`. -/
theorem toPhys_mulH2L2_ae_eq_box {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (u v : PerH) :
    toPhys L₁ L₂ h hL₁ hL₂ hh 0 (mulH2L2 L₁ L₂ h hL₁ hL₂ hh u v)
      =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
    fun x ↦ perFourierEval L₁ L₂ h 2 u x * toPhys L₁ L₂ h hL₁ hL₂ hh 0 v x := by
  have hu2 : MemLp (perFourierEval L₁ L₂ h 2 u) 2 (volume.restrict (periodicBox L₁ L₂ h)) :=
    (continuous_perFourierEval hL₁ hL₂ hh le_rfl u).continuousOn.memLp_restrict_of_subset_isCompact
      (isBounded_periodicBox L₁ L₂ h).isCompact_closure
      (isOpen_periodicBox L₁ L₂ h).measurableSet subset_closure 2
  have hv0 : MemLp (toPhys L₁ L₂ h hL₁ hL₂ hh 0 v) 2 (volume.restrict (periodicBox L₁ L₂ h)) :=
    (memDomainHk_zero_iff_memLp (isOpen_periodicBox L₁ L₂ h)).mp
      (memPeriodicDomainHk_toPhys hL₁ hL₂ hh 0 v).1
  have hprod : MemLp (fun x ↦ perFourierEval L₁ L₂ h 2 u x * toPhys L₁ L₂ h hL₁ hL₂ hh 0 v x) 2
      (volume.restrict (periodicBox L₁ L₂ h)) := by
    refine hv0.const_mul (perSobolevConst L₁ L₂ h * ‖u‖) |>.mono
      ((continuous_perFourierEval hL₁ hL₂ hh le_rfl u).aestronglyMeasurable.mul
        hv0.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (mul_nonneg (perSobolevConst_pos hL₁ hL₂ hh).le (norm_nonneg u))]
    exact mul_le_mul_of_nonneg_right (abs_fourierEval_le hL₁ hL₂ hh le_rfl u x) (abs_nonneg _)
  have hlhs : MemLp (toPhys L₁ L₂ h hL₁ hL₂ hh 0 (mulH2L2 L₁ L₂ h hL₁ hL₂ hh u v)) 2
      (volume.restrict (periodicBox L₁ L₂ h)) :=
    (memDomainHk_zero_iff_memLp (isOpen_periodicBox L₁ L₂ h)).mp
      (memPeriodicDomainHk_toPhys hL₁ hL₂ hh 0 _).1
  refine ae_eq_of_boxFourierCoeff_eq hL₁ hL₂ hh hlhs hprod fun k ↦ ?_
  rw [boxFourierCoeff_toPhys, modeCoeff_mulH2L2]
  have hconv := hasSum_boxFourierCoeff_mul hL₁ hL₂ hh hu2 hv0 k
  simp_rw [boxFourierCoeff_fourierEval hL₁ hL₂ hh le_rfl, boxFourierCoeff_toPhys] at hconv
  rw [← hconv.tsum_eq, perFourierConv_comm, perFourierConv_def]
  exact tsum_congr fun l ↦ mul_comm _ _

end SobolevReconstruction

/-! ### 2. Converse constructors and Parseval inner product -/

section ConverseConstructors

/-- Construct an element of `PerH` at Sobolev order $m$ from a periodic $H^m$ physical field. -/
def ofPeriodicHk {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (m : ℕ) (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hf : MemPeriodicDomainHk L₁ L₂ h m f) (hper : IsAeBoxPeriodicOnExt L₁ L₂ h f) : PerH :=
  PerH.ofSummable
    (fun k ↦ ((Real.sqrt (sobolevWeight L₁ L₂ h m k) : ℝ) : ℂ) * boxFourierCoeff L₁ L₂ h f k)
    (by
      have hsum := (summable_and_tsum_sobolevWeight_mul_sq_boxFourierCoeff_le
        hL₁ hL₂ hh m f hf hper).1
      refine hsum.congr fun k ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.sqrt_pos.mpr (sobolevWeight_pos L₁ L₂ h m k)), mul_pow,
        Real.sq_sqrt (sobolevWeight_pos L₁ L₂ h m k).le])
    (fun k ↦ by
      rw [sobolevWeight_neg, boxFourierCoeff_neg, map_mul, Complex.conj_ofReal])

@[simp] theorem modeCoeff_ofPeriodicHk {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (m : ℕ) (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hf : MemPeriodicDomainHk L₁ L₂ h m f) (hper : IsAeBoxPeriodicOnExt L₁ L₂ h f)
    (k : Fin 3 → ℤ) :
    modeCoeff L₁ L₂ h m (ofPeriodicHk hL₁ hL₂ hh m f hf hper) k = boxFourierCoeff L₁ L₂ h f k := by
  rw [modeCoeff_def, ofPeriodicHk, PerH.ofSummable_apply, ← mul_assoc,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (sobolevWeight_pos L₁ L₂ h m k)).ne'), one_mul]

theorem norm_sq_ofPeriodicHk_le {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (m : ℕ) (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hf : MemPeriodicDomainHk L₁ L₂ h m f) (hper : IsAeBoxPeriodicOnExt L₁ L₂ h f) :
    ‖ofPeriodicHk hL₁ hL₂ hh m f hf hper‖ ^ 2 ≤
      (4 ^ m / boxVol L₁ L₂ h) * domainHkNormSq (periodicBox L₁ L₂ h) m f := by
  rw [norm_sq_PerH]
  have hle := (summable_and_tsum_sobolevWeight_mul_sq_boxFourierCoeff_le hL₁ hL₂ hh m f hf hper).2
  refine (le_of_eq ?_).trans hle
  refine tsum_congr fun k ↦ ?_
  rw [ofPeriodicHk, PerH.ofSummable_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.sqrt_pos.mpr (sobolevWeight_pos L₁ L₂ h m k)), mul_pow,
    Real.sq_sqrt (sobolevWeight_pos L₁ L₂ h m k).le]

theorem toPhys_ofPeriodicHk_ae_eq_box {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (m : ℕ) (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hf : MemPeriodicDomainHk L₁ L₂ h m f) (hper : IsAeBoxPeriodicOnExt L₁ L₂ h f) :
    toPhys L₁ L₂ h hL₁ hL₂ hh m (ofPeriodicHk hL₁ hL₂ hh m f hf hper)
      =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] f := by
  have h1 : MemLp (toPhys L₁ L₂ h hL₁ hL₂ hh m (ofPeriodicHk hL₁ hL₂ hh m f hf hper)) 2
      (volume.restrict (periodicBox L₁ L₂ h)) :=
    (memDomainHk_zero_iff_memLp (isOpen_periodicBox L₁ L₂ h)).mp
      ((memPeriodicDomainHk_toPhys hL₁ hL₂ hh m _).1.mono (Nat.zero_le m))
  have h2 : MemLp f 2 (volume.restrict (periodicBox L₁ L₂ h)) :=
    (memDomainHk_zero_iff_memLp (isOpen_periodicBox L₁ L₂ h)).mp (hf.1.mono (Nat.zero_le m))
  refine ae_eq_of_boxFourierCoeff_eq hL₁ hL₂ hh h1 h2 fun k ↦ ?_
  rw [boxFourierCoeff_toPhys, modeCoeff_ofPeriodicHk]

theorem toPhys_ofPeriodicHk_ae_eq_ext {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (m : ℕ) (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hf : MemPeriodicDomainHk L₁ L₂ h m f) (hper : IsAeBoxPeriodicOnExt L₁ L₂ h f) :
    toPhys L₁ L₂ h hL₁ hL₂ hh m (ofPeriodicHk hL₁ hL₂ hh m f hf hper)
      =ᵐ[volume.restrict (extPeriodicBox L₁ L₂ h)] f :=
  ae_eq_extPeriodicBox_of_periodicBox_of_isAeBoxPeriodicOnExt hh
    (isAeBoxPeriodicOnExt_toPhys hL₁ hL₂ hh m _) hper
    (toPhys_ofPeriodicHk_ae_eq_box hL₁ hL₂ hh m f hf hper)

theorem fourierEval_ofPeriodicHk_ae_eq_box {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {m : ℕ} (hm : 2 ≤ m) (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hf : MemPeriodicDomainHk L₁ L₂ h m f) (hper : IsAeBoxPeriodicOnExt L₁ L₂ h f) :
    perFourierEval L₁ L₂ h m (ofPeriodicHk hL₁ hL₂ hh m f hf hper)
      =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] f :=
  (toPhys_ae_eq_fourierEval_box hL₁ hL₂ hh hm _).symm.trans
    (toPhys_ofPeriodicHk_ae_eq_box hL₁ hL₂ hh m f hf hper)

theorem fourierEval_ofPeriodicHk_ae_eq_ext {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {m : ℕ} (hm : 2 ≤ m) (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hf : MemPeriodicDomainHk L₁ L₂ h m f) (hper : IsAeBoxPeriodicOnExt L₁ L₂ h f) :
    perFourierEval L₁ L₂ h m (ofPeriodicHk hL₁ hL₂ hh m f hf hper)
      =ᵐ[volume.restrict (extPeriodicBox L₁ L₂ h)] f :=
  (toPhys_ae_eq_fourierEval_ext hL₁ hL₂ hh hm _).symm.trans
    (toPhys_ofPeriodicHk_ae_eq_ext hL₁ hL₂ hh m f hf hper)

/-- Odd-in-$z$ periodic Sobolev constructor `ofPeriodicOddHk`. -/
def ofPeriodicOddHk {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (m : ℕ) (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hf : MemPeriodicDomainHk L₁ L₂ h m f) (hper : IsAeBoxPeriodicOnExt L₁ L₂ h f)
    (hodd : IsOddInZ f) : PerOddH :=
  ⟨(ofPeriodicHk hL₁ hL₂ hh m f hf hper).1,
    (ofPeriodicHk hL₁ hL₂ hh m f hf hper).2,
    fun k ↦ by
      simp only [ofPeriodicHk, PerH.ofSummable_apply, sobolevWeight_flipZ,
        boxFourierCoeff_flipZ_of_isOddInZ hodd, mul_neg]⟩

@[simp] theorem perOddToPerH_ofPeriodicOddHk {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hh : 0 < h) (m : ℕ) (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hf : MemPeriodicDomainHk L₁ L₂ h m f) (hper : IsAeBoxPeriodicOnExt L₁ L₂ h f)
    (hodd : IsOddInZ f) :
    perOddToPerH (ofPeriodicOddHk hL₁ hL₂ hh m f hf hper hodd) =
      ofPeriodicHk hL₁ hL₂ hh m f hf hper := rfl

/-- Even-in-$z$ periodic Sobolev constructor `ofPeriodicEvenHk`. -/
def ofPeriodicEvenHk {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (m : ℕ) (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hf : MemPeriodicDomainHk L₁ L₂ h m f) (hper : IsAeBoxPeriodicOnExt L₁ L₂ h f)
    (heven : IsEvenInZ f) : PerEvenH :=
  ⟨(ofPeriodicHk hL₁ hL₂ hh m f hf hper).1,
    (ofPeriodicHk hL₁ hL₂ hh m f hf hper).2,
    fun k ↦ by
      simp only [ofPeriodicHk, PerH.ofSummable_apply, sobolevWeight_flipZ,
        boxFourierCoeff_flipZ_of_isEvenInZ heven]⟩

@[simp] theorem perEvenToPerH_ofPeriodicEvenHk {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hh : 0 < h) (m : ℕ) (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hf : MemPeriodicDomainHk L₁ L₂ h m f) (hper : IsAeBoxPeriodicOnExt L₁ L₂ h f)
    (heven : IsEvenInZ f) :
    perEvenToPerH (ofPeriodicEvenHk hL₁ hL₂ hh m f hf hper heven) =
      ofPeriodicHk hL₁ hL₂ hh m f hf hper := rfl

/-- Parseval identity between the physical $L^2(\Omega)$ inner product and `PerH` inner product. -/
theorem setIntegral_periodicBox_toPhys_mul_eq {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (u v : PerH) :
    ∫ x in periodicBox L₁ L₂ h, toPhys L₁ L₂ h hL₁ hL₂ hh 0 u x * toPhys L₁ L₂ h hL₁ hL₂ hh 0 v x =
      boxVol L₁ L₂ h * ⟪u, v⟫ := by
  have hu : MemLp (toPhys L₁ L₂ h hL₁ hL₂ hh 0 u) 2 (volume.restrict (periodicBox L₁ L₂ h)) :=
    (memDomainHk_zero_iff_memLp (isOpen_periodicBox L₁ L₂ h)).mp
      (memPeriodicDomainHk_toPhys hL₁ hL₂ hh 0 u).1
  have hv : MemLp (toPhys L₁ L₂ h hL₁ hL₂ hh 0 v) 2 (volume.restrict (periodicBox L₁ L₂ h)) :=
    (memDomainHk_zero_iff_memLp (isOpen_periodicBox L₁ L₂ h)).mp
      (memPeriodicDomainHk_toPhys hL₁ hL₂ hh 0 v).1
  have hp := hasSum_inner_boxFourierCoeff hL₁ hL₂ hh hu hv
  simp_rw [boxFourierCoeff_toPhys, modeCoeff_zero] at hp
  have htsum := hp.tsum_eq
  rw [← inner_PerH] at htsum
  have hpos := boxVol_pos hL₁ hL₂ hh
  calc ∫ x in periodicBox L₁ L₂ h,
        toPhys L₁ L₂ h hL₁ hL₂ hh 0 u x * toPhys L₁ L₂ h hL₁ hL₂ hh 0 v x
    _ = boxVol L₁ L₂ h * ((boxVol L₁ L₂ h)⁻¹ *
          ∫ x in periodicBox L₁ L₂ h,
            toPhys L₁ L₂ h hL₁ hL₂ hh 0 u x * toPhys L₁ L₂ h hL₁ hL₂ hh 0 v x) := by
        field_simp [hpos.ne']
    _ = boxVol L₁ L₂ h * ⟪u, v⟫ := by rw [← htsum]

end ConverseConstructors

end TauCeti.PDE
