/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.DyadicBesselCapacity.BesselKernelUpper
public import PaperLib.Analysis.NonlinearPotentialPDE.DyadicBesselCapacity.FiniteTreePotential

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Finite-Tree Equilibrium Measures and Hansson's Capacitary Inequality

This module establishes the finite-tree dyadic equilibrium measure construction and Hansson's
strong-type capacitary inequality for `finiteDyadicRieszFn` on `EuclideanSpace ℝ (Fin N)`:

1. **Finite-tree equilibrium measure** (`TauCeti.PDE.exists_finiteDyadicEquilibriumMeasure`):
   for `0 < p < N`, `1 < s`, `1 < s'` with `1 / s + 1 / s' = 1`, `0 < R₀`, any shifted dyadic grid
   `e`, scale `k₀` with `2 ^ k₀ ≤ R₀`, depth `M`, and nonempty finite collection `A` of leaf cubes
   at scale `k₀ - M`, there exists a finite discrete measure `μ_A` supported on `⋃ j ∈ A, Q_j` with
   `1 ≤ finiteDyadicDualPotential e p s' k₀ M μ_A` on `⋃ j ∈ A, Q_j`, global Maria bound
   `2 ^ p / (2 ^ p - 1)`, and `besselCapacity p s (⋃ j ∈ A, Q_j) ≤ C_bes ^ s * μ_A Set.univ`.
2. **Hansson's strong-type capacitary inequality** (`TauCeti.PDE.hansson_finiteDyadicRiesz_le`):
   `∑ k ∈ [k_min, k_max], (2 ^ k) ^ s * cap {x ∈ K | 2 ^ k < T_M g x} ≤ C * ∫⁻ g ^ s`.
3. **Active non-vacuity witness** (`TauCeti.PDE.finiteDyadicEquilibrium_witness_fin3`):
   exhibits a concrete equilibrium measure on the unit leaf cube in `EuclideanSpace ℝ (Fin 3)`.

## Main declarations

* `TauCeti.PDE.exists_finiteDyadicEquilibriumMeasure`: variational finite-tree equilibrium measure.
* `TauCeti.PDE.hansson_finiteDyadicRiesz_le`: Hansson's strong-type capacitary inequality.
* `TauCeti.PDE.finiteDyadicEquilibrium_witness_fin3`: active witness on `EuclideanSpace ℝ (Fin 3)`.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace TauCeti.PDE

/-! ### 1. Finite-Tree Variational Equilibrium Measure -/

section EquilibriumMeasure

private def leafCenter {N : ℕ} (e : Fin N → Fin 3) (k : ℤ) (m : Fin N → ℤ) :
    EuclideanSpace ℝ (Fin N) :=
  (MeasurableEquiv.toLp 2 (Fin N → ℝ))
    fun i ↦ ((m i : ℝ) + shiftFrac (e i) k + 1 / 2) * (2 : ℝ) ^ k

private lemma leafCenter_mem {N : ℕ} (e : Fin N → Fin 3) (k : ℤ) (m : Fin N → ℤ) :
    leafCenter e k m ∈ shiftedDyadicCube e k m := by
  rw [mem_shiftedDyadicCube_iff_Ico]; intro i
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
  simp only [leafCenter, MeasurableEquiv.coe_toLp]
  constructor <;> nlinarith

private lemma hasDerivWithinAt_convex_rpow {a b s' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs' : 1 < s') :
    HasDerivWithinAt (fun t : ℝ ↦ ((1 - t) * a + t * b) ^ s')
      (s' * a ^ (s' - 1) * (b - a)) (Ici 0) 0 := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hcongr : EqOn (fun t : ℝ ↦ ((1 - t) * 0 + t * b) ^ s')
        (fun t : ℝ ↦ b ^ s' * t ^ s') (Ici 0) := fun t ht ↦ by
      simp only [mul_zero, zero_add]; rw [Real.mul_rpow ht hb, mul_comm]
    have hd : HasDerivWithinAt (fun t : ℝ ↦ b ^ s' * t ^ s')
        (b ^ s' * (s' * (0 : ℝ) ^ (s' - 1))) (Ici 0) 0 :=
      ((Real.hasDerivAt_rpow_const (Or.inr hs'.le)).const_mul (b ^ s')).hasDerivWithinAt
    have hd0 : b ^ s' * (s' * (0 : ℝ) ^ (s' - 1)) = s' * (0 : ℝ) ^ (s' - 1) * (b - 0) := by
      simp [Real.zero_rpow (sub_pos.mpr hs').ne']
    exact (hd.congr hcongr (by simp [Real.zero_rpow (zero_lt_one.trans hs').ne'])).congr_deriv hd0
  · have hlin : HasDerivAt (fun t : ℝ ↦ (1 - t) * a + t * b) (b - a) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t) * a) ((0 - 1) * a) 0 :=
        ((hasDerivAt_const (0 : ℝ) 1).fun_sub (hasDerivAt_id 0)).mul_const a
      exact (h1.fun_add ((hasDerivAt_id (0 : ℝ)).mul_const b)).congr_deriv (by ring)
    have hpow := (Real.hasDerivAt_rpow_const (x := (1 - (0 : ℝ)) * a + 0 * b) (p := s')
      (Or.inl (by linarith))).comp 0 hlin
    rw [sub_zero, one_mul, zero_mul, add_zero] at hpow
    exact hpow.hasDerivWithinAt

private lemma derivWithin_nonneg_of_isMinOn_Icc {g : ℝ → ℝ} {d : ℝ}
    (hd : HasDerivWithinAt g d (Ici 0) 0) (hmin : ∀ t ∈ Icc (0 : ℝ) 1, g 0 ≤ g t) : 0 ≤ d := by
  have hslope := (hasDerivWithinAt_iff_tendsto_slope.mp hd).mono_left
    (nhdsWithin_mono 0 fun _ ht ↦ ⟨(Set.mem_Ioi.mp ht).le, (Set.mem_Ioi.mp ht).ne'⟩)
  refine ge_of_tendsto hslope ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  rw [slope_def_field, sub_zero]
  exact div_nonneg (sub_nonneg.mpr (hmin t ⟨ht.1.le, ht.2.le⟩)) ht.1.le

private lemma rpow_sub_one_mul_self_eq {a s' : ℝ} (ha : 0 ≤ a) (hs' : 1 < s') :
    a * a ^ (s' - 1) = a ^ s' := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp [Real.zero_rpow (zero_lt_one.trans hs').ne', Real.zero_rpow (sub_pos.mpr hs').ne']
  · nth_rw 1 [← Real.rpow_one a]; rw [← Real.rpow_add ha_pos, add_sub_cancel]

private lemma sum_dirac_compl_eq_zero {N : ℕ} {A : Finset (Fin N → ℤ)}
    (pt : A → EuclideanSpace ℝ (Fin N)) (w : A → ℝ) (S : Set (EuclideanSpace ℝ (Fin N)))
    (hS : MeasurableSet S) (hpt : ∀ j : A, w j ≠ 0 → pt j ∈ S) (c : ℝ≥0∞) :
    (c • Measure.sum fun j : A ↦ ENNReal.ofReal (w j) • Measure.dirac (pt j)) Sᶜ = 0 := by
  rw [smul_apply, smul_eq_mul, Measure.sum_apply_of_countable, tsum_fintype]
  suffices h : ∑ j : A, (ENNReal.ofReal (w j) • Measure.dirac (pt j)) Sᶜ = 0 by rw [h, mul_zero]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [smul_apply, smul_eq_mul]
  by_cases hj : w j = 0
  · simp [hj]
  · rw [Measure.dirac_apply' _ hS.compl, Set.indicator_of_notMem (by simp [hpt j hj]), mul_zero]

private lemma finiteDyadicRiesz_eq_zero_of_outside {N : ℕ} (e : Fin N → Fin 3) (p : ℝ)
    (k₀ : ℤ) (M : ℕ) {ν : Measure (EuclideanSpace ℝ (Fin N))} {T : Finset (Fin N → ℤ)}
    (hsupp : ν (⋃ m ∈ T, shiftedDyadicCube e k₀ m)ᶜ = 0)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∉ ⋃ m ∈ T, shiftedDyadicCube e k₀ m) :
    finiteDyadicRiesz e p k₀ M ν x = 0 := by
  rw [finiteDyadicRiesz_def]; refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hsub := shiftedDyadicCube_subset_of_le (Finset.mem_Icc.mp hk).2
    (mem_shiftedDyadicCube_self e k x)
  have hdisj : shiftedDyadicCube e k₀ (shiftedDyadicIndex e k₀ x) ⊆
      (⋃ m ∈ T, shiftedDyadicCube e k₀ m)ᶜ := fun y hy hyU ↦ by
    obtain ⟨m, hmT, hym⟩ := Set.mem_iUnion₂.mp hyU
    have hidx := (mem_shiftedDyadicCube.mp hy).symm.trans (mem_shiftedDyadicCube.mp hym)
    exact hx (Set.mem_iUnion₂.mpr ⟨m, hmT, hidx ▸ mem_shiftedDyadicCube_self e k₀ x⟩)
  rw [le_antisymm ((measure_mono (hsub.trans hdisj)).trans hsupp.le) zero_le, mul_zero]

private lemma finiteDyadicRiesz_sum_dirac_toReal {N : ℕ} (e : Fin N → Fin 3) (p : ℝ) (k₀ : ℤ)
    (M : ℕ) {A : Finset (Fin N → ℤ)} (w : A → ℝ) (hw : ∀ j, 0 ≤ w j)
    (x : EuclideanSpace ℝ (Fin N)) :
    let k_leaf : ℤ := k₀ - (M : ℤ)
    let σ : Measure (EuclideanSpace ℝ (Fin N)) :=
      Measure.sum fun j : A ↦ ENNReal.ofReal (w j) • Measure.dirac (leafCenter e k_leaf j.1)
    let K : EuclideanSpace ℝ (Fin N) → A → ℝ := fun z j ↦
      ∑ k ∈ Finset.Icc k_leaf k₀,
        (shiftedDyadicCube e k (shiftedDyadicIndex e k z)).indicator
          (fun _ ↦ ((2 : ℝ) ^ k) ^ (p - (N : ℝ))) (leafCenter e k_leaf j.1)
    finiteDyadicRiesz e p k₀ M σ x = ENNReal.ofReal (∑ j : A, K x j * w j) := by
  intro k_leaf σ K; rw [finiteDyadicRiesz_def]
  have hterm : ∀ k ∈ Finset.Icc k_leaf k₀,
      ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) *
          σ (shiftedDyadicCube e k (shiftedDyadicIndex e k x)) =
        ENNReal.ofReal (∑ j : A, (shiftedDyadicCube e k (shiftedDyadicIndex e k x)).indicator
          (fun _ ↦ ((2 : ℝ) ^ k) ^ (p - (N : ℝ))) (leafCenter e k_leaf j.1) * w j) := by
    intro k _
    set Q := shiftedDyadicCube e k (shiftedDyadicIndex e k x)
    have hσ_app : σ Q = ∑ j : A, ENNReal.ofReal (Q.indicator (fun _ ↦ w j)
        (leafCenter e k_leaf j.1)) := by
      simp only [σ, Measure.sum_apply_of_countable, tsum_fintype, smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Measure.dirac_apply' _ (measurableSet_shiftedDyadicCube e k _)]
      by_cases hm : leafCenter e k_leaf j.1 ∈ Q
      · rw [Set.indicator_of_mem hm, Pi.one_apply, mul_one, Set.indicator_of_mem hm]
      · rw [Set.indicator_of_notMem hm, mul_zero, Set.indicator_of_notMem hm, ENNReal.ofReal_zero]
    rw [hσ_app, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h2k : 0 ≤ ((2 : ℝ) ^ k) ^ (p - (N : ℝ)) :=
        Real.rpow_nonneg (zpow_nonneg zero_le_two k) _
      by_cases hm : leafCenter e k_leaf j.1 ∈ Q
      · simp [hm, ← ENNReal.ofReal_mul h2k]
      · simp [hm]
    · exact fun j _ ↦ mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ by positivity) _) (hw j)
  rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg]
  · congr 1; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ by simp [K, Finset.sum_mul]
  · exact fun k _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ by positivity) _) (hw j)

private lemma finiteDyadicDualPotential_sum_dirac_eval {N : ℕ} (e : Fin N → Fin 3) {p s' : ℝ}
    (hs' : 1 < s') (k₀ : ℤ) (M : ℕ) {A : Finset (Fin N → ℤ)} (w : A → ℝ) (hw : ∀ j, 0 ≤ w j)
    {L_A : Finset (Fin N → ℤ)}
    (hcov : (⋃ j ∈ A, shiftedDyadicCube e k₀ (shiftedDyadicIndex e k₀
      (leafCenter e (k₀ - (M : ℤ)) j))) ⊆ ⋃ i ∈ L_A, shiftedDyadicCube e (k₀ - (M : ℤ)) i)
    (j₀ : A) :
    let k_leaf : ℤ := k₀ - (M : ℤ)
    let vol_leaf : ℝ := ((2 : ℝ) ^ k_leaf) ^ N
    let σ : Measure (EuclideanSpace ℝ (Fin N)) :=
      Measure.sum fun j : A ↦ ENNReal.ofReal (w j) • Measure.dirac (leafCenter e k_leaf j.1)
    let K : (Fin N → ℤ) → A → ℝ := fun i j ↦
      ∑ k ∈ Finset.Icc k_leaf k₀,
        (shiftedDyadicCube e k (shiftedDyadicIndex e k (leafCenter e k_leaf i))).indicator
          (fun _ ↦ ((2 : ℝ) ^ k) ^ (p - (N : ℝ))) (leafCenter e k_leaf j.1)
    let u : (Fin N → ℤ) → ℝ := fun i ↦ ∑ r : A, K i r * w r
    finiteDyadicDualPotential e p s' k₀ M σ (leafCenter e k_leaf j₀.1) =
      ENNReal.ofReal (∑ i ∈ L_A, vol_leaf * K i j₀ * u i ^ (s' - 1)) := by
  intro k_leaf vol_leaf σ K u
  have hs1 : 0 ≤ s' - 1 := (sub_pos.mpr hs').le
  have hu_nn : ∀ i, 0 ≤ u i := fun i ↦ Finset.sum_nonneg fun r _ ↦
    mul_nonneg (Finset.sum_nonneg fun k _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) _) (hw r)
  have hV : ∀ y : EuclideanSpace ℝ (Fin N),
      finiteDyadicRiesz e p k₀ M σ y ^ (s' - 1) = ∑ i ∈ L_A,
        (shiftedDyadicCube e k_leaf i).indicator (fun _ ↦ ENNReal.ofReal (u i ^ (s' - 1))) y := by
    intro y
    by_cases hyU : y ∈ ⋃ i ∈ L_A, shiftedDyadicCube e k_leaf i
    · obtain ⟨i₀, hi₀L, hyi₀⟩ := Set.mem_iUnion₂.mp hyU
      rw [finiteDyadicRiesz_eq_of_mem_leaf (p := p) (k₀ := k₀) (M := M) σ hyi₀
          (leafCenter_mem e k_leaf i₀), finiteDyadicRiesz_sum_dirac_toReal e p k₀ M w hw]
      have hu_eq : ∑ j : A, (∑ k ∈ Finset.Icc k_leaf k₀,
          (shiftedDyadicCube e k (shiftedDyadicIndex e k (leafCenter e k_leaf i₀))).indicator
            (fun _ ↦ ((2 : ℝ) ^ k) ^ (p - (N : ℝ))) (leafCenter e k_leaf j.1)) * w j = u i₀ := rfl
      rw [hu_eq, ENNReal.ofReal_rpow_of_nonneg (hu_nn i₀) hs1]
      rw [Finset.sum_eq_single_of_mem i₀ hi₀L (fun i _ hi ↦ Set.indicator_of_notMem (fun hyi ↦
        hi ((mem_shiftedDyadicCube.mp hyi).symm.trans (mem_shiftedDyadicCube.mp hyi₀))) _),
        Set.indicator_of_mem hyi₀]
    · let T_top := A.image fun j ↦ shiftedDyadicIndex e k₀ (leafCenter e k_leaf j)
      have hT_eq : (⋃ m ∈ T_top, shiftedDyadicCube e k₀ m) =
          ⋃ j ∈ A, shiftedDyadicCube e k₀ (shiftedDyadicIndex e k₀ (leafCenter e k_leaf j)) := by
        ext z; simp [T_top]
      have hsupp : σ (⋃ m ∈ T_top, shiftedDyadicCube e k₀ m)ᶜ = 0 := by
        have h := sum_dirac_compl_eq_zero (fun j : A ↦ leafCenter e k_leaf j.1) w
          (⋃ m ∈ T_top, shiftedDyadicCube e k₀ m)
          (Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_shiftedDyadicCube _ _ _)
          (fun j _ ↦ Set.mem_iUnion₂.mpr ⟨_, Finset.mem_image_of_mem _ j.2,
            mem_shiftedDyadicCube_self e k₀ _⟩) 1
        rwa [one_smul] at h
      rw [finiteDyadicRiesz_eq_zero_of_outside e p k₀ M hsupp (fun h ↦ hyU (hcov (hT_eq ▸ h))),
        ENNReal.zero_rpow_of_pos (sub_pos.mpr hs')]
      exact (Finset.sum_eq_zero fun i hi ↦
        Set.indicator_of_notMem (fun hyi ↦ hyU (Set.mem_iUnion₂.mpr ⟨i, hi, hyi⟩)) _).symm
  rw [finiteDyadicDualPotential_def, finiteDyadicRieszFn_def, finiteDyadicRiesz_def]
  have hterm : ∀ k ∈ Finset.Icc k_leaf k₀,
      ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) *
          (volume.withDensity fun y ↦ finiteDyadicRiesz e p k₀ M σ y ^ (s' - 1))
            (shiftedDyadicCube e k (shiftedDyadicIndex e k (leafCenter e k_leaf j₀.1))) =
        ENNReal.ofReal (∑ i ∈ L_A, vol_leaf *
          ((shiftedDyadicCube e k (shiftedDyadicIndex e k (leafCenter e k_leaf i))).indicator
            (fun _ ↦ ((2 : ℝ) ^ k) ^ (p - (N : ℝ))) (leafCenter e k_leaf j₀.1)) *
          u i ^ (s' - 1)) := by
    intro k hk
    set Qk := shiftedDyadicCube e k (shiftedDyadicIndex e k (leafCenter e k_leaf j₀.1))
    rw [withDensity_apply _ (measurableSet_shiftedDyadicCube e k _)]
    have hwd : ∫⁻ y in Qk, finiteDyadicRiesz e p k₀ M σ y ^ (s' - 1) ∂volume =
        ∑ i ∈ L_A, ENNReal.ofReal ((shiftedDyadicCube e k
          (shiftedDyadicIndex e k (leafCenter e k_leaf i))).indicator
            (fun _ ↦ vol_leaf * u i ^ (s' - 1)) (leafCenter e k_leaf j₀.1)) := by
      simp_rw [hV]
      rw [lintegral_finsetSum _ fun i _ ↦ measurable_const.indicator
        (measurableSet_shiftedDyadicCube e k_leaf i)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [setLIntegral_indicator (measurableSet_shiftedDyadicCube e k_leaf i), setLIntegral_const]
      by_cases hmem : leafCenter e k_leaf j₀.1 ∈
          shiftedDyadicCube e k (shiftedDyadicIndex e k (leafCenter e k_leaf i))
      · have hsub := shiftedDyadicCube_subset_of_le (Finset.mem_Icc.mp hk).1
          (leafCenter_mem e k_leaf i)
        rw [(mem_shiftedDyadicCube.mp hmem).symm] at hsub
        rw [Set.inter_eq_left.mpr hsub, volume_shiftedDyadicCube, Set.indicator_of_mem hmem,
          ENNReal.ofReal_mul (by dsimp only [vol_leaf]; positivity), mul_comm]
      · have hdisj : Disjoint (shiftedDyadicCube e k_leaf i) Qk :=
          (shiftedDyadicCube_subset_or_disjoint (Finset.mem_Icc.mp hk).1 i
            (shiftedDyadicIndex e k (leafCenter e k_leaf j₀.1))).resolve_left fun hsub ↦
            hmem <| by
              rw [mem_shiftedDyadicCube,
                mem_shiftedDyadicCube.mp (hsub (leafCenter_mem e k_leaf i))]
        rw [hdisj.inter_eq, measure_empty, mul_zero, Set.indicator_of_notMem hmem,
          ENNReal.ofReal_zero]
    rw [hwd, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h2k : 0 ≤ ((2 : ℝ) ^ k) ^ (p - (N : ℝ)) :=
        Real.rpow_nonneg (zpow_nonneg zero_le_two k) _
      by_cases hmem : leafCenter e k_leaf j₀.1 ∈
          shiftedDyadicCube e k (shiftedDyadicIndex e k (leafCenter e k_leaf i))
      · simp only [Set.indicator_of_mem hmem, ← ENNReal.ofReal_mul h2k]; ring_nf
      · simp [hmem]
    · exact fun i _ ↦ mul_nonneg (mul_nonneg (by dsimp only [vol_leaf]; positivity)
        (Set.indicator_nonneg (fun _ _ ↦ by positivity) _)) (Real.rpow_nonneg (hu_nn i) _)
  rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg]
  · congr 1; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [K, Finset.mul_sum, Finset.sum_mul]
  · exact fun _ _ ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg
      (mul_nonneg (by dsimp only [vol_leaf]; positivity)
        (Set.indicator_nonneg (fun _ _ ↦ by positivity) _)) (Real.rpow_nonneg (hu_nn i) _)

private lemma besselCapacity_le_of_dualPotential_ge_one {N : ℕ}
    {p s s' R₀ C_bes : ℝ} (hp : 0 < p) (hs : 1 < s) (hs' : 1 < s')
    (hconj : 1 / s + 1 / s' = 1) (hC_bes_pos : 0 < C_bes)
    (hC_bes : ∀ (e : Fin N → Fin 3) (k₀ : ℤ), (2 : ℝ) ^ k₀ ≤ R₀ →
      ∀ (M : ℕ) {g : EuclideanSpace ℝ (Fin N) → ℝ≥0∞}, Measurable g →
        ∀ x, finiteDyadicRieszFn e p k₀ M g x ≤
          ENNReal.ofReal C_bes * ∫⁻ y, ENNReal.ofReal (TauCeti.besselKernel p (x - y)) * g y)
    (e : Fin N → Fin 3) (k₀ : ℤ) (hk₀ : (2 : ℝ) ^ k₀ ≤ R₀) (M : ℕ)
    {μ : Measure (EuclideanSpace ℝ (Fin N))} {F : Set (EuclideanSpace ℝ (Fin N))}
    (hμ_supp : μ Fᶜ = 0) (hF_bdd : Bornology.IsBounded F) (hμ_fin : μ Set.univ < ⊤)
    (hge : ∀ x ∈ F, 1 ≤ finiteDyadicDualPotential e p s' k₀ M μ x)
    (hle : ∀ᵐ x ∂μ, finiteDyadicDualPotential e p s' k₀ M μ x ≤ 1) :
    besselCapacity p s F ≤ ENNReal.ofReal (C_bes ^ s) * μ Set.univ := by
  have hs'1 : 0 < s' - 1 := sub_pos.mpr hs'
  have hs_s' : (s' - 1) * s = s' := by
    have hs0 := zero_lt_one.trans hs; have hs'0 := zero_lt_one.trans hs'
    field_simp [hs0.ne', hs'0.ne'] at hconj; linarith
  let h_A : EuclideanSpace ℝ (Fin N) → ℝ :=
    fun x ↦ C_bes * (finiteDyadicRiesz e p k₀ M μ x).toReal ^ (s' - 1)
  let B₀ : ℝ≥0∞ := (∑ k ∈ Finset.Icc (k₀ - (M : ℤ)) k₀,
    ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ)))) * μ Set.univ
  have hB₀_lt : B₀ < ⊤ := ENNReal.mul_lt_top
    (ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top) hμ_fin
  have hRiesz_le : ∀ x, finiteDyadicRiesz e p k₀ M μ x ≤ B₀ := fun x ↦ by
    dsimp only [B₀]; rw [finiteDyadicRiesz_def, Finset.sum_mul]
    exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (measure_mono (Set.subset_univ _))
      zero_le
  have hh_meas : Measurable h_A :=
    measurable_const.mul ((measurable_finiteDyadicRiesz e p k₀ M μ).ennreal_toReal.pow_const _)
  have hh_nn : ∀ y, 0 ≤ h_A y :=
    fun y ↦ mul_nonneg hC_bes_pos.le (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  have hh_bdd : ∃ M_bd : ℝ, ∀ y, h_A y ≤ M_bd :=
    ⟨C_bes * B₀.toReal ^ (s' - 1), fun y ↦ mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow ENNReal.toReal_nonneg
        (ENNReal.toReal_mono hB₀_lt.ne (hRiesz_le y)) hs'1.le) hC_bes_pos.le⟩
  have hofReal_h : ∀ y, ENNReal.ofReal (h_A y) =
      ENNReal.ofReal C_bes * finiteDyadicRiesz e p k₀ M μ y ^ (s' - 1) := fun y ↦ by
    dsimp only [h_A]; rw [ENNReal.ofReal_mul hC_bes_pos.le,
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hs'1.le,
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top hB₀_lt.ne (hRiesz_le y))]
  have hge_F : ∀ x ∈ F, 1 ≤ ∫ y, TauCeti.besselKernel p (x - y) * h_A y := fun x hx ↦ by
    have hconv := hC_bes e k₀ hk₀ M ((measurable_finiteDyadicRiesz e p k₀ M μ).pow_const (s' - 1)) x
    rw [← finiteDyadicDualPotential_def] at hconv
    have hlint_eq : ENNReal.ofReal C_bes * ∫⁻ y, ENNReal.ofReal (TauCeti.besselKernel p (x - y)) *
        finiteDyadicRiesz e p k₀ M μ y ^ (s' - 1) ∂volume =
        ∫⁻ y, ENNReal.ofReal (TauCeti.besselKernel p (x - y) * h_A y) ∂volume := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_congr fun y ↦ by
        rw [ENNReal.ofReal_mul (TauCeti.besselKernel_nonneg hp _), hofReal_h y]; ring
    have hlint_ge1 : 1 ≤ ∫⁻ y, ENNReal.ofReal (TauCeti.besselKernel p (x - y) * h_A y) ∂volume :=
      (hge x hx).trans (hconv.trans_eq hlint_eq)
    obtain ⟨M_bd, hM_bd⟩ := hh_bdd
    have hint_xy : Integrable (fun y ↦ TauCeti.besselKernel p (x - y) * h_A y) volume := by
      have hK_int := TauCeti.integrable_besselKernel (E := EuclideanSpace ℝ (Fin N)) hp
      refine ((hK_int.comp_sub_left x).norm.const_mul (max M_bd 0)).mono'
        ((hK_int.aestronglyMeasurable.comp_quasiMeasurePreserving
          (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving).mul
          hh_meas.aestronglyMeasurable) (.of_forall fun y ↦ ?_)
      rw [norm_mul, Real.norm_of_nonneg (hh_nn y), mul_comm (max M_bd 0)]
      exact mul_le_mul_of_nonneg_left ((hM_bd y).trans (le_max_left _ _)) (norm_nonneg _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_xy (ae_of_all _ fun y ↦
        mul_nonneg (TauCeti.besselKernel_nonneg hp _) (hh_nn y)), ← ENNReal.ofReal_one] at hlint_ge1
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun y ↦
      mul_nonneg (TauCeti.besselKernel_nonneg hp _) (hh_nn y))).mp hlint_ge1
  have hcap := besselCapacity_le_of_convolution_besselKernel hp hs.le hh_meas hh_nn hh_bdd
    ((hasCompactSupport_finiteDyadicRiesz_toReal e p k₀ M hμ_supp hF_bdd hs'1).comp_left
      (mul_zero C_bes)) hge_F
  have hlint_h : ∫⁻ y, ENNReal.ofReal (h_A y) ^ s ∂volume =
      ENNReal.ofReal (C_bes ^ s) * ∫⁻ y, finiteDyadicRiesz e p k₀ M μ y ^ s' ∂volume := by
    have hfn : (fun y ↦ ENNReal.ofReal (h_A y) ^ s) =
        fun y ↦ ENNReal.ofReal (C_bes ^ s) * finiteDyadicRiesz e p k₀ M μ y ^ s' := by
      ext y; rw [hofReal_h y, ENNReal.mul_rpow_of_nonneg _ _ (zero_lt_one.trans hs).le,
        ENNReal.ofReal_rpow_of_nonneg hC_bes_pos.le (zero_lt_one.trans hs).le,
        ← ENNReal.rpow_mul, hs_s']
    rw [hfn, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hlint_riesz : ∫⁻ y, finiteDyadicRiesz e p k₀ M μ y ^ s' ∂volume ≤ μ Set.univ := by
    have hsplit : (fun y ↦ finiteDyadicRiesz e p k₀ M μ y ^ s') =
        fun y ↦ finiteDyadicRiesz e p k₀ M μ y ^ (s' - 1) * finiteDyadicRiesz e p k₀ M μ y := by
      ext y
      calc finiteDyadicRiesz e p k₀ M μ y ^ s'
          = finiteDyadicRiesz e p k₀ M μ y ^ ((s' - 1) + 1) := by ring_nf
        _ = finiteDyadicRiesz e p k₀ M μ y ^ (s' - 1) * finiteDyadicRiesz e p k₀ M μ y ^ 1 :=
            ENNReal.rpow_add_of_nonneg _ _ hs'1.le zero_le_one
        _ = _ := by rw [ENNReal.rpow_one]
    rw [hsplit, ← lintegral_finiteDyadicRieszFn_eq e p k₀ M μ
      ((measurable_finiteDyadicRiesz e p k₀ M μ).pow_const (s' - 1))]
    simp only [← finiteDyadicDualPotential_def]
    exact (lintegral_mono_ae hle).trans_eq lintegral_one
  exact hcap.trans (by rw [hlint_h]; exact mul_le_mul_of_nonneg_left hlint_riesz zero_le)

/-- **Finite-tree equilibrium measure** (`exists_finiteDyadicEquilibriumMeasure`): for
`0 < p < N`, `1 < s`, `1 < s'` with `1 / s + 1 / s' = 1`, `0 < R₀`, any shifted dyadic grid `e`,
scale `k₀` (`2 ^ k₀ ≤ R₀`), tree depth `M`, and nonempty finite set of leaf-cube indices `A`, there
exists a finite measure `μ_A` supported on `⋃ j ∈ A, Q_j` whose dual potential is `≥ 1` on
`⋃ j ∈ A, Q_j`, bounded everywhere by `2 ^ p / (2 ^ p - 1)`, and satisfies
`besselCapacity p s (⋃ j ∈ A, Q_j) ≤ C_bes ^ s * μ_A Set.univ`. -/
theorem exists_finiteDyadicEquilibriumMeasure {N : ℕ} [NeZero N] {p s s' R₀ : ℝ}
    (hp : 0 < p) (hpN : p < (N : ℝ)) (hs : 1 < s) (hs' : 1 < s')
    (hconj : 1 / s + 1 / s' = 1) (hR₀ : 0 < R₀) :
    ∃ C_bes : ℝ, 0 < C_bes ∧ ∀ (e : Fin N → Fin 3) (k₀ : ℤ), (2 : ℝ) ^ k₀ ≤ R₀ →
      ∀ (M : ℕ) (A : Finset (Fin N → ℤ)), A.Nonempty →
        ∃ μ_A : Measure (EuclideanSpace ℝ (Fin N)),
          μ_A (⋃ j ∈ A, shiftedDyadicCube e (k₀ - (M : ℤ)) j)ᶜ = 0 ∧
          μ_A Set.univ < ⊤ ∧
          (∀ j ∈ A, ∀ x ∈ shiftedDyadicCube e (k₀ - (M : ℤ)) j,
            1 ≤ finiteDyadicDualPotential e p s' k₀ M μ_A x) ∧
          (∀ x, finiteDyadicDualPotential e p s' k₀ M μ_A x ≤
            ENNReal.ofReal ((2 : ℝ) ^ p / ((2 : ℝ) ^ p - 1))) ∧
          besselCapacity p s (⋃ j ∈ A, shiftedDyadicCube e (k₀ - (M : ℤ)) j) ≤
            ENNReal.ofReal (C_bes ^ s) * μ_A Set.univ := by
  classical
  obtain ⟨C_bes, hC_bes_pos, hC_bes⟩ :=
    finiteDyadicRieszFn_le_besselKernel_convolution (N := N) hp hpN hR₀
  refine ⟨C_bes, hC_bes_pos, fun e k₀ hk₀ M A hA ↦ ?_⟩
  let k_leaf : ℤ := k₀ - (M : ℤ)
  let vol_leaf : ℝ := ((2 : ℝ) ^ k_leaf) ^ N
  have hvol_pos : 0 < vol_leaf := pow_pos (zpow_pos two_pos k_leaf) N
  let pt : (Fin N → ℤ) → EuclideanSpace ℝ (Fin N) := leafCenter e k_leaf
  let T_A : Finset (Fin N → ℤ) := A.image fun j ↦ shiftedDyadicIndex e k₀ (pt j)
  have hU_bdd : Bornology.IsBounded (⋃ m ∈ T_A, shiftedDyadicCube e k₀ m) :=
    (Bornology.isBounded_biUnion T_A.finite_toSet).2 fun m _ ↦
      let ⟨_, hy⟩ := shiftedDyadicCube_nonempty e k₀ m
      Metric.isBounded_closedBall.subset (shiftedDyadicCube_subset_closedBall hy)
  obtain ⟨L_A, hL_A⟩ := exists_finset_topCubes_cover e k_leaf hU_bdd
  have hcov : (⋃ j ∈ A, shiftedDyadicCube e k₀ (shiftedDyadicIndex e k₀ (pt j))) ⊆
      ⋃ i ∈ L_A, shiftedDyadicCube e k_leaf i := fun _ hx ↦
    let ⟨_, hjA, hxj⟩ := Set.mem_iUnion₂.mp hx
    hL_A (Set.mem_iUnion₂.mpr ⟨_, Finset.mem_image_of_mem _ hjA, hxj⟩)
  let K : (Fin N → ℤ) → A → ℝ := fun i j ↦
    ∑ k ∈ Finset.Icc k_leaf k₀,
      (shiftedDyadicCube e k (shiftedDyadicIndex e k (pt i))).indicator
        (fun _ ↦ ((2 : ℝ) ^ k) ^ (p - (N : ℝ))) (pt j.1)
  have hK_nn : ∀ i j, 0 ≤ K i j := fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) _
  have hK_diag : ∀ j : A, ((2 : ℝ) ^ k_leaf) ^ (p - (N : ℝ)) ≤ K j.1 j := fun j ↦ by
    have hk_mem : k_leaf ∈ Finset.Icc k_leaf k₀ := Finset.mem_Icc.mpr ⟨le_rfl, by simp [k_leaf]⟩
    have hdiag : ((2 : ℝ) ^ k_leaf) ^ (p - (N : ℝ)) =
        (shiftedDyadicCube e k_leaf (shiftedDyadicIndex e k_leaf (pt j.1))).indicator
          (fun _ ↦ ((2 : ℝ) ^ k_leaf) ^ (p - (N : ℝ))) (pt j.1) :=
      (Set.indicator_of_mem (mem_shiftedDyadicCube_self e k_leaf (pt j.1))
        (fun _ ↦ ((2 : ℝ) ^ k_leaf) ^ (p - (N : ℝ)))).symm
    rw [hdiag]
    exact Finset.single_le_sum (f := fun k ↦
      (shiftedDyadicCube e k (shiftedDyadicIndex e k (pt j.1))).indicator
        (fun _ ↦ ((2 : ℝ) ^ k) ^ (p - (N : ℝ))) (pt j.1))
      (fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) _) hk_mem
  have hU_mem_L : ∀ j : A, j.1 ∈ L_A := fun j ↦ by
    obtain ⟨i, hiL, hi_mem⟩ := Set.mem_iUnion₂.mp (hcov (Set.mem_iUnion₂.mpr
      ⟨j.1, j.2, mem_shiftedDyadicCube_self e k₀ (pt j.1)⟩))
    exact ((mem_shiftedDyadicCube.mp (leafCenter_mem e k_leaf j.1)).symm.trans
      (mem_shiftedDyadicCube.mp hi_mem)) ▸ hiL
  let u : (A → ℝ) → (Fin N → ℤ) → ℝ := fun w i ↦ ∑ r : A, K i r * w r
  let Φ : (A → ℝ) → ℝ := fun w ↦ ∑ i ∈ L_A, vol_leaf * (u w i) ^ s'
  let Δ : Set (A → ℝ) := {w | (∀ j, 0 ≤ w j) ∧ ∑ j : A, w j = 1}
  have hΔ_ne : Δ.Nonempty := by
    obtain ⟨j₀, hj₀⟩ := hA
    refine ⟨fun j ↦ if j = ⟨j₀, hj₀⟩ then 1 else 0, fun j ↦ ?_, by simp⟩
    dsimp only; split_ifs <;> norm_num
  have hΔ_compact : IsCompact Δ := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have h1 : IsClosed {w : A → ℝ | ∀ j, 0 ≤ w j} := by
        rw [Set.ofPred_forall]
        exact isClosed_iInter fun j ↦ isClosed_le continuous_const (continuous_apply j)
      exact h1.inter
        (isClosed_eq (continuous_finsetSum _ fun j _ ↦ continuous_apply j) continuous_const)
    · rw [Metric.isBounded_iff_subset_closedBall 0]; refine ⟨1, fun w hw ↦ ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro j; rw [Real.norm_of_nonneg (hw.1 j)]
      exact (Finset.single_le_sum (fun r _ ↦ hw.1 r) (Finset.mem_univ j)).trans_eq hw.2
  have hΦ_cont : Continuous Φ := continuous_finsetSum _ fun _ _ ↦ continuous_const.mul
    ((continuous_finsetSum _ fun r _ ↦ continuous_const.mul (continuous_apply r)).rpow_const
      fun _ ↦ Or.inr (zero_lt_one.trans hs').le)
  obtain ⟨w_opt, hw_opt_mem, hw_opt_min⟩ := hΔ_compact.exists_isMinOn hΔ_ne hΦ_cont.continuousOn
  have hw_nn : ∀ j, 0 ≤ w_opt j := hw_opt_mem.1
  have hw_sum : ∑ j : A, w_opt j = 1 := hw_opt_mem.2
  have hm_pos : 0 < Φ w_opt := by
    have hex : ∃ j₀ : A, 0 < w_opt j₀ := by
      by_contra hall; push Not at hall
      have hsum0 : ∑ j : A, w_opt j = 0 :=
        Finset.sum_eq_zero (s := (Finset.univ : Finset A)) fun j _ ↦ le_antisymm (hall j) (hw_nn j)
      linarith [hw_sum, hsum0]
    obtain ⟨j₀, hj₀⟩ := hex
    have hu_pos : 0 < u w_opt j₀.1 := lt_of_lt_of_le (mul_pos (by positivity) hj₀)
      ((mul_le_mul_of_nonneg_right (hK_diag j₀) hj₀.le).trans
        (Finset.single_le_sum (fun r _ ↦ mul_nonneg (hK_nn j₀.1 r) (hw_nn r)) (Finset.mem_univ j₀)))
    exact lt_of_lt_of_le (mul_pos hvol_pos (Real.rpow_pos_of_pos hu_pos s'))
      (Finset.single_le_sum (fun i _ ↦ mul_nonneg hvol_pos.le
        (Real.rpow_nonneg (Finset.sum_nonneg fun r _ ↦ mul_nonneg (hK_nn i r) (hw_nn r)) _))
        (hU_mem_L j₀))
  let V_real : A → ℝ := fun j ↦ ∑ i ∈ L_A, vol_leaf * K i j * (u w_opt i) ^ (s' - 1)
  have hV_ge : ∀ j : A, Φ w_opt ≤ V_real j := fun j ↦ by
    let g_dir : ℝ → ℝ := fun t ↦ Φ (fun r ↦ (1 - t) * w_opt r + t * (if r = j then 1 else 0))
    have hg_min : ∀ t ∈ Icc (0 : ℝ) 1, g_dir 0 ≤ g_dir t := fun t ht ↦ by
      have h0 : (fun r : A ↦ (1 - (0 : ℝ)) * w_opt r + 0 * (if r = j then 1 else 0)) = w_opt := by
        ext r; simp
      dsimp only [g_dir]; rw [h0]
      refine hw_opt_min ⟨fun r ↦ add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (hw_nn r))
        (mul_nonneg ht.1 (by split_ifs <;> norm_num)), ?_⟩
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hw_sum, mul_one,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
    have hg_deriv : HasDerivWithinAt g_dir (s' * (V_real j - Φ w_opt)) (Ici 0) 0 := by
      have hsum_d : HasDerivWithinAt
          (fun t : ℝ ↦ ∑ i ∈ L_A, vol_leaf * ((1 - t) * u w_opt i + t * K i j) ^ s')
          (∑ i ∈ L_A, vol_leaf * (s' * (u w_opt i) ^ (s' - 1) * (K i j - u w_opt i)))
          (Ici 0) 0 := by
        simpa only [Finset.sum_fn] using HasDerivWithinAt.sum (u := L_A) fun i _ ↦
          (hasDerivWithinAt_convex_rpow (Finset.sum_nonneg (s := (Finset.univ : Finset A)) fun r _ ↦
            mul_nonneg (hK_nn i r) (hw_nn r)) (hK_nn i j) hs').const_mul vol_leaf
      have hg_eq : g_dir = fun t : ℝ ↦ ∑ i ∈ L_A,
          vol_leaf * ((1 - t) * u w_opt i + t * K i j) ^ s' := by
        ext t; refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 2
        simp only [u, mul_add, Finset.sum_add_distrib, ← mul_assoc]
        congr 1
        · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
        · simp [mul_comm t]
      have hd_eq : (∑ i ∈ L_A, vol_leaf * (s' * (u w_opt i) ^ (s' - 1) * (K i j - u w_opt i))) =
          s' * (V_real j - Φ w_opt) := by
        rw [mul_sub]; simp only [V_real, Φ, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hself := rpow_sub_one_mul_self_eq
          (Finset.sum_nonneg (s := (Finset.univ : Finset A)) fun r _ ↦
            mul_nonneg (hK_nn i r) (hw_nn r)) hs'
        calc vol_leaf * (s' * (u w_opt i) ^ (s' - 1) * (K i j - u w_opt i))
            = s' * (vol_leaf * K i j * (u w_opt i) ^ (s' - 1)) -
                s' * (vol_leaf * (u w_opt i * (u w_opt i) ^ (s' - 1))) := by ring
          _ = s' * (vol_leaf * K i j * (u w_opt i) ^ (s' - 1)) -
                s' * (vol_leaf * (u w_opt i) ^ s') := by rw [hself]
      rw [hg_eq, ← hd_eq]; exact hsum_d
    linarith [(mul_nonneg_iff_of_pos_left (zero_lt_one.trans hs')).mp
      (derivWithin_nonneg_of_isMinOn_Icc hg_deriv hg_min)]
  have hsum_V : ∑ j : A, w_opt j * V_real j = Φ w_opt := by
    simp only [V_real, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcomm : (∑ j : A, w_opt j * (vol_leaf * K i j * (u w_opt i) ^ (s' - 1))) =
        vol_leaf * (u w_opt i) * (u w_opt i) ^ (s' - 1) := by
      simp only [u, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hcomm, mul_assoc vol_leaf, rpow_sub_one_mul_self_eq
      (Finset.sum_nonneg fun r _ ↦ mul_nonneg (hK_nn i r) (hw_nn r)) hs']
  have hV_eq : ∀ j : A, 0 < w_opt j → V_real j = Φ w_opt := fun j hj ↦ by
    have hdiff_sum : ∑ r : A, w_opt r * (V_real r - Φ w_opt) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, hsum_V, ← Finset.sum_mul, hw_sum, one_mul,
        sub_self]
    have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦
      mul_nonneg (hw_nn r) (sub_nonneg.mpr (hV_ge r))).mp hdiff_sum j (Finset.mem_univ j)
    rcases mul_eq_zero.mp hj0 with h0 | h0
    · exact absurd h0 hj.ne'
    · linarith
  let σ : Measure (EuclideanSpace ℝ (Fin N)) :=
    Measure.sum fun j : A ↦ ENNReal.ofReal (w_opt j) • Measure.dirac (pt j.1)
  let c_scale : ℝ := Φ w_opt ^ (-(s - 1))
  have hc_pos : 0 < c_scale := Real.rpow_pos_of_pos hm_pos _
  let μ_A : Measure (EuclideanSpace ℝ (Fin N)) := ENNReal.ofReal c_scale • σ
  have hss'_mul : (s - 1) * (s' - 1) = 1 := by
    have hs0 := zero_lt_one.trans hs; have hs'0 := zero_lt_one.trans hs'
    field_simp [hs0.ne', hs'0.ne'] at hconj; nlinarith
  have hscale_pow : ENNReal.ofReal c_scale ^ (s' - 1) = ENNReal.ofReal ((Φ w_opt)⁻¹) := by
    rw [ENNReal.ofReal_rpow_of_pos hc_pos]; congr 1
    dsimp only [c_scale]; rw [← Real.rpow_mul hm_pos.le, neg_mul, hss'_mul, Real.rpow_neg_one]
  have hμ_fin : μ_A Set.univ < ⊤ := by
    simp only [μ_A, σ, smul_apply, smul_eq_mul, Measure.sum_apply_of_countable, tsum_fintype,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_of_mem (Set.mem_univ _),
      Pi.one_apply, mul_one, ← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hw_nn j), hw_sum,
      ENNReal.ofReal_one, ENNReal.ofReal_lt_top]
  have hμ_suppF : μ_A (⋃ j ∈ A, shiftedDyadicCube e k_leaf j)ᶜ = 0 :=
    sum_dirac_compl_eq_zero (fun j : A ↦ pt j.1) w_opt _
      (Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_shiftedDyadicCube _ _ _)
      (fun j _ ↦ Set.mem_iUnion₂.mpr ⟨j.1, j.2, leafCenter_mem e k_leaf j.1⟩) _
  have hge_F : ∀ j ∈ A, ∀ x ∈ shiftedDyadicCube e k_leaf j,
      1 ≤ finiteDyadicDualPotential e p s' k₀ M μ_A x := fun j hjA x hx ↦ by
    have hV_pt :=
      finiteDyadicDualPotential_sum_dirac_eval (p := p) e hs' k₀ M w_opt hw_nn hcov ⟨j, hjA⟩
    rw [finiteDyadicDualPotential_def,
      finiteDyadicRieszFn_eq_of_mem_leaf _ hx (leafCenter_mem e k_leaf j),
      ← finiteDyadicDualPotential_def]
    dsimp only [μ_A]; rw [finiteDyadicDualPotential_smul e p k₀ M hs' (ENNReal.ofReal c_scale) σ
      (pt j), hscale_pow, hV_pt, ← ENNReal.ofReal_mul (inv_nonneg.mpr hm_pos.le),
      ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by
      calc 1 = (Φ w_opt)⁻¹ * Φ w_opt := (inv_mul_cancel₀ hm_pos.ne').symm
        _ ≤ (Φ w_opt)⁻¹ * V_real ⟨j, hjA⟩ :=
            mul_le_mul_of_nonneg_left (hV_ge ⟨j, hjA⟩) (inv_nonneg.mpr hm_pos.le))
  let S : Set (EuclideanSpace ℝ (Fin N)) := {z | ∃ j : A, 0 < w_opt j ∧ z = pt j.1}
  have hS_meas : MeasurableSet S :=
    ((Set.finite_range fun j : A ↦ pt j.1).subset fun z hz ↦ by
      rcases hz with ⟨j, _, rfl⟩; exact ⟨j, rfl⟩).measurableSet
  have hsupp_S : μ_A Sᶜ = 0 := sum_dirac_compl_eq_zero (fun j : A ↦ pt j.1) w_opt S hS_meas
    (fun j hj ↦ ⟨j, lt_of_le_of_ne (hw_nn j) (Ne.symm hj), rfl⟩) _
  have hbound_S : ∀ z ∈ S, finiteDyadicDualPotential e p s' k₀ M μ_A z ≤ 1 := by
    rintro z ⟨j, hj_pos, rfl⟩
    have hV_pt := finiteDyadicDualPotential_sum_dirac_eval (p := p) e hs' k₀ M w_opt hw_nn hcov j
    dsimp only [μ_A]; rw [finiteDyadicDualPotential_smul e p k₀ M hs' (ENNReal.ofReal c_scale) σ
      (pt j.1), hscale_pow, hV_pt, ← ENNReal.ofReal_mul (inv_nonneg.mpr hm_pos.le)]
    change ENNReal.ofReal ((Φ w_opt)⁻¹ * V_real j) ≤ 1
    rw [hV_eq j hj_pos, inv_mul_cancel₀ hm_pos.ne', ENNReal.ofReal_one]
  have hF_bdd : Bornology.IsBounded (⋃ j ∈ A, shiftedDyadicCube e k_leaf j) :=
    (Bornology.isBounded_biUnion A.finite_toSet).2 fun j _ ↦
      let ⟨_, hy⟩ := shiftedDyadicCube_nonempty e k_leaf j
      Metric.isBounded_closedBall.subset (shiftedDyadicCube_subset_closedBall hy)
  refine ⟨μ_A, hμ_suppF, hμ_fin, hge_F, fun x ↦ ?_, ?_⟩
  · simpa only [mul_one] using
      finiteDyadicDualPotential_le_of_support_bound e hp hs' k₀ M hsupp_S hbound_S x
  · exact besselCapacity_le_of_dualPotential_ge_one hp hs hs' hconj hC_bes_pos hC_bes e k₀ hk₀ M
      hμ_suppF hF_bdd hμ_fin
      (fun x hx ↦ let ⟨j, hjA, hxj⟩ := Set.mem_iUnion₂.mp hx; hge_F j hjA x hxj)
      (Filter.mem_of_superset (compl_mem_ae_iff.mpr hsupp_S) fun z hz ↦
        hbound_S z (by simpa only [compl_compl] using hz))

end EquilibriumMeasure

/-! ### 2. Hansson's Strong-Type Capacitary Inequality -/

section HanssonInequality

private lemma ennreal_rpow_add_le_telescoping {s' : ℝ} (hs' : 1 < s') (u v : ℝ≥0∞) :
    (u + v) ^ s' ≤ u ^ s' + ENNReal.ofReal s' * v * (u + v) ^ (s' - 1) := by
  have hs0 := zero_lt_one.trans hs'; have hs1 := sub_pos.mpr hs'
  by_cases hu : u = ⊤; · simp [hu, hs0]
  by_cases hv : v = ⊤; · simp [hv, hs0, hs1]
  by_cases hv0 : v = 0; · simp [hv0]
  lift u to ℝ≥0 using hu; lift v to ℝ≥0 using hv
  have hv_pos : (0 : ℝ) < (v : ℝ) :=
    lt_of_le_of_ne v.coe_nonneg (by exact_mod_cast hv0 : (v : ℝ) ≠ 0).symm
  have hu_nn : (0 : ℝ) ≤ (u : ℝ) := u.coe_nonneg
  have hdiff : ((u : ℝ) + (v : ℝ)) ^ s' - (u : ℝ) ^ s' ≤
      s' * (v : ℝ) * ((u : ℝ) + (v : ℝ)) ^ (s' - 1) := by
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ s')
      (fun t ↦ s' * t ^ (s' - 1)) (by linarith : (u : ℝ) < (u : ℝ) + (v : ℝ))
      ((continuous_id.rpow_const fun _ ↦ Or.inr hs0.le).continuousOn)
      fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (lt_of_le_of_lt hu_nn ht.1).ne')
    rw [add_sub_cancel_left, eq_div_iff hv_pos.ne'] at hslope
    have hc_le := Real.rpow_le_rpow (hu_nn.trans hc.1.le) hc.2.le hs1.le
    calc ((u : ℝ) + (v : ℝ)) ^ s' - (u : ℝ) ^ s' = s' * c ^ (s' - 1) * (v : ℝ) := hslope.symm
      _ ≤ s' * ((u : ℝ) + (v : ℝ)) ^ (s' - 1) * (v : ℝ) := by gcongr
      _ = s' * (v : ℝ) * ((u : ℝ) + (v : ℝ)) ^ (s' - 1) := by ring
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_add hu_nn hv_pos.le,
    ENNReal.ofReal_rpow_of_nonneg (add_nonneg hu_nn hv_pos.le) hs0.le,
    ENNReal.ofReal_rpow_of_nonneg hu_nn hs0.le,
    ENNReal.ofReal_rpow_of_nonneg (add_nonneg hu_nn hv_pos.le) hs1.le,
    ← ENNReal.ofReal_mul hs0.le, ← ENNReal.ofReal_mul (mul_nonneg hs0.le hv_pos.le),
    ← ENNReal.ofReal_add (Real.rpow_nonneg hu_nn s')
      (mul_nonneg (mul_nonneg hs0.le hv_pos.le) (Real.rpow_nonneg (add_nonneg hu_nn hv_pos.le) _))]
  exact ENNReal.ofReal_le_ofReal (by linarith)

private lemma ennreal_sum_rpow_telescoping {s' : ℝ} (hs' : 1 < s') (f : ℕ → ℝ≥0∞) (n : ℕ) :
    (∑ i ∈ Finset.range n, f i) ^ s' ≤
      ENNReal.ofReal s' *
        ∑ i ∈ Finset.range n, f i * (∑ j ∈ Finset.range (i + 1), f j) ^ (s' - 1) := by
  induction n with
  | zero => simp [ENNReal.zero_rpow_of_pos (zero_lt_one.trans hs')]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add]
    refine (ennreal_rpow_add_le_telescoping hs' _ _).trans (add_le_add ih ?_)
    rw [← Finset.sum_range_succ, mul_assoc]

private lemma ennreal_sum_rpow_le_of_le_one {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (f : ℕ → ℝ≥0∞) (n : ℕ) :
    (∑ i ∈ Finset.range n, f i) ^ θ ≤ ∑ i ∈ Finset.range n, f i ^ θ := by
  induction n with
  | zero => simp [ENNReal.zero_rpow_of_pos hθ0]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    exact (ENNReal.rpow_add_le_add_rpow _ _ hθ0.le hθ1).trans (add_le_add ih le_rfl)

private lemma geom_sum_pos_le {r : ℝ} (hr : 1 < r) (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), r ^ m ≤ (r / (r - 1)) * r ^ n := by
  have hr1 := sub_pos.mpr hr; rw [geom_sum_eq hr.ne']
  exact (div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) hr1.le).trans_eq
    (by rw [pow_succ']; ring)

private lemma geom_sum_neg_le {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), r ^ (n - m) ≤ 1 / (1 - r) := by
  have hrev : ∑ m ∈ Finset.range (n + 1), r ^ (n - m) = ∑ m ∈ Finset.range (n + 1), r ^ m := by
    rw [← Finset.sum_range_reflect (fun m ↦ r ^ m) (n + 1)]
    simp only [Nat.add_sub_cancel]
  rw [hrev, geom_sum_eq hr1.ne, ← neg_div_neg_eq (r ^ (n + 1) - 1) (r - 1), neg_sub, neg_sub]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0.le (n + 1)]) (sub_pos.mpr hr1).le

private lemma hansson_branch_step {N : ℕ} {s s' C_maria : ℝ} (hs' : 1 < s') (k_min : ℤ)
    {a : ℕ → EuclideanSpace ℝ (Fin N) → ℝ≥0∞} (ha_meas : ∀ i, Measurable (a i))
    {M_of : ℕ → ℝ≥0∞}
    (hPair : ∀ i m : ℕ, ∫⁻ x, a i x * a m x ^ (s' - 1) ∂volume ≤
      ENNReal.ofReal C_maria *
        (ENNReal.ofReal (((2 : ℝ) ^ (k_min + i)) ^ (s - 1) * (2 : ℝ) ^ (k_min + m)) * M_of i))
    (hC_maria_nn : 0 ≤ C_maria) :
    let θ : ℝ := s' - 1
    let C_branch : ℝ := if s' ≤ 2 then 2 else
      let θ' : ℝ := θ / (θ - 1)
      let r : ℝ := (2 : ℝ) ^ (1 / (2 * θ) * θ')
      (r / (r - 1)) ^ (θ / θ') * (1 / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))))
    ∀ i : ℕ, ∫⁻ x, a i x * (∑ j ∈ Finset.range (i + 1), a j x) ^ (s' - 1) ∂volume ≤
      ENNReal.ofReal (C_branch * C_maria) *
        (ENNReal.ofReal (((2 : ℝ) ^ (k_min + i)) ^ s) * M_of i) := by
  intro θ C_branch i
  have hs'1 : 0 < θ := sub_pos.mpr hs'
  let k_of : ℕ → ℤ := fun m ↦ k_min + (m : ℤ)
  by_cases hs2 : s' ≤ 2
  · have hC_eq : C_branch = 2 := by simp [C_branch, hs2]
    have hpt : ∀ x, a i x * (∑ j ∈ Finset.range (i + 1), a j x) ^ (s' - 1) ≤
        ∑ m ∈ Finset.range (i + 1), a i x * a m x ^ (s' - 1) := fun x ↦ by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (ennreal_sum_rpow_le_of_le_one hs'1 (by linarith) _ (i + 1))
        zero_le
    have hgeom : ∑ m ∈ Finset.range (i + 1),
        ENNReal.ofReal (((2 : ℝ) ^ k_of i) ^ (s - 1) * (2 : ℝ) ^ k_of m) ≤
        ENNReal.ofReal (2 * ((2 : ℝ) ^ k_of i) ^ s) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hfac : ∀ m ∈ Finset.range (i + 1), ((2 : ℝ) ^ k_of i) ^ (s - 1) * (2 : ℝ) ^ k_of m =
          ((2 : ℝ) ^ k_of i) ^ s * ((2 : ℝ)⁻¹) ^ (i - m) := fun m hm ↦ by
        have hki : k_of m = k_of i - ((i - m : ℕ) : ℤ) := by
          have := Finset.mem_range.mp hm; dsimp only [k_of]; omega
        rw [hki, zpow_sub₀ two_ne_zero, zpow_natCast, div_eq_mul_inv, inv_pow,
          ← mul_assoc, ← Real.rpow_add_one (zpow_pos two_pos _).ne', sub_add_cancel]
      rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum]
      have hg := geom_sum_neg_le (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num) i
      rw [show (1 : ℝ) / (1 - (2 : ℝ)⁻¹) = 2 by norm_num] at hg
      linarith [mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ ((2 : ℝ) ^ k_of i) ^ s)]
    calc ∫⁻ x, a i x * (∑ j ∈ Finset.range (i + 1), a j x) ^ (s' - 1) ∂volume
        ≤ ∑ m ∈ Finset.range (i + 1), ∫⁻ x, a i x * a m x ^ (s' - 1) ∂volume :=
          (lintegral_mono hpt).trans_eq
            (lintegral_finsetSum _ fun m _ ↦ (ha_meas i).mul ((ha_meas m).pow_const _))
      _ ≤ ENNReal.ofReal C_maria * ((∑ m ∈ Finset.range (i + 1),
            ENNReal.ofReal (((2 : ℝ) ^ k_of i) ^ (s - 1) * (2 : ℝ) ^ k_of m)) * M_of i) := by
          rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_le_sum fun m _ ↦ (hPair i m).trans_eq (by ring)
      _ ≤ ENNReal.ofReal C_maria * (ENNReal.ofReal (2 * ((2 : ℝ) ^ k_of i) ^ s) * M_of i) := by
          gcongr
      _ = _ := by rw [hC_eq, ENNReal.ofReal_mul zero_le_two, mul_comm 2 C_maria,
          ENNReal.ofReal_mul hC_maria_nn]; ring
  · have hθ_gt : 1 < θ := by dsimp only [θ]; linarith [not_le.mp hs2]
    let θ' : ℝ := θ / (θ - 1)
    have hθ_conj : θ'.HolderConjugate θ :=
      (Real.holderConjugate_iff.mpr ⟨hθ_gt, by
        dsimp only [θ']; field_simp [(sub_pos.mpr hθ_gt).ne']; ring⟩).symm
    let α : ℝ := 1 / (2 * θ); let r : ℝ := (2 : ℝ) ^ (α * θ')
    have hC_eq : C_branch = (r / (r - 1)) ^ (θ / θ') * (1 / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))) := by
      simp [C_branch, hs2, θ', α, r]
    have hθ'_pos : 0 < θ' := hθ_conj.pos
    have hr_gt1 : 1 < r := Real.one_lt_rpow one_lt_two (mul_pos (by positivity) hθ'_pos)
    have hr1_pos : 0 < r - 1 := sub_pos.mpr hr_gt1
    have h12_pos : 0 < 1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
      sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num))
    let c_pref : ℝ := (r / (r - 1)) ^ (θ / θ') * (2 : ℝ) ^ ((1 / 2 : ℝ) * (k_of i : ℝ))
    have hS_holder : ∀ x, (∑ j ∈ Finset.range (i + 1), a j x) ^ θ ≤ ENNReal.ofReal c_pref *
        ∑ m ∈ Finset.range (i + 1),
          ENNReal.ofReal ((2 : ℝ) ^ (-(1 / 2 : ℝ) * (k_of m : ℝ))) * a m x ^ θ := fun x ↦ by
      let f : ℕ → ℝ≥0∞ := fun m ↦ ENNReal.ofReal ((2 : ℝ) ^ (α * (k_of m : ℝ)))
      let g_h : ℕ → ℝ≥0∞ := fun m ↦ ENNReal.ofReal ((2 : ℝ) ^ (-α * (k_of m : ℝ))) * a m x
      have hsplit : ∑ j ∈ Finset.range (i + 1), a j x = ∑ m ∈ Finset.range (i + 1), f m * g_h m :=
        Finset.sum_congr rfl fun m _ ↦ by
          dsimp only [f, g_h]; rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            ← Real.rpow_add two_pos, neg_mul, add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one,
            one_mul]
      have hh := ENNReal.rpow_le_rpow
        (hsplit ▸ ENNReal.inner_le_Lp_mul_Lq (Finset.range (i + 1)) f g_h hθ_conj) hs'1.le
      rw [ENNReal.mul_rpow_of_nonneg _ _ hs'1.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        one_div_mul_cancel hs'1.ne', ENNReal.rpow_one] at hh
      have hf_sum : (∑ m ∈ Finset.range (i + 1), f m ^ θ') ^ (1 / θ' * θ) ≤
          ENNReal.ofReal c_pref := by
        have h1 : (∑ m ∈ Finset.range (i + 1), f m ^ θ') =
            ENNReal.ofReal ((2 : ℝ) ^ (α * θ' * (k_min : ℝ)) *
              ∑ m ∈ Finset.range (i + 1), r ^ m) := by
          rw [ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity), Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_; dsimp only [f, r]
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hθ'_pos.le,
            ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_mul zero_le_two,
            ← Real.rpow_natCast ((2 : ℝ) ^ (α * θ')) m, ← Real.rpow_mul zero_le_two,
            ← Real.rpow_add zero_lt_two]
          congr 2; dsimp only [k_of]; push_cast; ring
        have h2 : (2 : ℝ) ^ (α * θ' * (k_min : ℝ)) * ∑ m ∈ Finset.range (i + 1), r ^ m ≤
            (r / (r - 1)) * (2 : ℝ) ^ (α * θ' * (k_of i : ℝ)) := by
          refine (mul_le_mul_of_nonneg_left (geom_sum_pos_le hr_gt1 i) (by positivity)).trans_eq ?_
          rw [mul_left_comm]; congr 1; dsimp only [r, k_of]
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (α * θ')) i, ← Real.rpow_mul zero_le_two,
            ← Real.rpow_add zero_lt_two]; congr 1; push_cast; ring
        rw [h1, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow (by positivity) h2
          (by positivity)).trans_eq ?_)
        rw [Real.mul_rpow (div_nonneg (zero_lt_one.trans hr_gt1).le hr1_pos.le) (by positivity),
          ← Real.rpow_mul zero_le_two]
        congr 2; · rw [one_div_mul_eq_div]
        · dsimp only [α]; field_simp [hθ'_pos.ne', hs'1.ne']
      have hg_sum : (∑ m ∈ Finset.range (i + 1), g_h m ^ θ) = ∑ m ∈ Finset.range (i + 1),
          ENNReal.ofReal ((2 : ℝ) ^ (-(1 / 2 : ℝ) * (k_of m : ℝ))) * a m x ^ θ := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_; dsimp only [g_h]
        rw [ENNReal.mul_rpow_of_nonneg _ _ hs'1.le,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hs'1.le, ← Real.rpow_mul zero_le_two]
        congr 3; dsimp only [α, θ]; field_simp [hs'1.ne']
      exact hh.trans ((mul_le_mul_right (le_of_eq hg_sum) _).trans
        (mul_le_mul_of_nonneg_right hf_sum zero_le))
    have hgeom_2 : ∑ m ∈ Finset.range (i + 1),
        ENNReal.ofReal (((2 : ℝ) ^ (-(1 / 2 : ℝ) * (k_of m : ℝ))) *
          (((2 : ℝ) ^ k_of i) ^ (s - 1) * (2 : ℝ) ^ k_of m)) *
          ENNReal.ofReal ((2 : ℝ) ^ ((1 / 2 : ℝ) * (k_of i : ℝ))) ≤
        ENNReal.ofReal ((1 / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))) * ((2 : ℝ) ^ k_of i) ^ s) := by
      rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hfac : ∀ m ∈ Finset.range (i + 1),
          (2 : ℝ) ^ (-(1 / 2 : ℝ) * (k_of m : ℝ)) *
            (((2 : ℝ) ^ k_of i) ^ (s - 1) * (2 : ℝ) ^ k_of m) *
            (2 : ℝ) ^ ((1 / 2 : ℝ) * (k_of i : ℝ)) =
          ((2 : ℝ) ^ k_of i) ^ s * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (i - m) := fun m hm ↦ by
        rw [Finset.mem_range] at hm
        have hki_z : k_of m = k_of i - ((i - m : ℕ) : ℤ) := by dsimp only [k_of]; omega
        have hki : (k_of m : ℝ) = (k_of i : ℝ) - ((i - m : ℕ) : ℝ) := by exact_mod_cast hki_z
        have hpow2 : (2 : ℝ) ^ (-(1 / 2 : ℝ) * (k_of m : ℝ)) * (2 : ℝ) ^ k_of m *
            (2 : ℝ) ^ ((1 / 2 : ℝ) * (k_of i : ℝ)) =
            (2 : ℝ) ^ k_of i * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (i - m) := by
          rw [← Real.rpow_intCast (2 : ℝ) (k_of m), ← Real.rpow_intCast (2 : ℝ) (k_of i),
            ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 2 : ℝ))) (i - m), ← Real.rpow_mul zero_le_two,
            ← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]
          congr 1; rw [hki]; ring
        calc _ = ((2 : ℝ) ^ k_of i) ^ (s - 1) * ((2 : ℝ) ^ (-(1 / 2 : ℝ) * (k_of m : ℝ)) *
              (2 : ℝ) ^ k_of m * (2 : ℝ) ^ ((1 / 2 : ℝ) * (k_of i : ℝ))) := by ring
          _ = ((2 : ℝ) ^ k_of i) ^ (s - 1) * (2 : ℝ) ^ k_of i *
              ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (i - m) := by rw [hpow2, mul_assoc]
          _ = _ := by rw [← Real.rpow_add_one (zpow_pos two_pos _).ne', sub_add_cancel]
      rw [Finset.sum_mul, Finset.sum_congr rfl hfac, ← Finset.mul_sum,
        mul_comm (((2 : ℝ) ^ k_of i) ^ s)]
      exact mul_le_mul_of_nonneg_right (geom_sum_neg_le (by positivity)
        (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)) i) (by positivity)
    have hpt : ∀ x, a i x * (∑ j ∈ Finset.range (i + 1), a j x) ^ (s' - 1) ≤
        ENNReal.ofReal c_pref * ∑ m ∈ Finset.range (i + 1),
          ENNReal.ofReal ((2 : ℝ) ^ (-(1 / 2 : ℝ) * (k_of m : ℝ))) *
            (a i x * a m x ^ (s' - 1)) := fun x ↦ by
      refine (mul_le_mul_of_nonneg_left (hS_holder x) zero_le).trans_eq ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by dsimp only [θ]; ring
    calc ∫⁻ x, a i x * (∑ j ∈ Finset.range (i + 1), a j x) ^ (s' - 1) ∂volume
        ≤ ENNReal.ofReal c_pref * ∑ m ∈ Finset.range (i + 1),
            ENNReal.ofReal ((2 : ℝ) ^ (-(1 / 2 : ℝ) * (k_of m : ℝ))) *
              ∫⁻ x, a i x * a m x ^ (s' - 1) ∂volume := by
          refine (lintegral_mono hpt).trans_eq ?_
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_finsetSum (f := fun m x ↦ ENNReal.ofReal ((2 : ℝ) ^
              (-(1 / 2 : ℝ) * (k_of m : ℝ))) * (a i x * a m x ^ (s' - 1))) _
              fun m _ ↦ measurable_const.mul ((ha_meas i).mul ((ha_meas m).pow_const _))]
          exact congr_arg _ (Finset.sum_congr rfl fun m _ ↦
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
      _ ≤ ENNReal.ofReal c_pref * ∑ m ∈ Finset.range (i + 1),
            ENNReal.ofReal ((2 : ℝ) ^ (-(1 / 2 : ℝ) * (k_of m : ℝ))) *
              (ENNReal.ofReal C_maria *
                (ENNReal.ofReal (((2 : ℝ) ^ k_of i) ^ (s - 1) * (2 : ℝ) ^ k_of m) * M_of i)) := by
          gcongr with m _; exact hPair i m
      _ = ENNReal.ofReal C_maria * ENNReal.ofReal ((r / (r - 1)) ^ (θ / θ')) *
            ((∑ m ∈ Finset.range (i + 1),
              ENNReal.ofReal (((2 : ℝ) ^ (-(1 / 2 : ℝ) * (k_of m : ℝ))) *
                (((2 : ℝ) ^ k_of i) ^ (s - 1) * (2 : ℝ) ^ k_of m)) *
              ENNReal.ofReal ((2 : ℝ) ^ ((1 / 2 : ℝ) * (k_of i : ℝ)))) * M_of i) := by
          dsimp only [c_pref]; rw [ENNReal.ofReal_mul (by positivity),
            Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul (by positivity)]; ring
      _ ≤ ENNReal.ofReal C_maria * ENNReal.ofReal ((r / (r - 1)) ^ (θ / θ')) *
            (ENNReal.ofReal ((1 / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))) * ((2 : ℝ) ^ k_of i) ^ s) *
              M_of i) := by gcongr
      _ = _ := by rw [hC_eq, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity)]; ring

/-- **Hansson's strong-type capacitary inequality** for `finiteDyadicRieszFn`: for `N ≥ 1`,
`0 < p < N`, `1 < s`, `1 < s'` with `1 / s + 1 / s' = 1`, and `0 < R₀`, there exists `C > 0`
(uniform in `e`, `k₀` with `2 ^ k₀ ≤ R₀`, `M`, compact `K`, measurable `g`, and `k_min, k_max`)
such that
`∑ k ∈ [k_min, k_max], (2 ^ k) ^ s * besselCapacity p s {x ∈ K | 2 ^ k < T_M g x} ≤ C * ∫⁻ g ^ s`.
-/
theorem hansson_finiteDyadicRiesz_le {N : ℕ} [NeZero N] {p s s' R₀ : ℝ}
    (hp : 0 < p) (hpN : p < (N : ℝ)) (hs : 1 < s) (hs' : 1 < s')
    (hconj : 1 / s + 1 / s' = 1) (hR₀ : 0 < R₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (e : Fin N → Fin 3) (k₀ : ℤ), (2 : ℝ) ^ k₀ ≤ R₀ →
      ∀ (M : ℕ) {K : Set (EuclideanSpace ℝ (Fin N))}, IsCompact K →
        ∀ {g : EuclideanSpace ℝ (Fin N) → ℝ≥0∞}, Measurable g →
          ∀ k_min k_max : ℤ,
            ∑ k ∈ Finset.Icc k_min k_max,
              ENNReal.ofReal (((2 : ℝ) ^ k) ^ s) *
                besselCapacity p s
                  {x ∈ K | ENNReal.ofReal ((2 : ℝ) ^ k) < finiteDyadicRieszFn e p k₀ M g x} ≤
              ENNReal.ofReal C * ∫⁻ x, g x ^ s ∂volume := by
  classical
  obtain ⟨C_bes, hC_bes_pos, heq_meas⟩ :=
    exists_finiteDyadicEquilibriumMeasure (N := N) hp hpN hs hs' hconj hR₀
  have hs0 := zero_lt_one.trans hs; have hs'0 := zero_lt_one.trans hs'
  have hs'1 := sub_pos.mpr hs'
  have hs_conj : s.HolderConjugate s' :=
    Real.holderConjugate_iff.mpr ⟨hs, by rw [one_div, one_div] at hconj; exact hconj⟩
  have hss'_mul : (s - 1) * (s' - 1) = 1 := by
    have hsum : s' + s = s * s' := by field_simp [hs0.ne', hs'0.ne'] at hconj; linarith
    nlinarith
  let C_maria : ℝ := (2 : ℝ) ^ p / ((2 : ℝ) ^ p - 1)
  have hC_maria_pos : 0 < C_maria :=
    div_pos (by positivity) (sub_pos.mpr (Real.one_lt_rpow one_lt_two hp))
  let θ : ℝ := s' - 1
  let C_branch : ℝ := if s' ≤ 2 then 2 else
    let θ' : ℝ := θ / (θ - 1); let r : ℝ := (2 : ℝ) ^ (1 / (2 * θ) * θ')
    (r / (r - 1)) ^ (θ / θ') * (1 / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))))
  have hC_branch_pos : 0 < C_branch := by
    dsimp only [C_branch]; split_ifs with h
    · positivity
    · have hθ_gt : 1 < θ := by dsimp only [θ]; linarith
      have hr1 : 0 < (2 : ℝ) ^ (1 / (2 * θ) * (θ / (θ - 1))) - 1 :=
        sub_pos.mpr (Real.one_lt_rpow one_lt_two (mul_pos (by positivity)
          (div_pos hs'1 (sub_pos.mpr hθ_gt))))
      have h12 : 0 < 1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
        sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num))
      positivity
  let C₂ : ℝ := s' * C_branch * C_maria
  refine ⟨C_bes ^ s * C₂ ^ (s / s'), by positivity, fun e k₀ hk₀ M K hK g hg k_min k_max ↦ ?_⟩
  by_cases hkk : k_min ≤ k_max
  swap; · simp [Finset.Icc_eq_empty hkk]
  obtain ⟨L_K, hL_K⟩ := exists_finset_topCubes_cover e (k₀ - (M : ℤ)) hK.isBounded
  let k_leaf : ℤ := k₀ - (M : ℤ); let n : ℕ := (k_max - k_min + 1).toNat
  let k_of : ℕ → ℤ := fun i ↦ k_min + (i : ℤ)
  let A_of : ℤ → Finset (Fin N → ℤ) := fun k ↦
    L_K.filter fun j ↦
      ENNReal.ofReal ((2 : ℝ) ^ k) < finiteDyadicRieszFn e p k₀ M g (leafCenter e k_leaf j)
  let μ_spec (k : ℤ) :
      {μ : Measure (EuclideanSpace ℝ (Fin N)) // μ Set.univ < ⊤ ∧
        (∀ x, finiteDyadicDualPotential e p s' k₀ M μ x ≤ ENNReal.ofReal C_maria) ∧
        besselCapacity p s {x ∈ K | ENNReal.ofReal ((2 : ℝ) ^ k) <
          finiteDyadicRieszFn e p k₀ M g x} ≤ ENNReal.ofReal (C_bes ^ s) * μ Set.univ ∧
        ENNReal.ofReal (((2 : ℝ) ^ k) ^ s) * μ Set.univ ≤
          ∫⁻ x, ENNReal.ofReal (((2 : ℝ) ^ k) ^ (s - 1)) *
            finiteDyadicRieszFn e p k₀ M g x ∂μ} := by
    by_cases hAne : (A_of k).Nonempty
    · let h_ex := heq_meas e k₀ hk₀ M (A_of k) hAne
      let μ := h_ex.choose; have hμ := h_ex.choose_spec
      have hsub_lvl : {x ∈ K | ENNReal.ofReal ((2 : ℝ) ^ k) <
          finiteDyadicRieszFn e p k₀ M g x} ⊆ ⋃ j ∈ A_of k, shiftedDyadicCube e k_leaf j := by
        rintro x ⟨hxK, hxg⟩; obtain ⟨j, hjL, hxj⟩ := Set.mem_iUnion₂.mp (hL_K hxK)
        have hconst := finiteDyadicRieszFn_eq_of_mem_leaf (p := p) g (leafCenter_mem e k_leaf j) hxj
        exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_filter.mpr ⟨hjL, hconst ▸ hxg⟩, hxj⟩
      have hlower : ENNReal.ofReal (((2 : ℝ) ^ k) ^ s) * μ Set.univ ≤
          ∫⁻ x, ENNReal.ofReal (((2 : ℝ) ^ k) ^ (s - 1)) *
            finiteDyadicRieszFn e p k₀ M g x ∂μ := by
        have hmul_eq : ENNReal.ofReal (((2 : ℝ) ^ k) ^ s) =
            ENNReal.ofReal (((2 : ℝ) ^ k) ^ (s - 1)) * ENNReal.ofReal ((2 : ℝ) ^ k) := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (zpow_nonneg zero_le_two k) _),
            ← Real.rpow_add_one (zpow_pos two_pos k).ne', sub_add_cancel]
        have hmeas_F : MeasurableSet (⋃ j ∈ A_of k, shiftedDyadicCube e k_leaf j) :=
          Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_shiftedDyadicCube _ _ _
        have hμ_F : μ Set.univ = μ (⋃ j ∈ A_of k, shiftedDyadicCube e k_leaf j) := by
          rw [← measure_add_measure_compl hmeas_F (μ := μ), hμ.1, add_zero]
        calc ENNReal.ofReal (((2 : ℝ) ^ k) ^ s) * μ Set.univ
            = ∫⁻ _x in ⋃ j ∈ A_of k, shiftedDyadicCube e k_leaf j,
                ENNReal.ofReal (((2 : ℝ) ^ k) ^ s) ∂μ := by rw [setLIntegral_const, hμ_F]
          _ ≤ ∫⁻ x in ⋃ j ∈ A_of k, shiftedDyadicCube e k_leaf j,
                ENNReal.ofReal (((2 : ℝ) ^ k) ^ (s - 1)) *
                  finiteDyadicRieszFn e p k₀ M g x ∂μ := by
              refine setLIntegral_mono' hmeas_F fun x hx ↦ ?_
              obtain ⟨j, hjA, hxj⟩ := Set.mem_iUnion₂.mp hx
              have hc := finiteDyadicRieszFn_eq_of_mem_leaf (p := p) g
                (leafCenter_mem e k_leaf j) hxj
              rw [hmul_eq]; exact mul_le_mul_of_nonneg_left (hc ▸ (Finset.mem_filter.mp hjA).2.le)
                zero_le
          _ ≤ _ := setLIntegral_le_lintegral _ _
      exact ⟨μ, hμ.2.1, hμ.2.2.2.1, (besselCapacity_mono p s hsub_lvl).trans hμ.2.2.2.2, hlower⟩
    · have hemp : {x ∈ K | ENNReal.ofReal ((2 : ℝ) ^ k) <
          finiteDyadicRieszFn e p k₀ M g x} = ∅ := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
        intro hxK; obtain ⟨j, hjL, hxj⟩ := Set.mem_iUnion₂.mp (hL_K hxK)
        have hconst := finiteDyadicRieszFn_eq_of_mem_leaf (p := p) g (leafCenter_mem e k_leaf j) hxj
        by_contra hlt; exact hAne ⟨j, Finset.mem_filter.mpr ⟨hjL, hconst ▸ not_le.mp hlt⟩⟩
      exact ⟨0, by simp, fun x ↦ by simp [finiteDyadicDualPotential_zero e p k₀ M hs' x],
        by simp [hemp], by simp⟩
  let μ_of : ℤ → Measure (EuclideanSpace ℝ (Fin N)) := fun k ↦ (μ_spec k).1
  let sumCap : ℝ≥0∞ := ∑ i ∈ Finset.range n,
    ENNReal.ofReal (((2 : ℝ) ^ k_of i) ^ s) * μ_of (k_of i) Set.univ
  have hsumCap_lt : sumCap < ⊤ :=
    ENNReal.sum_lt_top.mpr fun i _ ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top (μ_spec _).2.1
  have hIcc_eq : ∀ f : ℤ → ℝ≥0∞,
      ∑ k ∈ Finset.Icc k_min k_max, f k = ∑ i ∈ Finset.range n, f (k_of i) := fun f ↦
    (Finset.sum_bij (fun i _ ↦ k_of i)
      (fun i hi ↦ Finset.mem_Icc.mpr ⟨by simp [k_of], by
        rw [Finset.mem_range] at hi; dsimp only [k_of, n] at hi ⊢; omega⟩)
      (fun _ _ _ _ h ↦ by dsimp only [k_of] at h; omega)
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk; exact ⟨(k - k_min).toNat,
        Finset.mem_range.mpr (by dsimp only [n]; omega), by dsimp only [k_of]; omega⟩)
      (fun _ _ ↦ rfl)).symm
  have hLHS_le : ∑ k ∈ Finset.Icc k_min k_max,
      ENNReal.ofReal (((2 : ℝ) ^ k) ^ s) *
        besselCapacity p s {x ∈ K | ENNReal.ofReal ((2 : ℝ) ^ k) <
          finiteDyadicRieszFn e p k₀ M g x} ≤ ENNReal.ofReal (C_bes ^ s) * sumCap := by
    rw [hIcc_eq, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    exact (mul_le_mul_of_nonneg_left (μ_spec _).2.2.2.1 zero_le).trans_eq (by ring)
  let a : ℕ → EuclideanSpace ℝ (Fin N) → ℝ≥0∞ := fun i x ↦
    ENNReal.ofReal (((2 : ℝ) ^ k_of i) ^ (s - 1)) * finiteDyadicRiesz e p k₀ M (μ_of (k_of i)) x
  have ha_meas : ∀ i, Measurable (a i) := fun i ↦
    measurable_const.mul (measurable_finiteDyadicRiesz e p k₀ M (μ_of (k_of i)))
  have hStepA : sumCap ≤ (∫⁻ x, g x ^ s ∂volume) ^ (1 / s) *
      (∫⁻ x, (∑ j ∈ Finset.range n, a j x) ^ s' ∂volume) ^ (1 / s') := by
    have hton : ∀ i, ∫⁻ x, ENNReal.ofReal (((2 : ℝ) ^ k_of i) ^ (s - 1)) *
          finiteDyadicRieszFn e p k₀ M g x ∂μ_of (k_of i) = ∫⁻ y, g y * a i y ∂volume := fun i ↦ by
      rw [lintegral_const_mul _ (measurable_finiteDyadicRieszFn e p k₀ M g),
        lintegral_finiteDyadicRieszFn_eq e p k₀ M (μ_of (k_of i)) hg,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_congr fun y ↦ by dsimp only [a]; ring
    calc sumCap ≤ ∑ i ∈ Finset.range n, ∫⁻ y, g y * a i y ∂volume :=
          Finset.sum_le_sum fun i _ ↦ (μ_spec (k_of i)).2.2.2.2.trans_eq (hton i)
      _ = ∫⁻ y, g y * (∑ j ∈ Finset.range n, a j y) ∂volume := by
          simp_rw [Finset.mul_sum]
          exact (lintegral_finsetSum _ fun i _ ↦ hg.mul (ha_meas i)).symm
      _ ≤ _ := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hs_conj hg.aemeasurable
            (Finset.measurable_sum _ fun i _ ↦ ha_meas i).aemeasurable
  have hPair : ∀ i m : ℕ, ∫⁻ x, a i x * a m x ^ (s' - 1) ∂volume ≤ ENNReal.ofReal C_maria *
      (ENNReal.ofReal (((2 : ℝ) ^ k_of i) ^ (s - 1) * (2 : ℝ) ^ k_of m) *
        μ_of (k_of i) Set.univ) := fun i m ↦ by
    have hrew : (fun x ↦ a i x * a m x ^ (s' - 1)) =
        fun x ↦ ENNReal.ofReal (((2 : ℝ) ^ k_of i) ^ (s - 1) * (2 : ℝ) ^ k_of m) *
          (finiteDyadicRiesz e p k₀ M (μ_of (k_of m)) x ^ (s' - 1) *
            finiteDyadicRiesz e p k₀ M (μ_of (k_of i)) x) := by
      ext x; dsimp only [a]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hs'1.le,
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (zpow_nonneg zero_le_two _) _) hs'1.le,
        ← Real.rpow_mul (zpow_nonneg zero_le_two _), hss'_mul, Real.rpow_one,
        ENNReal.ofReal_mul (Real.rpow_nonneg (zpow_nonneg zero_le_two _) _)]; ring
    rw [hrew, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_finiteDyadicRieszFn_eq e p k₀ M (μ_of (k_of i))
        ((measurable_finiteDyadicRiesz e p k₀ M (μ_of (k_of m))).pow_const (s' - 1))]
    simp_rw [← finiteDyadicDualPotential_def]
    have hmaria : ∫⁻ x, finiteDyadicDualPotential e p s' k₀ M (μ_of (k_of m)) x ∂μ_of (k_of i) ≤
        ENNReal.ofReal C_maria * μ_of (k_of i) Set.univ :=
      (lintegral_mono (μ_spec (k_of m)).2.2.1).trans_eq (lintegral_const _)
    exact (mul_le_mul_of_nonneg_left hmaria zero_le).trans_eq (by ring)
  have hS_bound := hansson_branch_step (N := N) (s := s) (s' := s') (C_maria := C_maria)
    hs' k_min ha_meas (M_of := fun i ↦ μ_of (k_of i) Set.univ) hPair hC_maria_pos.le
  have hStepB : ∫⁻ x, (∑ j ∈ Finset.range n, a j x) ^ s' ∂volume ≤ ENNReal.ofReal C₂ * sumCap := by
    calc ∫⁻ x, (∑ j ∈ Finset.range n, a j x) ^ s' ∂volume
        ≤ ∫⁻ x, ENNReal.ofReal s' * ∑ i ∈ Finset.range n,
            a i x * (∑ j ∈ Finset.range (i + 1), a j x) ^ (s' - 1) ∂volume :=
          lintegral_mono fun x ↦ ennreal_sum_rpow_telescoping hs' (fun i ↦ a i x) n
      _ = ENNReal.ofReal s' * ∑ i ∈ Finset.range n,
            ∫⁻ x, a i x * (∑ j ∈ Finset.range (i + 1), a j x) ^ (s' - 1) ∂volume := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_finsetSum (f := fun i x ↦ a i x * (∑ j ∈ Finset.range (i + 1), a j x) ^
              (s' - 1)) _ fun i _ ↦
              (ha_meas i).mul ((Finset.measurable_sum _ fun j _ ↦ ha_meas j).pow_const _)]
      _ ≤ ENNReal.ofReal s' * ∑ i ∈ Finset.range n, ENNReal.ofReal (C_branch * C_maria) *
            (ENNReal.ofReal (((2 : ℝ) ^ k_of i) ^ s) * μ_of (k_of i) Set.univ) := by
          gcongr with i _; exact hS_bound i
      _ = ENNReal.ofReal C₂ * sumCap := by
          dsimp only [C₂, sumCap]
          rw [← Finset.mul_sum, ← mul_assoc, ← ENNReal.ofReal_mul hs'0.le, mul_assoc]
  have hsumCap_bound : sumCap ≤ ENNReal.ofReal (C₂ ^ (s / s')) * ∫⁻ x, g x ^ s ∂volume := by
    by_cases hS0 : sumCap = 0; · simp [hS0]
    have hS_step : sumCap ≤ (∫⁻ x, g x ^ s ∂volume) ^ (1 / s) *
        (ENNReal.ofReal C₂ ^ (1 / s') * sumCap ^ (1 / s')) :=
      hStepA.trans (mul_le_mul_of_nonneg_left ((ENNReal.rpow_le_rpow hStepB
        (by positivity)).trans_eq (ENNReal.mul_rpow_of_nonneg _ _ (by positivity))) zero_le)
    have hS_s' : sumCap ^ (1 / s') ≠ 0 ∧ sumCap ^ (1 / s') ≠ ⊤ :=
      ⟨(ENNReal.rpow_pos (pos_iff_ne_zero.mpr hS0) hsumCap_lt.ne).ne',
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) hsumCap_lt.ne).ne⟩
    have hS_div : sumCap ^ (1 / s) ≤
        (∫⁻ x, g x ^ s ∂volume) ^ (1 / s) * ENNReal.ofReal C₂ ^ (1 / s') := by
      calc sumCap ^ (1 / s)
          = sumCap ^ (1 / s) * (sumCap ^ (1 / s') * (sumCap ^ (1 / s'))⁻¹) := by
            rw [ENNReal.mul_inv_cancel hS_s'.1 hS_s'.2, mul_one]
        _ = (sumCap ^ (1 / s) * sumCap ^ (1 / s')) * (sumCap ^ (1 / s'))⁻¹ := (mul_assoc _ _ _).symm
        _ = sumCap * (sumCap ^ (1 / s'))⁻¹ := by
            rw [← ENNReal.rpow_add _ _ hS0 hsumCap_lt.ne, hconj, ENNReal.rpow_one]
        _ ≤ ((∫⁻ x, g x ^ s ∂volume) ^ (1 / s) *
              (ENNReal.ofReal C₂ ^ (1 / s') * sumCap ^ (1 / s'))) * (sumCap ^ (1 / s'))⁻¹ :=
            mul_le_mul_left hS_step _
        _ = _ := by rw [mul_assoc, mul_assoc, ENNReal.mul_inv_cancel hS_s'.1 hS_s'.2, mul_one]
    calc sumCap = (sumCap ^ (1 / s)) ^ s := by
          rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hs0.ne', ENNReal.rpow_one]
      _ ≤ ((∫⁻ x, g x ^ s ∂volume) ^ (1 / s) * ENNReal.ofReal C₂ ^ (1 / s')) ^ s :=
          ENNReal.rpow_le_rpow hS_div hs0.le
      _ = ENNReal.ofReal (C₂ ^ (s / s')) * ∫⁻ x, g x ^ s ∂volume := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hs0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
            one_div, inv_mul_cancel₀ hs0.ne', ENNReal.rpow_one, one_div_mul_eq_div,
            ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (div_nonneg hs0.le hs'0.le), mul_comm]
  exact hLHS_le.trans ((mul_le_mul_of_nonneg_left hsumCap_bound zero_le).trans_eq
    (by rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]))

end HanssonInequality

/-! ### 3. Active Non-Vacuity Witness on `EuclideanSpace ℝ (Fin 3)` -/

section Witness

/-- Active non-vacuity witness on `EuclideanSpace ℝ (Fin 3)` (`p = 2`, `s = s' = 2`, `R₀ = 1`,
`k₀ = 0`, `M = 0`): exhibits a finite equilibrium measure on the unit cube `[0, 1)³` whose dual
potential is `≥ 1` on `[0, 1)³`, bounded everywhere by `4 / 3`, and controls `besselCapacity 2 2`.
-/
theorem finiteDyadicEquilibrium_witness_fin3 :
    ∃ (C_bes : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin 3))),
      0 < C_bes ∧
      μ (shiftedDyadicCube (0 : Fin 3 → Fin 3) 0 0)ᶜ = 0 ∧
      μ Set.univ < ⊤ ∧
      (∀ x ∈ shiftedDyadicCube (0 : Fin 3 → Fin 3) 0 0,
        1 ≤ finiteDyadicDualPotential (0 : Fin 3 → Fin 3) 2 2 0 0 μ x) ∧
      (∀ x, finiteDyadicDualPotential (0 : Fin 3 → Fin 3) 2 2 0 0 μ x ≤
        ENNReal.ofReal ((2 : ℝ) ^ (2 : ℝ) / ((2 : ℝ) ^ (2 : ℝ) - 1))) ∧
      besselCapacity 2 2 (shiftedDyadicCube (0 : Fin 3 → Fin 3) 0 0) ≤
        ENNReal.ofReal (C_bes ^ (2 : ℝ)) * μ Set.univ := by
  obtain ⟨C_bes, hC_pos, heq⟩ := exists_finiteDyadicEquilibriumMeasure (N := 3) (p := 2)
    (s := 2) (s' := 2) (R₀ := 1) (by norm_num) (by norm_num) one_lt_two one_lt_two
    (by norm_num) one_pos
  obtain ⟨μ, hsupp, hfin, hge, hbd, hcap⟩ :=
    heq (0 : Fin 3 → Fin 3) 0 (by norm_num) 0 {(0 : Fin 3 → ℤ)} ⟨0, Finset.mem_singleton_self 0⟩
  simp only [Finset.mem_singleton, Set.iUnion_iUnion_eq_left, Int.ofNat_zero, sub_zero]
    at hsupp hge hcap
  exact ⟨C_bes, μ, hC_pos, hsupp, hfin, fun x hx ↦ hge 0 rfl x hx, hbd, hcap⟩

end Witness

end TauCeti.PDE
