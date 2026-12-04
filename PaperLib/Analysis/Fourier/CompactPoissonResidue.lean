/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Fourier.FourierTransform
public import TauCeti.Analysis.Calculus.CoordinateDeriv

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.Fourier.PoissonSummation
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Compactly Supported Poisson Summation Along Arithmetic Progressions

This module develops quantitative multidimensional Poisson summation estimates for smooth,
compactly supported functions on `CoordinateSpace s = EuclideanSpace ℝ (Fin s)` (`1 ≤ s`),
finite arithmetic-progression / residue-class quadrature bounds in arbitrary dimension as well as
explicit 1D and 3D specializations, and smooth compact plateau majorants for symmetric intervals
`[-A, A]`.

## Main declarations

* `Fourier.tsum_comp_add_smul_eq_tsum_fourier`: shifted and rescaled multidimensional Poisson
  summation over `Fin s → ℤ` for smooth compactly supported complex-valued functions.
* `Fourier.norm_tsum_comp_add_smul_sub_integral_le`,
  `Fourier.abs_tsum_comp_add_smul_sub_integral_le`: explicit `O(h ^ (j - s))` remainder bounds on
  `CoordinateSpace s → ℂ` and `CoordinateSpace s → ℝ` when `s + 1 ≤ j`.
* `Fourier.norm_sum_filter_modEq_sub_integral_le_of_subset`,
  `Fourier.abs_sum_filter_modEq_sub_integral_le_of_subset`,
  `Fourier.abs_sum_filter_modEq_sub_integral_le_closedBall`,
  `Fourier.abs_sum_filter_modEq_sub_integral_le_box`,
  `Fourier.abs_sum_filter_modEq_sub_integral_le_coordinateDeriv`,
  `Fourier.abs_sum_pi_modEq_sub_integral_le`: finite residue-class summation bounds in dimension
  `s ≥ 1` (`Fin s → ℤ` congruent to `e` modulo `N`), including closed-ball, cube,
  coordinate-derivative, and `Fin s → ℝ` variants.
* `Fourier.abs_sum_filter_modEq_sub_integral_le`: direct 1D `ℝ → ℝ` Poisson quadrature along an
  arithmetic progression `a ≡ b [ZMOD N]` with constant `4 * 2 ^ j * C * (2 * R)`.
* `Fourier.abs_sum_three_modEq_sub_integral_le`,
  `Fourier.abs_sum_three_pi_modEq_sub_integral_le`: direct 3D Poisson quadrature along coordinate
  residue classes on `CoordinateSpace 3 → ℝ` and `(Fin 3 → ℝ) → ℝ` with constant
  `108 * 2 ^ j * C * (2 * R) ^ 3`.
* `Fourier.exists_smooth_unit_plateau`, `Fourier.exists_smooth_plateau_box`: smooth compact
  unit-plateau function supported in `[-2, 2]` and equal to `1` on `[-1, 1]`, together with its
  rescaled arithmetic-progression counting bound on `[-A, A]`.
* `Fourier.witness_smooth_plateau_one_modEq`, `Fourier.witness_smooth_plateau_three_modEq`:
  concrete non-vacuity witnesses in dimensions `1` and `3`.
-/

public section

noncomputable section

open Complex MeasureTheory Module Real Set
open scoped ContDiff FourierTransform RealInnerProductSpace SchwartzMap

namespace Fourier

open TauCeti

/-! ### 1. Lattice-Sum Decay and Shifted Poisson Summation -/

section LatticeHelpers

/-- The standard integer lattice vector in `CoordinateSpace s` with integer coordinates `m`. -/
private def latticeVec {s : ℕ} (m : Fin s → ℤ) : CoordinateSpace s :=
  ∑ i, (m i : ℝ) • EuclideanSpace.single i 1

private lemma latticeVec_apply {s : ℕ} (m : Fin s → ℤ) (i : Fin s) :
    latticeVec m i = (m i : ℝ) := by
  simp [latticeVec, Pi.single_apply]

@[simp]
private lemma latticeVec_zero {s : ℕ} : latticeVec (0 : Fin s → ℤ) = 0 := by
  simp [latticeVec]

private lemma latticeVec_eq_zero_iff {s : ℕ} (m : Fin s → ℤ) : latticeVec m = 0 ↔ m = 0 := by
  refine ⟨fun hm ↦ funext fun i ↦ ?_, fun hm ↦ hm ▸ latticeVec_zero⟩
  have hi : latticeVec m i = 0 := by rw [hm]; rfl
  rw [latticeVec_apply] at hi
  exact_mod_cast hi

private lemma natAbs_le_norm_latticeVec {s : ℕ} (m : Fin s → ℤ) (i : Fin s) :
    ((m i).natAbs : ℝ) ≤ ‖latticeVec m‖ := by
  calc ((m i).natAbs : ℝ) = (((m i).natAbs : ℤ) : ℝ) := by rw [Int.cast_natCast]
    _ = |(m i : ℝ)| := by rw [Int.natCast_natAbs, Int.cast_abs]
    _ = ‖latticeVec m i‖ := by rw [latticeVec_apply, Real.norm_eq_abs]
    _ ≤ ‖latticeVec m‖ := PiLp.norm_apply_le _ i

private lemma sum_Icc_inv_sq_le_two (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, ((k : ℝ) ^ 2)⁻¹ ≤ 2 := by
  rcases eq_or_ne K 0 with rfl | hK
  · simp
  · have h1K : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr hK
    have hsplit : Finset.Icc 1 K = insert 1 (Finset.Ioc 1 K) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]
      omega
    have hnot : (1 : ℕ) ∉ Finset.Ioc 1 K := by simp
    rw [hsplit, Finset.sum_insert hnot]
    have hsub := sum_Ioc_inv_sq_le_sub (α := ℝ) (k := 1) (n := K) one_ne_zero h1K
    have hKpos : (0 : ℝ) ≤ (K : ℝ)⁻¹ := by positivity
    norm_num at hsub ⊢
    linarith

private lemma card_shell_le (s k : ℕ) :
    (Finset.univ.biUnion fun i₀ : Fin s ↦
      Fintype.piFinset fun i : Fin s ↦
        if i = i₀ then ({(k : ℤ), -(k : ℤ)} : Finset ℤ)
        else Finset.Icc (-(k : ℤ)) k).card ≤
      2 * s * (2 * k + 1) ^ (s - 1) := by
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ i₀ : Fin s, (Fintype.piFinset fun i : Fin s ↦
          if i = i₀ then ({(k : ℤ), -(k : ℤ)} : Finset ℤ)
          else Finset.Icc (-(k : ℤ)) k).card
      = ∑ i₀ : Fin s, ∏ i : Fin s,
          (if i = i₀ then ({(k : ℤ), -(k : ℤ)} : Finset ℤ).card
          else (Finset.Icc (-(k : ℤ)) k).card) := by
          congr 1 with i₀
          rw [Fintype.card_piFinset]
          congr 1 with i
          split_ifs <;> rfl
    _ ≤ ∑ i₀ : Fin s, ∏ i : Fin s, (if i = i₀ then 2 else 2 * k + 1) := by
          gcongr with i₀ _ i _
          split_ifs
          · exact Finset.card_le_two
          · rw [Int.card_Icc]
            omega
    _ = ∑ _i₀ : Fin s, 2 * (2 * k + 1) ^ (s - 1) := by
          congr 1 with i₀
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
          simp only [↓reduceIte]
          congr 1
          have hprod : ∏ i ∈ Finset.univ.erase i₀, (if i = i₀ then 2 else 2 * k + 1) =
              ∏ _i ∈ Finset.univ.erase i₀, (2 * k + 1) :=
            Finset.prod_congr rfl fun i hi ↦ ite_eq_right (Finset.ne_of_mem_erase hi)
          rw [hprod, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
            Finset.card_univ, Fintype.card_fin]
    _ = 2 * s * (2 * k + 1) ^ (s - 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          ring

private lemma summable_and_tsum_inv_norm_pow_latticeVec_le {s j : ℕ} (hs : 1 ≤ s)
    (hj : s + 1 ≤ j) :
    Summable (fun m : Fin s → ℤ ↦ if m = 0 then (0 : ℝ) else (‖latticeVec m‖ ^ j)⁻¹) ∧
      ∑' m : Fin s → ℤ, (if m = 0 then (0 : ℝ) else (‖latticeVec m‖ ^ j)⁻¹) ≤
        4 * (s : ℝ) * 3 ^ (s - 1) := by
  classical
  have hne : (Finset.univ : Finset (Fin s)).Nonempty := by
    rw [Finset.univ_nonempty_iff]
    exact ⟨⟨0, hs⟩⟩
  let a : (Fin s → ℤ) → ℝ := fun m ↦ if m = 0 then 0 else (‖latticeVec m‖ ^ j)⁻¹
  have ha_nn : 0 ≤ a := fun m ↦ by
    dsimp only [a]
    split_ifs <;> positivity
  let M : (Fin s → ℤ) → ℕ := fun m ↦ Finset.univ.sup' hne fun i ↦ (m i).natAbs
  have hM_pos : ∀ {m : Fin s → ℤ}, m ≠ 0 → 1 ≤ M m := by
    intro m hm
    have hex : ∃ i, m i ≠ 0 := by
      by_contra h
      push Not at h
      exact hm (funext h)
    obtain ⟨i₀, hi₀⟩ := hex
    have h1 : 1 ≤ (m i₀).natAbs := Int.natAbs_pos.mpr hi₀
    exact h1.trans (Finset.le_sup' (fun i ↦ (m i).natAbs) (Finset.mem_univ i₀))
  have hM_le_norm : ∀ m : Fin s → ℤ, (M m : ℝ) ≤ ‖latticeVec m‖ := fun m ↦ by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne fun i ↦ (m i).natAbs
    dsimp only [M]
    rw [hi₀]
    exact natAbs_le_norm_latticeVec m i₀
  let shell : ℕ → Finset (Fin s → ℤ) := fun k ↦
    Finset.univ.biUnion fun i₀ : Fin s ↦
      Fintype.piFinset fun i : Fin s ↦
        if i = i₀ then ({(k : ℤ), -(k : ℤ)} : Finset ℤ)
        else Finset.Icc (-(k : ℤ)) k
  have hmem_shell : ∀ {m : Fin s → ℤ} {k : ℕ}, M m = k → m ∈ shell k := by
    intro m k hmk
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne fun i ↦ (m i).natAbs
    have hi₀k : (m i₀).natAbs = k := hi₀.symm.trans hmk
    refine Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ i₀, ?_⟩
    rw [Fintype.mem_piFinset]
    intro i
    split_ifs with hii₀
    · subst hii₀
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases Int.natAbs_eq (m i) with h | h <;> [left; right] <;> omega
    · have hle : (m i).natAbs ≤ k := by
        rw [← hmk]
        exact Finset.le_sup' (fun i ↦ (m i).natAbs) (Finset.mem_univ i)
      simp only [Finset.mem_Icc]
      omega
  have hbound : ∀ T : Finset (Fin s → ℤ), ∑ m ∈ T, a m ≤ 4 * (s : ℝ) * 3 ^ (s - 1) := by
    intro T
    let K : ℕ := T.sup M
    let Tnz := T.filter (· ≠ 0)
    have hsplit : ∑ m ∈ T, a m = ∑ m ∈ Tnz, a m := by
      rw [← Finset.sum_filter_add_sum_filter_not T (· ≠ 0)]
      have hz : ∑ m ∈ T.filter (fun m ↦ ¬ m ≠ 0), a m = 0 :=
        Finset.sum_eq_zero fun m hm ↦ by
          simp only [Finset.mem_filter, not_not] at hm
          simp [a, hm.2]
      rw [hz, add_zero]
    have hmaps : ∀ m ∈ Tnz, M m ∈ Finset.Icc 1 K := fun m hm ↦ by
      simp only [Tnz, Finset.mem_filter] at hm
      exact Finset.mem_Icc.mpr ⟨hM_pos hm.2, Finset.le_sup hm.1⟩
    rw [hsplit, ← Finset.sum_fiberwise_of_maps_to hmaps]
    calc ∑ k ∈ Finset.Icc 1 K, ∑ m ∈ Tnz with M m = k, a m
        ≤ ∑ k ∈ Finset.Icc 1 K, ∑ _m ∈ Tnz.filter (fun m ↦ M m = k), ((k : ℝ) ^ j)⁻¹ := by
          refine Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum fun m hm ↦ ?_
          rw [Finset.mem_Icc] at hk
          simp only [Tnz, Finset.mem_filter] at hm
          have hkpos : (0 : ℝ) < k := by
            have := hk.1
            positivity
          have hnorm : (k : ℝ) ≤ ‖latticeVec m‖ := by
            rw [← hm.2]
            exact hM_le_norm m
          have ha_eq : a m = (‖latticeVec m‖ ^ j)⁻¹ := by simp [a, hm.1.2]
          rw [ha_eq]
          gcongr
      _ ≤ ∑ k ∈ Finset.Icc 1 K, (shell k).card * ((k : ℝ) ^ j)⁻¹ := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast Finset.card_le_card fun m hm ↦
            hmem_shell (Finset.mem_filter.mp hm).2
      _ ≤ ∑ k ∈ Finset.Icc 1 K,
            (2 * (s : ℝ) * (2 * (k : ℝ) + 1) ^ (s - 1)) * ((k : ℝ) ^ j)⁻¹ := by
          refine Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_right (by exact_mod_cast card_shell_le s k) (by positivity)
      _ ≤ ∑ k ∈ Finset.Icc 1 K,
            (2 * (s : ℝ) * 3 ^ (s - 1)) * ((k : ℝ) ^ 2)⁻¹ := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hkpos : (0 : ℝ) < k := by positivity
          have h3k : (2 * (k : ℝ) + 1) ^ (s - 1) ≤ (3 * (k : ℝ)) ^ (s - 1) := by
            gcongr
            have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
            linarith
          have hpow : (k : ℝ) ^ (s - 1) * ((k : ℝ) ^ j)⁻¹ ≤ ((k : ℝ) ^ 2)⁻¹ := by
            have h1k : (1 : ℝ) ≤ k := by exact_mod_cast hk1
            have hj2 : 2 + (s - 1) ≤ j := by omega
            have hle : (k : ℝ) ^ (2 + (s - 1)) ≤ (k : ℝ) ^ j := pow_le_pow_right₀ h1k hj2
            rw [pow_add] at hle
            calc (k : ℝ) ^ (s - 1) * ((k : ℝ) ^ j)⁻¹
                ≤ (k : ℝ) ^ (s - 1) * ((k : ℝ) ^ 2 * (k : ℝ) ^ (s - 1))⁻¹ := by gcongr
              _ = ((k : ℝ) ^ 2)⁻¹ := by
                have hne0 : (k : ℝ) ^ (s - 1) ≠ 0 := pow_ne_zero _ hkpos.ne'
                field_simp
          calc 2 * (s : ℝ) * (2 * (k : ℝ) + 1) ^ (s - 1) * ((k : ℝ) ^ j)⁻¹
              ≤ 2 * (s : ℝ) * (3 * (k : ℝ)) ^ (s - 1) * ((k : ℝ) ^ j)⁻¹ := by gcongr
            _ = (2 * (s : ℝ) * 3 ^ (s - 1)) * ((k : ℝ) ^ (s - 1) * ((k : ℝ) ^ j)⁻¹) := by
                rw [mul_pow]; ring
            _ ≤ (2 * (s : ℝ) * 3 ^ (s - 1)) * ((k : ℝ) ^ 2)⁻¹ := by gcongr
      _ = (2 * (s : ℝ) * 3 ^ (s - 1)) * ∑ k ∈ Finset.Icc 1 K, ((k : ℝ) ^ 2)⁻¹ := by
          rw [← Finset.mul_sum]
      _ ≤ (2 * (s : ℝ) * 3 ^ (s - 1)) * 2 := by
          gcongr
          exact sum_Icc_inv_sq_le_two K
      _ = 4 * (s : ℝ) * 3 ^ (s - 1) := by ring
  exact ⟨summable_of_sum_le ha_nn hbound, Real.tsum_le_of_sum_le ha_nn hbound⟩

private noncomputable def latticeEquiv (s : ℕ) :
    (Fin s → ℤ) ≃ₗ[ℤ]
      Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin s) ℝ).toBasis) :=
  ((EuclideanSpace.basisFun (Fin s) ℝ).toBasis.restrictScalars ℤ).equivFun.symm

private lemma coe_latticeEquiv {s : ℕ} (m : Fin s → ℤ) :
    (latticeEquiv s m : CoordinateSpace s) = latticeVec m := by
  let o := EuclideanSpace.basisFun (Fin s) ℝ
  ext i
  have h1 : o.repr (latticeEquiv s m : CoordinateSpace s) i = m i := by
    rw [← o.coe_toBasis_repr_apply, ← o.toBasis.restrictScalars_repr_apply ℤ, latticeEquiv,
      ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
    simp
  rw [← EuclideanSpace.basisFun_repr, h1, latticeVec_apply]

private lemma fourier_comp_add_smul {s : ℕ} (f : CoordinateSpace s → ℂ) (x₀ : CoordinateSpace s)
    {h : ℝ} (hh : 0 < h) (w : CoordinateSpace s) :
    𝓕 (fun u ↦ f (x₀ + h • u)) w =
      (h ^ (-(s : ℤ))) •
        (cexp (2 * π * I * ⟪x₀, h⁻¹ • w⟫) * 𝓕 f (h⁻¹ • w)) := by
  let f₀ : CoordinateSpace s → ℂ := fun u ↦ f (x₀ + u)
  have hcomp : (fun u ↦ f (x₀ + h • u)) = fun u ↦ f₀ (h • u) := rfl
  have hf₀ : ∀ ξ : CoordinateSpace s, 𝓕 f₀ ξ = cexp (2 * π * I * ⟪x₀, ξ⟫) * 𝓕 f ξ := by
    intro ξ
    simp only [Real.fourier_eq, f₀]
    have hshift :
        ∫ u : CoordinateSpace s, 𝐞 (-⟪u, ξ⟫) • f (x₀ + u) =
          ∫ y : CoordinateSpace s, 𝐞 (-⟪y - x₀, ξ⟫) • f y := by
      have hi := integral_add_left_eq_self (μ := (volume : Measure (CoordinateSpace s)))
        (fun y ↦ 𝐞 (-⟪y - x₀, ξ⟫) • f y) x₀
      simpa only [add_sub_cancel_left] using hi
    rw [hshift]
    have hfac : ∀ y : CoordinateSpace s,
        𝐞 (-⟪y - x₀, ξ⟫) • f y = ((𝐞 ⟪x₀, ξ⟫ : Circle) : ℂ) * (𝐞 (-⟪y, ξ⟫) • f y) := fun y ↦ by
      calc 𝐞 (-⟪y - x₀, ξ⟫) • f y
          = (𝐞 ⟪x₀, ξ⟫ : Circle) • (𝐞 (-⟪y, ξ⟫) • f y) := by
            rw [smul_smul, ← AddChar.map_add_eq_mul, inner_sub_left]
            congr 2
            ring
        _ = ((𝐞 ⟪x₀, ξ⟫ : Circle) : ℂ) * (𝐞 (-⟪y, ξ⟫) • f y) := by
            rw [Circle.smul_def, smul_eq_mul]
    simp_rw [hfac]
    rw [integral_const_mul, Real.fourierChar_apply]
    congr 2
    push_cast
    ring
  rw [hcomp, TauCeti.fourier_comp_smul f₀ h w, finrank_euclideanSpace_fin,
    abs_of_pos (pow_pos hh s), zpow_neg, zpow_natCast, hf₀ (h⁻¹ • w)]

private lemma hasCompactSupport_comp_add_smul {s : ℕ} {f : CoordinateSpace s → ℂ}
    (hsupp : HasCompactSupport f) (x₀ : CoordinateSpace s) {h : ℝ} (hh : h ≠ 0) :
    HasCompactSupport fun u ↦ f (x₀ + h • u) :=
  hsupp.comp_homeomorph ((Homeomorph.smulOfNeZero h hh).trans (Homeomorph.addLeft x₀))

end LatticeHelpers

/-- **Shifted and rescaled multidimensional Poisson summation** on `CoordinateSpace s` for a
smooth, compactly supported function `f : CoordinateSpace s → ℂ`. -/
theorem tsum_comp_add_smul_eq_tsum_fourier {s : ℕ} {f : CoordinateSpace s → ℂ}
    (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f) {h : ℝ} (hh : 0 < h)
    (x₀ : CoordinateSpace s) :
    ∑' m : Fin s → ℤ, f (x₀ + h • ∑ i, (m i : ℝ) • EuclideanSpace.single i 1) =
      (h ^ (-(s : ℤ))) • ∑' m : Fin s → ℤ,
        cexp (2 * π * I * ⟪x₀, h⁻¹ • ∑ i, (m i : ℝ) • EuclideanSpace.single i 1⟫) *
          𝓕 f (h⁻¹ • ∑ i, (m i : ℝ) • EuclideanSpace.single i 1) := by
  let o := EuclideanSpace.basisFun (Fin s) ℝ
  let g : CoordinateSpace s → ℂ := fun u ↦ f (x₀ + h • u)
  have hg_smooth : ContDiff ℝ ∞ g :=
    hf.comp (contDiff_const.add (contDiff_id.const_smul h))
  have hg_supp : HasCompactSupport g := hasCompactSupport_comp_add_smul hsupp x₀ hh.ne'
  let G : 𝓢(CoordinateSpace s, ℂ) := hg_supp.toSchwartzMap hg_smooth
  have hG : (G : CoordinateSpace s → ℂ) = g := funext (hg_supp.toSchwartzMap_toFun hg_smooth)
  have hpoi := SchwartzMap.tsum_eq_tsum_fourier_span_orthonormalBasis G o 0
  rw [← o.coe_toBasis, ← (latticeEquiv s).toEquiv.tsum_eq,
    ← (latticeEquiv s).toEquiv.tsum_eq] at hpoi
  have hL : (∑' m : Fin s → ℤ, G (0 + (latticeEquiv s m : CoordinateSpace s))) =
      ∑' m : Fin s → ℤ, f (x₀ + h • ∑ i, (m i : ℝ) • EuclideanSpace.single i 1) := by
    congr 1 with m
    rw [zero_add, coe_latticeEquiv]
    rfl
  have hR : (∑' m : Fin s → ℤ, 𝓕 (G : CoordinateSpace s → ℂ) (latticeEquiv s m) *
        cexp (2 * π * I * ⟪(0 : CoordinateSpace s), (latticeEquiv s m : CoordinateSpace s)⟫)) =
      (h ^ (-(s : ℤ))) • ∑' m : Fin s → ℤ,
        cexp (2 * π * I * ⟪x₀, h⁻¹ • ∑ i, (m i : ℝ) • EuclideanSpace.single i 1⟫) *
          𝓕 f (h⁻¹ • ∑ i, (m i : ℝ) • EuclideanSpace.single i 1) := by
    have hsmul : ∀ m : Fin s → ℤ,
        𝓕 (G : CoordinateSpace s → ℂ) (latticeEquiv s m) *
          cexp (2 * π * I * ⟪(0 : CoordinateSpace s), (latticeEquiv s m : CoordinateSpace s)⟫) =
        (h ^ (-(s : ℤ))) •
          (cexp (2 * π * I * ⟪x₀, h⁻¹ • ∑ i, (m i : ℝ) • EuclideanSpace.single i 1⟫) *
            𝓕 f (h⁻¹ • ∑ i, (m i : ℝ) • EuclideanSpace.single i 1)) := fun m ↦ by
      rw [inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, hG,
        coe_latticeEquiv, fourier_comp_add_smul f x₀ hh]
      rfl
    simp_rw [hsmul]
    have hsum_G : Summable fun m : Fin s → ℤ ↦
        𝓕 (G : CoordinateSpace s → ℂ) (latticeEquiv s m) *
          cexp (2 * π * I * ⟪(0 : CoordinateSpace s), (latticeEquiv s m : CoordinateSpace s)⟫) := by
      have hs0 := ZLattice.summable_poisson_left (Submodule.span ℤ (Set.range o.toBasis)) (𝓕 G) 0
      refine ((latticeEquiv s).toEquiv.summable_iff.2 hs0).congr fun m ↦ ?_
      simp [SchwartzMap.fourier_coe]
      rfl
    have hsum_inner : Summable fun m : Fin s → ℤ ↦
        cexp (2 * π * I * ⟪x₀, h⁻¹ • ∑ i, (m i : ℝ) • EuclideanSpace.single i 1⟫) *
          𝓕 f (h⁻¹ • ∑ i, (m i : ℝ) • EuclideanSpace.single i 1) := by
      have hsc := hsum_G.const_smul (h ^ (s : ℤ))
      refine hsc.congr fun m ↦ ?_
      rw [hsmul m, smul_smul, ← zpow_add₀ hh.ne']
      simp
    exact hsum_inner.tsum_const_smul (h ^ (-(s : ℤ)))
  rw [← hL, ← hR]
  exact hpoi

/-- **Quantitative multidimensional Poisson summation error bound** for `CoordinateSpace s → ℂ`
(`1 ≤ s`): the discrepancy between the `h`-spaced shifted-lattice sum and `h ^ (-s) ∫ f` is
bounded by `(4 s · 3 ^ (s - 1)) · 2 ^ j · C · vol(S) · h ^ (j - s)` whenever `s + 1 ≤ j` and
`tsupport f ⊆ S`. -/
theorem norm_tsum_comp_add_smul_sub_integral_le {s : ℕ} (hs : 1 ≤ s)
    {f : CoordinateSpace s → ℂ} (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f)
    {S : Set (CoordinateSpace s)} (hS : MeasurableSet S) (hS' : volume S ≠ ⊤)
    (hfS : tsupport f ⊆ S) {j : ℕ} (hj : s + 1 ≤ j) {C : ℝ}
    (hC : ∀ p ≤ j, ∀ x, ‖iteratedFDeriv ℝ p f x‖ ≤ C)
    {h : ℝ} (hh : 0 < h) (x₀ : CoordinateSpace s) :
    ‖(∑' m : Fin s → ℤ, f (x₀ + h • ∑ i, (m i : ℝ) • EuclideanSpace.single i 1)) -
        (h ^ (-(s : ℤ))) • ∫ y, f y‖ ≤
      ((4 * (s : ℝ) * 3 ^ (s - 1)) * 2 ^ j * C * volume.real S) * h ^ (j - s) := by
  classical
  let _ := hS
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (Nat.zero_le j) 0)
  have hS0 : 0 ≤ volume.real S := measureReal_nonneg
  let F : (Fin s → ℤ) → ℂ := fun m ↦
    (h ^ (-(s : ℤ))) •
      (cexp (2 * π * I * ⟪x₀, h⁻¹ • latticeVec m⟫) * 𝓕 f (h⁻¹ • latticeVec m))
  have hF0 : F 0 = (h ^ (-(s : ℤ))) • ∫ y, f y := by
    simp [F, Real.fourier_eq]
  let tail : (Fin s → ℤ) → ℂ := fun m ↦ if m = 0 then 0 else F m
  let invNorm : (Fin s → ℤ) → ℝ := fun m ↦ if m = 0 then 0 else (‖latticeVec m‖ ^ j)⁻¹
  obtain ⟨hinv_sum, hinv_le⟩ := summable_and_tsum_inv_norm_pow_latticeVec_le (s := s) (j := j) hs hj
  let Mconst : ℝ := 2 ^ j * C * volume.real S * h ^ (j - s)
  have hMconst_nn : 0 ≤ Mconst := by positivity
  have htail_bound : ∀ m : Fin s → ℤ, ‖tail m‖ ≤ Mconst * invNorm m := by
    intro m
    by_cases hm : m = 0
    · simp [tail, invNorm, hm]
    · have hw_ne : latticeVec m ≠ 0 := by
        rwa [ne_eq, latticeVec_eq_zero_iff]
      have hw_pos : 0 < ‖latticeVec m‖ := norm_pos_iff.mpr hw_ne
      have hphase : ‖cexp (2 * π * I * ⟪x₀, h⁻¹ • latticeVec m⟫)‖ = 1 := by
        rw [show (2 * π * I * ⟪x₀, h⁻¹ • latticeVec m⟫ : ℂ) =
            ((2 * π * ⟪x₀, h⁻¹ • latticeVec m⟫ : ℝ) : ℂ) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      have hdecay := one_add_norm_pow_mul_norm_fourier_le_of_tsupport_subset
        (hf.of_le (mod_cast le_top)) hS' hfS hC (h⁻¹ • latticeVec m)
      have hnorm_smul : ‖h⁻¹ • latticeVec m‖ = h⁻¹ * ‖latticeVec m‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hh).le]
      have hmul_pos : 0 < (h⁻¹ * ‖latticeVec m‖) ^ j := by positivity
      have hpow_le : (h⁻¹ * ‖latticeVec m‖) ^ j * ‖𝓕 f (h⁻¹ • latticeVec m)‖ ≤
          2 ^ j * (C * volume.real S) := by
        calc (h⁻¹ * ‖latticeVec m‖) ^ j * ‖𝓕 f (h⁻¹ • latticeVec m)‖
            ≤ (1 + ‖h⁻¹ • latticeVec m‖) ^ j * ‖𝓕 f (h⁻¹ • latticeVec m)‖ := by
              gcongr
              linarith [hnorm_smul]
          _ ≤ 2 ^ j * (C * volume.real S) := hdecay
      have h𝓕_le : ‖𝓕 f (h⁻¹ • latticeVec m)‖ ≤
          2 ^ j * C * volume.real S * h ^ j * (‖latticeVec m‖ ^ j)⁻¹ := by
        rw [mul_pow, inv_pow, ← mul_assoc] at hpow_le
        have hpos1 : 0 < (h ^ j)⁻¹ * ‖latticeVec m‖ ^ j := by positivity
        have hdiv := (le_div_iff₀' hpos1).mpr hpow_le
        rw [mul_assoc (2 ^ j)] at hdiv
        calc ‖𝓕 f (h⁻¹ • latticeVec m)‖
            ≤ (2 ^ j * (C * volume.real S)) / ((h ^ j)⁻¹ * ‖latticeVec m‖ ^ j) := hdiv
          _ = 2 ^ j * C * volume.real S * h ^ j * (‖latticeVec m‖ ^ j)⁻¹ := by
              rw [div_eq_mul_inv, mul_inv, inv_inv]; ring
      have hsmul_exp : h ^ (-(s : ℤ)) * h ^ j = h ^ (j - s) := by
        rw [zpow_neg, zpow_natCast, ← zpow_natCast h j, ← zpow_natCast h s, inv_mul_eq_div,
          ← zpow_sub₀ hh.ne', ← Nat.cast_sub (by omega : s ≤ j), zpow_natCast]
      have hzpow : ‖h ^ (-(s : ℤ))‖ = h ^ (-(s : ℤ)) :=
        Real.norm_of_nonneg (zpow_pos hh (-(s : ℤ))).le
      calc ‖tail m‖ = ‖F m‖ := by simp [tail, hm]
        _ = h ^ (-(s : ℤ)) * ‖𝓕 f (h⁻¹ • latticeVec m)‖ := by
            rw [norm_smul, hzpow, norm_mul, hphase, one_mul]
        _ ≤ h ^ (-(s : ℤ)) *
              (2 ^ j * C * volume.real S * h ^ j * (‖latticeVec m‖ ^ j)⁻¹) := by
            gcongr
        _ = (2 ^ j * C * volume.real S * (h ^ (-(s : ℤ)) * h ^ j)) *
              (‖latticeVec m‖ ^ j)⁻¹ := by ring
        _ = Mconst * invNorm m := by
            rw [hsmul_exp]
            simp [Mconst, invNorm, hm]
  have htail_sum : Summable tail :=
    (hinv_sum.mul_left Mconst).of_norm_bounded fun m ↦ htail_bound m
  have hhead_sum : Summable fun m : Fin s → ℤ ↦ if m = 0 then F 0 else 0 :=
    summable_of_ne_finset_zero (s := {0}) fun m hm ↦ by
      simp only [Finset.mem_singleton] at hm
      simp [hm]
  have hF_eq_sum : F = (fun m ↦ if m = 0 then F 0 else 0) + tail := by
    ext m
    by_cases hm : m = 0 <;> simp [tail, hm]
  have hF_sum : Summable F := hF_eq_sum ▸ hhead_sum.add htail_sum
  have hpoi := tsum_comp_add_smul_eq_tsum_fourier hf hsupp hh x₀
  have hinner_sum : Summable fun m : Fin s → ℤ ↦
      cexp (2 * π * I * ⟪x₀, h⁻¹ • ∑ i, (m i : ℝ) • EuclideanSpace.single i 1⟫) *
        𝓕 f (h⁻¹ • ∑ i, (m i : ℝ) • EuclideanSpace.single i 1) := by
    refine (hF_sum.const_smul (h ^ (s : ℤ))).congr fun m ↦ ?_
    simp only [F, latticeVec, smul_smul, ← zpow_add₀ hh.ne', add_neg_cancel, zpow_zero, one_smul]
  have htsum_F : (h ^ (-(s : ℤ))) • ∑' m : Fin s → ℤ,
      cexp (2 * π * I * ⟪x₀, h⁻¹ • ∑ i, (m i : ℝ) • EuclideanSpace.single i 1⟫) *
        𝓕 f (h⁻¹ • ∑ i, (m i : ℝ) • EuclideanSpace.single i 1) = ∑' m : Fin s → ℤ, F m := by
    simpa [F, latticeVec] using (hinner_sum.tsum_const_smul (h ^ (-(s : ℤ)))).symm
  have hdiff : (∑' m : Fin s → ℤ, f (x₀ + h • ∑ i, (m i : ℝ) • EuclideanSpace.single i 1)) -
      (h ^ (-(s : ℤ))) • ∫ y, f y = ∑' m : Fin s → ℤ, tail m := by
    rw [hpoi, htsum_F, ← hF0]
    have hsplit : ∑' m : Fin s → ℤ, F m = F 0 + ∑' m : Fin s → ℤ, tail m := by
      nth_rw 1 [hF_eq_sum]
      exact (hhead_sum.tsum_add htail_sum).trans (by rw [tsum_ite_eq])
    rw [hsplit, add_sub_cancel_left]
  rw [hdiff]
  calc ‖∑' m : Fin s → ℤ, tail m‖ ≤ ∑' m : Fin s → ℤ, ‖tail m‖ :=
        norm_tsum_le_tsum_norm htail_sum.norm
    _ ≤ ∑' m : Fin s → ℤ, Mconst * invNorm m :=
        htail_sum.norm.tsum_le_tsum htail_bound (hinv_sum.mul_left Mconst)
    _ = Mconst * ∑' m : Fin s → ℤ, invNorm m := tsum_mul_left
    _ ≤ Mconst * (4 * (s : ℝ) * 3 ^ (s - 1)) := by gcongr
    _ = ((4 * (s : ℝ) * 3 ^ (s - 1)) * 2 ^ j * C * volume.real S) * h ^ (j - s) := by
        simp only [Mconst]; ring

/-- **Real-valued quantitative multidimensional Poisson summation error bound** on
`CoordinateSpace s → ℝ` (`1 ≤ s`). -/
theorem abs_tsum_comp_add_smul_sub_integral_le {s : ℕ} (hs : 1 ≤ s)
    {f : CoordinateSpace s → ℝ} (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f)
    {S : Set (CoordinateSpace s)} (hS : MeasurableSet S) (hS' : volume S ≠ ⊤)
    (hfS : tsupport f ⊆ S) {j : ℕ} (hj : s + 1 ≤ j) {C : ℝ}
    (hC : ∀ p ≤ j, ∀ x, ‖iteratedFDeriv ℝ p f x‖ ≤ C)
    {h : ℝ} (hh : 0 < h) (x₀ : CoordinateSpace s) :
    |(∑' m : Fin s → ℤ, f (x₀ + h • ∑ i, (m i : ℝ) • EuclideanSpace.single i 1)) -
        h ^ (-(s : ℤ)) * ∫ y, f y| ≤
      ((4 * (s : ℝ) * 3 ^ (s - 1)) * 2 ^ j * C * volume.real S) * h ^ (j - s) := by
  let fc : CoordinateSpace s → ℂ := Complex.ofRealLI ∘ f
  have hfc : ContDiff ℝ ∞ fc := Complex.ofRealLI.toContinuousLinearMap.contDiff.comp hf
  have hfc_supp : HasCompactSupport fc := hsupp.comp_left Complex.ofReal_zero
  have hfcS : tsupport fc ⊆ S := (tsupport_comp_subset Complex.ofReal_zero f).trans hfS
  have hfcC : ∀ p ≤ j, ∀ x, ‖iteratedFDeriv ℝ p fc x‖ ≤ C := fun p hp x ↦ by
    have hiso := LinearIsometry.norm_iteratedFDeriv_comp_left Complex.ofRealLI
      (hf.contDiffAt (x := x)) (i := p) (by simp)
    simpa only [fc] using hiso.le.trans (hC p hp x)
  have hmain := norm_tsum_comp_add_smul_sub_integral_le hs hfc hfc_supp hS hS' hfcS hj hfcC hh x₀
  have hsum_real : Summable fun m : Fin s → ℤ ↦
      f (x₀ + h • ∑ i, (m i : ℝ) • EuclideanSpace.single i 1) := by
    have hsfc : Summable fun m : Fin s → ℤ ↦
        fc (x₀ + h • ∑ i, (m i : ℝ) • EuclideanSpace.single i 1) := by
      have hg_supp : HasCompactSupport fun u ↦ fc (x₀ + h • u) :=
        hasCompactSupport_comp_add_smul hfc_supp x₀ hh.ne'
      have hg_smooth : ContDiff ℝ ∞ fun u ↦ fc (x₀ + h • u) :=
        hfc.comp (contDiff_const.add (contDiff_id.const_smul h))
      let G := hg_supp.toSchwartzMap hg_smooth
      have hG : ⇑G = fun u ↦ fc (x₀ + h • u) :=
        funext (hg_supp.toSchwartzMap_toFun hg_smooth)
      have hsG := ZLattice.summable_poisson_left
        (Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin s) ℝ).toBasis)) G 0
      refine ((latticeEquiv s).toEquiv.summable_iff.2 hsG).congr fun m ↦ ?_
      change G (0 + (latticeEquiv s m : CoordinateSpace s)) =
        fc (x₀ + h • ∑ i, (m i : ℝ) • EuclideanSpace.single i 1)
      rw [hG, zero_add, coe_latticeEquiv]
      rfl
    have hre : (fun m : Fin s → ℤ ↦
        f (x₀ + h • ∑ i, (m i : ℝ) • EuclideanSpace.single i 1)) =
        fun m ↦ Complex.re (fc (x₀ + h • ∑ i, (m i : ℝ) • EuclideanSpace.single i 1)) := by
      ext m; simp [fc]
    exact hre ▸ Complex.reCLM.summable hsfc
  have htsum_eq : (∑' m : Fin s → ℤ, fc (x₀ + h • ∑ i, (m i : ℝ) • EuclideanSpace.single i 1)) =
      ((∑' m : Fin s → ℤ, f (x₀ + h • ∑ i, (m i : ℝ) • EuclideanSpace.single i 1) : ℝ) : ℂ) :=
    (Complex.ofRealCLM.map_tsum hsum_real).symm
  have hint_eq : ∫ y, fc y = ((∫ y, f y : ℝ) : ℂ) := integral_ofReal
  have hsmul_eq : (h ^ (-(s : ℤ))) • ((∫ y, f y : ℝ) : ℂ) =
      ((h ^ (-(s : ℤ)) * ∫ y, f y : ℝ) : ℂ) := by
    simp [Complex.real_smul]
  rw [htsum_eq, hint_eq, hsmul_eq, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs] at hmain
  exact hmain

/-! ### 2. Residue-Class / Arithmetic-Progression Quadrature (`s ≥ 1`, 1D, and 3D) -/

section ResidueHelpers

private lemma toEuclid_add_smul {s : ℕ} (e m : Fin s → ℤ) (N : ℕ) (X : ℝ) :
    (EuclideanSpace.equiv (Fin s) ℝ).symm (fun i ↦ ((e i + (N : ℤ) * m i : ℤ) : ℝ) / X) =
      (EuclideanSpace.equiv (Fin s) ℝ).symm (fun i ↦ (e i : ℝ) / X) +
        ((N : ℝ) / X) • latticeVec m := by
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, latticeVec_apply,
    EuclideanSpace.equiv, PiLp.continuousLinearEquiv_symm_apply, WithLp.ofLp_toLp]
  push_cast
  ring

private lemma tsum_lattice_eq_sum_filter_modEq {s : ℕ} {E : Type*} [NormedAddCommGroup E]
    (f : CoordinateSpace s → E) (X : ℝ) {N : ℕ} (hN : 1 ≤ N)
    (e : Fin s → ℤ) (F_box : Finset (Fin s → ℤ))
    (hF : ∀ z : Fin s → ℤ, (∀ i, z i ≡ e i [ZMOD N]) →
      (EuclideanSpace.equiv (Fin s) ℝ).symm (fun i ↦ (z i : ℝ) / X) ∈ Function.support f →
        z ∈ F_box) :
    ∑' m : Fin s → ℤ,
        f ((EuclideanSpace.equiv (Fin s) ℝ).symm (fun i ↦ (e i : ℝ) / X) +
          ((N : ℝ) / X) • latticeVec m) =
      ∑ z ∈ F_box.filter (fun z ↦ ∀ i, z i ≡ e i [ZMOD N]),
        f ((EuclideanSpace.equiv (Fin s) ℝ).symm (fun i ↦ (z i : ℝ) / X)) := by
  classical
  let φ : (Fin s → ℤ) → (Fin s → ℤ) := fun m i ↦ e i + (N : ℤ) * m i
  have hN0 : (N : ℤ) ≠ 0 := by omega
  have hφ_inj : Function.Injective φ := fun m₁ m₂ h ↦ funext fun i ↦ by
    have hi : e i + (N : ℤ) * m₁ i = e i + (N : ℤ) * m₂ i := congrFun h i
    exact mul_left_cancel₀ hN0 (add_left_cancel hi)
  have hφ_mod : ∀ m i, φ m i ≡ e i [ZMOD N] := fun m i ↦ by
    simp [φ, Int.modEq_iff_dvd]
  let M_box : Finset (Fin s → ℤ) := F_box.preimage φ (hφ_inj.injOn)
  have hsupp_M : ∀ m ∉ M_box,
      f ((EuclideanSpace.equiv (Fin s) ℝ).symm (fun i ↦ (e i : ℝ) / X) +
        ((N : ℝ) / X) • latticeVec m) = 0 := by
    intro m hm
    rw [← toEuclid_add_smul e m N X]
    by_contra hne
    exact hm (Finset.mem_preimage.mpr (hF (φ m) (hφ_mod m) hne))
  rw [tsum_eq_sum hsupp_M]
  refine Finset.sum_nbij φ ?_ (hφ_inj.injOn) ?_ fun m _ ↦ ?_
  · intro m hm
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_preimage.mp hm, hφ_mod m⟩
  · intro z hz
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hz
    have hex : ∀ i, ∃ k : ℤ, z i = e i + (N : ℤ) * k := fun i ↦ by
      have hdvd : (N : ℤ) ∣ z i - e i := (Int.modEq_iff_dvd.mp (hz.2 i).symm)
      obtain ⟨k, hk⟩ := hdvd
      exact ⟨k, by linarith⟩
    choose m hm using hex
    refine ⟨m, Finset.mem_preimage.mpr ?_, funext fun i ↦ (hm i).symm⟩
    convert hz.1 using 1
    exact funext fun i ↦ (hm i).symm
  · rw [← toEuclid_add_smul e m N X]

private lemma filter_modEq_tsupport_box {s : ℕ} {f : CoordinateSpace s → ℝ} {R X : ℝ}
    (hX : 0 < X) (hfS : tsupport f ⊆ {x : CoordinateSpace s | ∀ i, x i ∈ Set.Icc (-R) R})
    {M : ℕ} (hM : R * X ≤ M) (z : Fin s → ℤ)
    (hz : (EuclideanSpace.equiv (Fin s) ℝ).symm (fun i ↦ (z i : ℝ) / X) ∈ tsupport f) :
    z ∈ Fintype.piFinset fun _ : Fin s ↦ Finset.Icc (-(M : ℤ)) M := by
  rw [Fintype.mem_piFinset]
  intro i
  have hi := hfS hz i
  simp only [EuclideanSpace.equiv, PiLp.continuousLinearEquiv_symm_apply,
    WithLp.ofLp_toLp, Set.mem_Icc] at hi
  rw [le_div_iff₀ hX, div_le_iff₀ hX] at hi
  rw [Finset.mem_Icc]
  have h1 : (-(M : ℤ) : ℝ) ≤ (z i : ℝ) := by push_cast; linarith
  have h2 : (z i : ℝ) ≤ ((M : ℤ) : ℝ) := by push_cast; linarith
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

private lemma volume_real_box {s : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    volume.real {x : CoordinateSpace s | ∀ i, x i ∈ Set.Icc (-R) R} = (2 * R) ^ s := by
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin s → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin s)
  have hset : {x : CoordinateSpace s | ∀ i, x i ∈ Set.Icc (-R) R} =
      (MeasurableEquiv.toLp 2 (Fin s → ℝ)).symm ⁻¹'
        (Set.pi Set.univ fun _ : Fin s ↦ Set.Icc (-R) R) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi]
    rfl
  rw [hset, Measure.real_def,
    hmp.measure_preimage (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet,
    volume_pi, Measure.pi_pi]
  simp [Real.volume_Icc, two_mul, sub_neg_eq_add, ENNReal.toReal_ofReal (by linarith : 0 ≤ R + R)]

private lemma box_measurableSet {s : ℕ} (R : ℝ) :
    MeasurableSet {x : CoordinateSpace s | ∀ i, x i ∈ Set.Icc (-R) R} := by
  have hset : {x : CoordinateSpace s | ∀ i, x i ∈ Set.Icc (-R) R} =
      (EuclideanSpace.equiv (Fin s) ℝ) ⁻¹' (Set.pi Set.univ fun _ : Fin s ↦ Set.Icc (-R) R) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi]
    rfl
  rw [hset]
  exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).preimage
    (EuclideanSpace.equiv (Fin s) ℝ).continuous.measurable

private lemma box_isCompact {s : ℕ} (R : ℝ) :
    IsCompact {x : CoordinateSpace s | ∀ i, x i ∈ Set.Icc (-R) R} := by
  have hset : {x : CoordinateSpace s | ∀ i, x i ∈ Set.Icc (-R) R} =
      (EuclideanSpace.equiv (Fin s) ℝ).symm ''
        (Set.pi Set.univ fun _ : Fin s ↦ Set.Icc (-R) R) := by
    ext x
    constructor
    · intro hx
      refine ⟨EuclideanSpace.equiv (Fin s) ℝ x, ?_,
        (EuclideanSpace.equiv (Fin s) ℝ).symm_apply_apply x⟩
      simp only [Set.mem_univ_pi]
      exact hx
    · rintro ⟨y, hy, rfl⟩ i
      exact hy i trivial
  rw [hset]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (EuclideanSpace.equiv (Fin s) ℝ).symm.continuous

end ResidueHelpers

/-- **General finite residue-class Poisson quadrature** for `CoordinateSpace s → ℂ` (`1 ≤ s`),
summing over any finite box `F_box` containing all residue-class lattice points inside
`tsupport f`. -/
theorem norm_sum_filter_modEq_sub_integral_le_of_subset {s : ℕ} (hs : 1 ≤ s)
    {f : CoordinateSpace s → ℂ} (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f)
    {S : Set (CoordinateSpace s)} (hS : MeasurableSet S) (hS' : volume S ≠ ⊤)
    (hfS : tsupport f ⊆ S) {j : ℕ} (hj : s + 1 ≤ j) {C : ℝ}
    (hC : ∀ p ≤ j, ∀ x, ‖iteratedFDeriv ℝ p f x‖ ≤ C)
    {X : ℝ} (hX : 0 < X) {N : ℕ} (hN : 1 ≤ N) (e : Fin s → ℤ)
    (F_box : Finset (Fin s → ℤ))
    (hF : ∀ z : Fin s → ℤ, (∀ i, z i ≡ e i [ZMOD N]) →
      (EuclideanSpace.equiv (Fin s) ℝ).symm (fun i ↦ (z i : ℝ) / X) ∈ tsupport f → z ∈ F_box) :
    ‖(∑ z ∈ F_box.filter (fun z ↦ ∀ i, z i ≡ e i [ZMOD N]),
          f ((EuclideanSpace.equiv (Fin s) ℝ).symm (fun i ↦ (z i : ℝ) / X))) -
        ((X / N) ^ s : ℝ) • ∫ y, f y‖ ≤
      ((4 * (s : ℝ) * 3 ^ (s - 1)) * 2 ^ j * C * volume.real S) * (N / X) ^ (j - s) := by
  have hh : 0 < (N : ℝ) / X := div_pos (by exact_mod_cast hN) hX
  have hmain := norm_tsum_comp_add_smul_sub_integral_le hs hf hsupp hS hS' hfS hj hC hh
    ((EuclideanSpace.equiv (Fin s) ℝ).symm (fun i ↦ (e i : ℝ) / X))
  have hsum_eq := tsum_lattice_eq_sum_filter_modEq f X hN e F_box
    fun z hz hzs ↦ hF z hz (subset_tsupport f hzs)
  have hexp : ((N : ℝ) / X) ^ (-(s : ℤ)) = (X / N) ^ s := by
    rw [zpow_neg, zpow_natCast, ← inv_pow, inv_div]
  change ‖(∑' m : Fin s → ℤ,
      f ((EuclideanSpace.equiv (Fin s) ℝ).symm (fun i ↦ (e i : ℝ) / X) +
        ((N : ℝ) / X) • latticeVec m)) - (((N : ℝ) / X) ^ (-(s : ℤ))) • ∫ y, f y‖ ≤ _ at hmain
  rw [hsum_eq, hexp] at hmain
  exact hmain

/-- **General finite residue-class Poisson quadrature** for `CoordinateSpace s → ℝ` (`1 ≤ s`),
summing over any finite box `F_box` containing all residue-class lattice points inside
`tsupport f`. -/
theorem abs_sum_filter_modEq_sub_integral_le_of_subset {s : ℕ} (hs : 1 ≤ s)
    {f : CoordinateSpace s → ℝ} (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f)
    {S : Set (CoordinateSpace s)} (hS : MeasurableSet S) (hS' : volume S ≠ ⊤)
    (hfS : tsupport f ⊆ S) {j : ℕ} (hj : s + 1 ≤ j) {C : ℝ}
    (hC : ∀ p ≤ j, ∀ x, ‖iteratedFDeriv ℝ p f x‖ ≤ C)
    {X : ℝ} (hX : 0 < X) {N : ℕ} (hN : 1 ≤ N) (e : Fin s → ℤ)
    (F_box : Finset (Fin s → ℤ))
    (hF : ∀ z : Fin s → ℤ, (∀ i, z i ≡ e i [ZMOD N]) →
      (EuclideanSpace.equiv (Fin s) ℝ).symm (fun i ↦ (z i : ℝ) / X) ∈ tsupport f → z ∈ F_box) :
    |(∑ z ∈ F_box.filter (fun z ↦ ∀ i, z i ≡ e i [ZMOD N]),
          f ((EuclideanSpace.equiv (Fin s) ℝ).symm (fun i ↦ (z i : ℝ) / X))) -
        (X / N) ^ s * ∫ y, f y| ≤
      ((4 * (s : ℝ) * 3 ^ (s - 1)) * 2 ^ j * C * volume.real S) * (N / X) ^ (j - s) := by
  have hh : 0 < (N : ℝ) / X := div_pos (by exact_mod_cast hN) hX
  have hmain := abs_tsum_comp_add_smul_sub_integral_le hs hf hsupp hS hS' hfS hj hC hh
    ((EuclideanSpace.equiv (Fin s) ℝ).symm (fun i ↦ (e i : ℝ) / X))
  have hsum_eq := tsum_lattice_eq_sum_filter_modEq f X hN e F_box
    fun z hz hzs ↦ hF z hz (subset_tsupport f hzs)
  have hexp : ((N : ℝ) / X) ^ (-(s : ℤ)) = (X / N) ^ s := by
    rw [zpow_neg, zpow_natCast, ← inv_pow, inv_div]
  change |(∑' m : Fin s → ℤ,
      f ((EuclideanSpace.equiv (Fin s) ℝ).symm (fun i ↦ (e i : ℝ) / X) +
        ((N : ℝ) / X) • latticeVec m)) - ((N : ℝ) / X) ^ (-(s : ℤ)) * ∫ y, f y| ≤ _ at hmain
  rw [hsum_eq, hexp] at hmain
  exact hmain

/-- **Finite residue-class Poisson quadrature on a closed ball**: when `tsupport f ⊆ closedBall 0 R`
and `tsupport f ⊆ S` (`volume S ≠ ⊤`), summing over the integer cube `[-M, M]^s` with `R * X ≤ M`
approximates `(X / N)^s ∫ f` to order `(N / X) ^ (j - s)`. -/
theorem abs_sum_filter_modEq_sub_integral_le_closedBall {s : ℕ} (hs : 1 ≤ s)
    {f : CoordinateSpace s → ℝ} (hf : ContDiff ℝ ∞ f)
    {R : ℝ} (hfR : tsupport f ⊆ Metric.closedBall 0 R)
    {S : Set (CoordinateSpace s)} (hS : MeasurableSet S) (hS' : volume S ≠ ⊤)
    (hfS : tsupport f ⊆ S) {j : ℕ} (hj : s + 1 ≤ j) {C : ℝ}
    (hC : ∀ p ≤ j, ∀ x, ‖iteratedFDeriv ℝ p f x‖ ≤ C)
    {X : ℝ} (hX : 0 < X) {N : ℕ} (hN : 1 ≤ N) (e : Fin s → ℤ)
    {M : ℕ} (hM : R * X ≤ M) :
    |(∑ z ∈ (Fintype.piFinset fun _ : Fin s ↦ Finset.Icc (-(M : ℤ)) M).filter
          (fun z ↦ ∀ i, z i ≡ e i [ZMOD N]),
          f ((EuclideanSpace.equiv (Fin s) ℝ).symm (fun i ↦ (z i : ℝ) / X))) -
        (X / N) ^ s * ∫ y, f y| ≤
      ((4 * (s : ℝ) * 3 ^ (s - 1)) * 2 ^ j * C * volume.real S) * (N / X) ^ (j - s) := by
  have hsupp : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R)
      ((subset_tsupport f).trans hfR)
  have hfBox : tsupport f ⊆ {x : CoordinateSpace s | ∀ i, x i ∈ Set.Icc (-R) R} := by
    intro x hx
    have hball : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp (hfR hx)
    intro i
    have hi : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    have hi' := abs_le.mp hi
    exact ⟨by linarith, by linarith⟩
  exact abs_sum_filter_modEq_sub_integral_le_of_subset hs hf hsupp hS hS' hfS hj hC hX hN e
    (Fintype.piFinset fun _ : Fin s ↦ Finset.Icc (-(M : ℤ)) M)
    fun z _ hz ↦ filter_modEq_tsupport_box hX hfBox hM z hz

/-- **Finite residue-class Poisson quadrature on a coordinate cube `[-R, R]^s`** (`1 ≤ s`). -/
theorem abs_sum_filter_modEq_sub_integral_le_box {s : ℕ} (hs : 1 ≤ s)
    {f : CoordinateSpace s → ℝ} (hf : ContDiff ℝ ∞ f)
    {R : ℝ} (hR : 0 ≤ R)
    (hfS : tsupport f ⊆ {x : CoordinateSpace s | ∀ i, x i ∈ Set.Icc (-R) R})
    {j : ℕ} (hj : s + 1 ≤ j) {C : ℝ}
    (hC : ∀ p ≤ j, ∀ x, ‖iteratedFDeriv ℝ p f x‖ ≤ C)
    {X : ℝ} (hX : 0 < X) {N : ℕ} (hN : 1 ≤ N) (e : Fin s → ℤ)
    {M : ℕ} (hM : R * X ≤ M) :
    |(∑ z ∈ (Fintype.piFinset fun _ : Fin s ↦ Finset.Icc (-(M : ℤ)) M).filter
          (fun z ↦ ∀ i, z i ≡ e i [ZMOD N]),
          f ((EuclideanSpace.equiv (Fin s) ℝ).symm (fun i ↦ (z i : ℝ) / X))) -
        (X / N) ^ s * ∫ y, f y| ≤
      ((4 * (s : ℝ) * 3 ^ (s - 1)) * 2 ^ j * C * (2 * R) ^ s) * (N / X) ^ (j - s) := by
  let S : Set (CoordinateSpace s) := {x : CoordinateSpace s | ∀ i, x i ∈ Set.Icc (-R) R}
  have hsupp : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact (box_isCompact R) ((subset_tsupport f).trans hfS)
  have hS : MeasurableSet S := box_measurableSet R
  have hS' : volume S ≠ ⊤ := (box_isCompact R).measure_lt_top.ne
  have hmain := abs_sum_filter_modEq_sub_integral_le_of_subset hs hf hsupp hS hS' hfS hj hC hX hN e
    (Fintype.piFinset fun _ : Fin s ↦ Finset.Icc (-(M : ℤ)) M)
    fun z _ hz ↦ filter_modEq_tsupport_box hX hfS hM z hz
  rwa [volume_real_box hR] at hmain

/-- **Coordinate-derivative residue-class Poisson quadrature** on `CoordinateSpace s → ℝ`
(`1 ≤ s`), converting bounds on `TauCeti.coordinateDeriv` up to order `j` into Fréchet
derivative bounds via `TauCeti.norm_iteratedFDeriv_le_sum_coordinateDeriv`. -/
theorem abs_sum_filter_modEq_sub_integral_le_coordinateDeriv {s : ℕ} (hs : 1 ≤ s)
    {f : CoordinateSpace s → ℝ} (hf : ContDiff ℝ ∞ f)
    {R : ℝ} (hR : 0 ≤ R)
    (hfS : tsupport f ⊆ {x : CoordinateSpace s | ∀ i, x i ∈ Set.Icc (-R) R})
    {j : ℕ} (hj : s + 1 ≤ j) {C : ℝ}
    (hC : ∀ α : List (Fin s), α.length ≤ j → ∀ x, ‖coordinateDeriv α f x‖ ≤ C)
    {X : ℝ} (hX : 0 < X) {N : ℕ} (hN : 1 ≤ N) (e : Fin s → ℤ)
    {M : ℕ} (hM : R * X ≤ M) :
    |(∑ z ∈ (Fintype.piFinset fun _ : Fin s ↦ Finset.Icc (-(M : ℤ)) M).filter
          (fun z ↦ ∀ i, z i ≡ e i [ZMOD N]),
          f ((EuclideanSpace.equiv (Fin s) ℝ).symm (fun i ↦ (z i : ℝ) / X))) -
        (X / N) ^ s * ∫ y, f y| ≤
      ((4 * (s : ℝ) * 3 ^ (s - 1)) * 2 ^ j * ((s : ℝ) ^ j * C) * (2 * R) ^ s) *
        (N / X) ^ (j - s) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC [] (Nat.zero_le j) 0)
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hCf : ∀ p ≤ j, ∀ x, ‖iteratedFDeriv ℝ p f x‖ ≤ (s : ℝ) ^ j * C := fun p hp x ↦ by
    calc ‖iteratedFDeriv ℝ p f x‖
        ≤ ∑ r : Fin p → Fin s, ‖coordinateDeriv (List.ofFn r) f x‖ :=
          norm_iteratedFDeriv_le_sum_coordinateDeriv (hf.of_le (mod_cast le_top)) x
      _ ≤ ∑ _r : Fin p → Fin s, C := by
          gcongr with r
          exact hC _ (by simpa using hp) x
      _ = (s : ℝ) ^ p * C := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            nsmul_eq_mul]
          norm_cast
      _ ≤ (s : ℝ) ^ j * C := by gcongr
  exact abs_sum_filter_modEq_sub_integral_le_box hs hf hR hfS hj hCf hX hN e hM

/-- **General `Fin s → ℝ` finite residue-class Poisson quadrature** (`1 ≤ s`) on a cube
`[-R, R]^s`. -/
theorem abs_sum_pi_modEq_sub_integral_le {s : ℕ} (hs : 1 ≤ s)
    {f : (Fin s → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    {R : ℝ} (hR : 0 ≤ R)
    (hfS : tsupport f ⊆ Set.pi Set.univ fun _ : Fin s ↦ Set.Icc (-R) R)
    {j : ℕ} (hj : s + 1 ≤ j) {C : ℝ}
    (hC : ∀ p ≤ j, ∀ x, ‖iteratedFDeriv ℝ p f x‖ ≤ C)
    {X : ℝ} (hX : 0 < X) {N : ℕ} (hN : 1 ≤ N) (e : Fin s → ℤ)
    {M : ℕ} (hM : R * X ≤ M) :
    |(∑ z ∈ (Fintype.piFinset fun _ : Fin s ↦ Finset.Icc (-(M : ℤ)) M).filter
          (fun z ↦ ∀ i, z i ≡ e i [ZMOD N]), f (fun i ↦ (z i : ℝ) / X)) -
        (X / N) ^ s * ∫ y, f y| ≤
      ((4 * (s : ℝ) * 3 ^ (s - 1)) * 2 ^ j * C * (2 * R) ^ s) * (N / X) ^ (j - s) := by
  let L : CoordinateSpace s →L[ℝ] (Fin s → ℝ) :=
    (EuclideanSpace.equiv (Fin s) ℝ : CoordinateSpace s →L[ℝ] (Fin s → ℝ))
  let Lh : CoordinateSpace s ≃ₜ (Fin s → ℝ) := (EuclideanSpace.equiv (Fin s) ℝ).toHomeomorph
  let g : CoordinateSpace s → ℝ := f ∘ L
  have hg : ContDiff ℝ ∞ g := hf.comp L.contDiff
  have htsupp : tsupport g ⊆ {x : CoordinateSpace s | ∀ i, x i ∈ Set.Icc (-R) R} := by
    intro x hx i
    have h1 : tsupport g = Lh ⁻¹' tsupport f := by
      rw [tsupport, Function.support_comp_eq_preimage]
      exact (Lh.preimage_closure (Function.support f)).symm
    rw [h1] at hx
    exact hfS hx i (Set.mem_univ i)
  have hL_norm : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg x)]
    intro i
    exact PiLp.norm_apply_le x i
  have hgC : ∀ p ≤ j, ∀ x, ‖iteratedFDeriv ℝ p g x‖ ≤ C := fun p hp x ↦ by
    have hcomp := L.iteratedFDeriv_comp_right (hf.of_le (mod_cast le_top)) x (i := p) le_rfl
    change ‖iteratedFDeriv ℝ p (f ∘ L) x‖ ≤ C
    rw [hcomp]
    have hprod : ∏ _i : Fin p, ‖L‖ ≤ 1 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_one₀ (norm_nonneg L) hL_norm
    calc ‖(iteratedFDeriv ℝ p f (L x)).compContinuousLinearMap fun _ ↦ L‖
        ≤ ‖iteratedFDeriv ℝ p f (L x)‖ * ∏ _i : Fin p, ‖L‖ :=
          ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ ≤ ‖iteratedFDeriv ℝ p f (L x)‖ * 1 := by gcongr
      _ = ‖iteratedFDeriv ℝ p f (L x)‖ := mul_one _
      _ ≤ C := hC p hp (L x)
  have hint : ∫ y : CoordinateSpace s, g y = ∫ y : (Fin s → ℝ), f y := by
    have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin s → ℝ)).symm volume volume :=
      EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin s)
    exact hmp.integral_comp' f
  have hmain := abs_sum_filter_modEq_sub_integral_le_box hs hg hR htsupp hj hgC hX hN e hM
  rw [hint] at hmain
  refine le_trans (le_of_eq ?_) hmain
  congr 2

/-- **Direct 1D arithmetic-progression Poisson quadrature** for `f : ℝ → ℝ` supported in
`[-R, R]`: summing `f(a / X)` over `a ∈ [-M, M]` with `a ≡ b [ZMOD N]` (`R * X ≤ M`)
approximates `(X / N) ∫ f` with error at most `4 * 2 ^ j * C * (2 * R) * (N / X) ^ (j - 1)`. -/
theorem abs_sum_filter_modEq_sub_integral_le {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    {R : ℝ} (hR : 0 < R) (hfS : tsupport f ⊆ Set.Icc (-R) R)
    {j : ℕ} (hj : 2 ≤ j) {C : ℝ} (hC : ∀ p ≤ j, ∀ x, |iteratedDeriv p f x| ≤ C)
    {X : ℝ} (hX : 0 < X) {N : ℕ} (hN : 1 ≤ N) (b : ℤ)
    {M : ℕ} (hM : R * X ≤ M) :
    |(∑ a ∈ (Finset.Icc (-(M : ℤ)) M).filter (· ≡ b [ZMOD N]), f ((a : ℝ) / X)) -
        (X / N) * ∫ y, f y| ≤
      4 * 2 ^ j * C * (2 * R) * (N / X) ^ (j - 1) := by
  let e₁ : CoordinateSpace 1 ≃ₗᵢ[ℝ] ℝ :=
    { toFun := fun x ↦ x 0
      invFun := fun r ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ r)
      left_inv := fun x ↦ by ext i; fin_cases i; rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      norm_map' := fun x ↦ by
        symm
        rw [EuclideanSpace.norm_eq]
        simp [Finset.univ_unique, Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
        rfl }
  let g : CoordinateSpace 1 → ℝ := f ∘ e₁
  have hg : ContDiff ℝ ∞ g := hf.comp e₁.toContinuousLinearEquiv.contDiff
  have htsupp : tsupport g ⊆ {x : CoordinateSpace 1 | ∀ i, x i ∈ Set.Icc (-R) R} := by
    intro x hx i
    fin_cases i
    have h1 : tsupport g = e₁.toHomeomorph ⁻¹' tsupport f := by
      rw [tsupport, Function.support_comp_eq_preimage]
      exact (e₁.toHomeomorph.preimage_closure (Function.support f)).symm
    rw [h1] at hx
    exact hfS hx
  have hgC : ∀ p ≤ j, ∀ x, ‖iteratedFDeriv ℝ p g x‖ ≤ C := fun p hp x ↦ by
    rw [e₁.norm_iteratedFDeriv_comp_right f x p, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      Real.norm_eq_abs]
    exact hC p hp (e₁ x)
  have hmain := abs_sum_filter_modEq_sub_integral_le_box (s := 1) le_rfl hg hR.le htsupp hj hgC
    hX hN (fun _ ↦ b) hM
  have hint : ∫ y : CoordinateSpace 1, g y = ∫ y : ℝ, f y :=
    e₁.measurePreserving.integral_comp e₁.toHomeomorph.toMeasurableEquiv.measurableEmbedding f
  let eFin : (Fin 1 → ℤ) ≃ ℤ := Equiv.funUnique (Fin 1) ℤ
  have hsum : (∑ z ∈ (Fintype.piFinset fun _ : Fin 1 ↦ Finset.Icc (-(M : ℤ)) M).filter
        (fun z ↦ ∀ i, z i ≡ b [ZMOD N]),
        g ((EuclideanSpace.equiv (Fin 1) ℝ).symm (fun i ↦ (z i : ℝ) / X))) =
      ∑ a ∈ (Finset.Icc (-(M : ℤ)) M).filter (· ≡ b [ZMOD N]), f ((a : ℝ) / X) := by
    refine Finset.sum_nbij eFin ?_ eFin.injective.injOn ?_ fun z _ ↦ ?_
    · intro z hz
      rw [Finset.mem_filter] at hz ⊢
      exact ⟨(Fintype.mem_piFinset.mp hz.1) 0, hz.2 0⟩
    · intro a ha
      rw [Finset.mem_coe, Finset.mem_filter] at ha
      refine ⟨fun _ ↦ a, ?_, rfl⟩
      rw [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset]
      exact ⟨fun _ ↦ ha.1, fun _ ↦ ha.2⟩
    · rfl
  rw [hsum, hint, pow_one, pow_one] at hmain
  simpa using hmain

/-- **Direct 3D arithmetic-progression Poisson quadrature** on `CoordinateSpace 3 → ℝ`: summing
over `z ∈ [-M, M]^3` with `z i ≡ e i [ZMOD N]` (`R * X ≤ M`) approximates `(X / N)^3 ∫ f` with
error at most `108 * 2 ^ j * C * (2 * R) ^ 3 * (N / X) ^ (j - 3)` (`4 ≤ j`). -/
theorem abs_sum_three_modEq_sub_integral_le {f : CoordinateSpace 3 → ℝ} (hf : ContDiff ℝ ∞ f)
    {R : ℝ} (hR : 0 < R)
    (hfS : tsupport f ⊆ {x : CoordinateSpace 3 | ∀ i, x i ∈ Set.Icc (-R) R})
    {j : ℕ} (hj : 4 ≤ j) {C : ℝ} (hC : ∀ p ≤ j, ∀ x, ‖iteratedFDeriv ℝ p f x‖ ≤ C)
    {X : ℝ} (hX : 0 < X) {N : ℕ} (hN : 1 ≤ N) (e : Fin 3 → ℤ)
    {M : ℕ} (hM : R * X ≤ M) :
    |(∑ z ∈ (Fintype.piFinset fun _ : Fin 3 ↦ Finset.Icc (-(M : ℤ)) M).filter
          (fun z ↦ ∀ i, z i ≡ e i [ZMOD N]),
          f ((EuclideanSpace.equiv (Fin 3) ℝ).symm (fun i ↦ (z i : ℝ) / X))) -
        (X / N) ^ 3 * ∫ y, f y| ≤
      108 * 2 ^ j * C * (2 * R) ^ 3 * (N / X) ^ (j - 3) := by
  have hmain := abs_sum_filter_modEq_sub_integral_le_box (s := 3) (by decide) hf hR.le hfS hj hC
    hX hN e hM
  norm_num at hmain
  exact hmain

/-- **Direct 3D arithmetic-progression Poisson quadrature** on `(Fin 3 → ℝ) → ℝ`: summing over
`z ∈ [-M, M]^3` with `z i ≡ e i [ZMOD N]` (`R * X ≤ M`) approximates `(X / N)^3 ∫ f` with error
at most `108 * 2 ^ j * C * (2 * R) ^ 3 * (N / X) ^ (j - 3)` (`4 ≤ j`). -/
theorem abs_sum_three_pi_modEq_sub_integral_le {f : (Fin 3 → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    {R : ℝ} (hR : 0 < R)
    (hfS : tsupport f ⊆ Set.pi Set.univ fun _ : Fin 3 ↦ Set.Icc (-R) R)
    {j : ℕ} (hj : 4 ≤ j) {C : ℝ} (hC : ∀ p ≤ j, ∀ x, ‖iteratedFDeriv ℝ p f x‖ ≤ C)
    {X : ℝ} (hX : 0 < X) {N : ℕ} (hN : 1 ≤ N) (e : Fin 3 → ℤ)
    {M : ℕ} (hM : R * X ≤ M) :
    |(∑ z ∈ (Fintype.piFinset fun _ : Fin 3 ↦ Finset.Icc (-(M : ℤ)) M).filter
          (fun z ↦ ∀ i, z i ≡ e i [ZMOD N]), f (fun i ↦ (z i : ℝ) / X)) -
        (X / N) ^ 3 * ∫ y, f y| ≤
      108 * 2 ^ j * C * (2 * R) ^ 3 * (N / X) ^ (j - 3) := by
  have hmain := abs_sum_pi_modEq_sub_integral_le (s := 3) (by decide) hf hR.le hfS hj hC hX hN e hM
  norm_num at hmain
  exact hmain

/-! ### 3. Smooth Compact Plateau Majorant for `[-A, A]` -/

/-- Existence of a smooth compactly supported unit plateau `φ : ℝ → ℝ` with `0 ≤ φ ≤ 1`,
`tsupport φ ⊆ [-2, 2]`, `φ = 1` on `[-1, 1]`, `2 ≤ ∫ φ ≤ 4`, and uniform bounds on all
iterated derivatives of order `≤ j`. -/
theorem exists_smooth_unit_plateau :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ Set.Icc (-2) 2 ∧ (∀ x, 0 ≤ φ x) ∧ (∀ x, φ x ≤ 1) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, φ x = 1) ∧ 2 ≤ ∫ x, φ x ∧ ∫ x, φ x ≤ 4 ∧
      ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ p ≤ j, ∀ x, |iteratedDeriv p φ x| ≤ C := by
  obtain ⟨φ, hφc, hφnn, hφle1, hφ0, hφ1, hφint⟩ :=
    exists_contDiff_plateau (a := -2) (b := 2) (δ := 1) one_pos
  have hsupp_sub : Function.support φ ⊆ Set.Icc (-2) 2 := fun x hx ↦
    Set.Ioo_subset_Icc_self (by by_contra hn; exact hx (hφ0 x hn))
  have htsupp : tsupport φ ⊆ Set.Icc (-2) 2 := isClosed_Icc.closure_subset_iff.2 hsupp_sub
  have hsupp : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp_sub
  have hint_eq : ∫ x in (-2 : ℝ)..2, φ x = ∫ x : ℝ, φ x := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2)]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ hφ0 x fun hmem ↦
      hx (Set.Ioo_subset_Ioc_self hmem)
  have hint_ge : 2 ≤ ∫ x : ℝ, φ x := by
    rw [← hint_eq]
    linarith
  have hint_le : ∫ x : ℝ, φ x ≤ 4 := by
    have hle_ind : ∀ x : ℝ, φ x ≤ (Set.Ioc (-2 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ)) x := fun x ↦ by
      by_cases hx : x ∈ Set.Ioc (-2 : ℝ) 2
      · simp [hx, hφle1 x]
      · rw [Set.indicator_of_notMem hx]
        exact (hφ0 x fun hmem ↦ hx (Set.Ioo_subset_Ioc_self hmem)).le
    have hind : Integrable ((Set.Ioc (-2 : ℝ) 2).indicator fun _ ↦ (1 : ℝ)) :=
      (integrable_indicator_iff measurableSet_Ioc).2
        (continuousOn_const.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    have hφ_int : Integrable φ := hφc.continuous.integrable_of_hasCompactSupport hsupp
    calc ∫ x : ℝ, φ x
        ≤ ∫ x : ℝ, (Set.Ioc (-2 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ)) x :=
          integral_mono hφ_int hind hle_ind
      _ = 4 := by
          rw [integral_indicator_const _ measurableSet_Ioc, smul_eq_mul, mul_one,
            Measure.real_def, Real.volume_Ioc]
          norm_num
  have hderiv : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ p ≤ j, ∀ x, |iteratedDeriv p φ x| ≤ C := by
    intro j
    obtain ⟨C, hC0, hC⟩ := hsupp.exists_bound_iteratedFDeriv hφc j
    refine ⟨C, hC0, fun p hp x ↦ ?_⟩
    simpa [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] using hC p hp x
  exact ⟨φ, hφc, hsupp, htsupp, hφnn, hφle1,
    fun x hx ↦ hφ1 x (by simp only [Set.mem_Icc] at hx ⊢; constructor <;> linarith),
    hint_ge, hint_le, hderiv⟩

/-- **Smooth-plateau arithmetic-progression counting bound on `[-A, A]`**: for every `k ≥ 2`
there exists `C ≥ 0` (independent of `A`, `N`, `b`) such that the number of integers
`a ∈ [-A, A]` congruent to `b` modulo `N` is at most `4 A / N + C (N / A) ^ (k - 1)`. -/
theorem exists_smooth_plateau_box {k : ℕ} (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {A N : ℕ}, 1 ≤ A → 1 ≤ N → ∀ b : ℤ,
      ∑ _a ∈ (Finset.Icc (-(A : ℤ)) A).filter (· ≡ b [ZMOD N]), (1 : ℝ) ≤
        4 * (A : ℝ) / N + C * ((N : ℝ) / A) ^ (k - 1) := by
  obtain ⟨φ, hφc, _, htsupp, hφnn, _, hφ1, _, hint_le, hderiv⟩ := exists_smooth_unit_plateau
  obtain ⟨D, hD0, hD⟩ := hderiv k
  refine ⟨16 * 2 ^ k * D, by positivity, fun {A N} hA hN b ↦ ?_⟩
  have hApos : (0 : ℝ) < A := by exact_mod_cast hA
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hle_sum :
      ∑ _a ∈ (Finset.Icc (-(A : ℤ)) A).filter (· ≡ b [ZMOD N]), (1 : ℝ) ≤
        ∑ a ∈ (Finset.Icc (-(2 * A : ℤ)) (2 * A)).filter (· ≡ b [ZMOD N]), φ ((a : ℝ) / A) := by
    calc ∑ _a ∈ (Finset.Icc (-(A : ℤ)) A).filter (· ≡ b [ZMOD N]), (1 : ℝ)
        = ∑ a ∈ (Finset.Icc (-(A : ℤ)) A).filter (· ≡ b [ZMOD N]), φ ((a : ℝ) / A) := by
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          have haIcc := (Finset.mem_filter.mp ha).1
          rw [Finset.mem_Icc] at haIcc
          have hmem : (a : ℝ) / A ∈ Set.Icc (-1 : ℝ) 1 := by
            rw [Set.mem_Icc, le_div_iff₀ hApos, div_le_iff₀ hApos]
            constructor
            · calc (-1 : ℝ) * A = ((-(A : ℤ) : ℤ) : ℝ) := by push_cast; ring
                _ ≤ (a : ℝ) := by exact_mod_cast haIcc.1
            · calc (a : ℝ) ≤ ((A : ℤ) : ℝ) := by exact_mod_cast haIcc.2
                _ = 1 * A := by push_cast; ring
          exact (hφ1 _ hmem).symm
      _ ≤ ∑ a ∈ (Finset.Icc (-(2 * A : ℤ)) (2 * A)).filter (· ≡ b [ZMOD N]), φ ((a : ℝ) / A) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ hφnn _
          intro a ha
          rw [Finset.mem_filter] at ha ⊢
          rw [Finset.mem_Icc] at ha ⊢
          exact ⟨⟨by omega, by omega⟩, ha.2⟩
  have h2A : (2 : ℝ) * A ≤ (2 * A : ℕ) := by push_cast; rfl
  have hbox := abs_sum_filter_modEq_sub_integral_le hφc two_pos htsupp hk hD hApos hN b h2A
  have hsub := (abs_le.mp hbox).2
  have hcast : (-((2 * A : ℕ) : ℤ)) = -(2 * A : ℤ) := by push_cast; rfl
  have hcast2 : ((2 * A : ℕ) : ℤ) = (2 * A : ℤ) := by push_cast; rfl
  rw [hcast, hcast2] at hsub
  have hmul : 4 * (2 : ℝ) ^ k * D * (2 * 2) * ((N : ℝ) / A) ^ (k - 1) =
      16 * (2 : ℝ) ^ k * D * ((N : ℝ) / A) ^ (k - 1) := by ring
  rw [hmul] at hsub
  have h1 : ∑ a ∈ (Finset.Icc (-(2 * A : ℤ)) (2 * A)).filter (· ≡ b [ZMOD N]), φ ((a : ℝ) / A) ≤
      ((A : ℝ) / N) * (∫ y, φ y) + 16 * (2 : ℝ) ^ k * D * ((N : ℝ) / A) ^ (k - 1) :=
    sub_le_iff_le_add'.mp hsub
  have hmain_le : ((A : ℝ) / N) * (∫ y, φ y) ≤ 4 * (A : ℝ) / N := by
    calc ((A : ℝ) / N) * ∫ y, φ y ≤ ((A : ℝ) / N) * 4 := by gcongr
      _ = 4 * (A : ℝ) / N := by ring
  exact hle_sum.trans (h1.trans (add_le_add hmain_le le_rfl))

/-! ### 4. Concrete Non-Vacuity Witnesses -/

/-- **1D non-vacuity witness**: the smooth unit plateau `φ` satisfies the hypotheses of
`Fourier.abs_sum_filter_modEq_sub_integral_le` with `R = 2`, `j = 2`, `X = 4`, `N = 2`, `b = 1`,
`M = 8`, yielding a strictly positive integral `2 ≤ ∫ φ ≤ 4` and a concrete finite error bound. -/
theorem witness_smooth_plateau_one_modEq :
    ∃ (φ : ℝ → ℝ) (C : ℝ), 0 ≤ C ∧ 2 ≤ ∫ y, φ y ∧ ∫ y, φ y ≤ 4 ∧
      |(∑ a ∈ (Finset.Icc (-8 : ℤ) 8).filter (· ≡ (1 : ℤ) [ZMOD 2]), φ ((a : ℝ) / 4)) -
          2 * ∫ y, φ y| ≤
        64 * C * ((2 : ℝ) / 4) ^ 1 := by
  obtain ⟨φ, hφc, _, htsupp, _, _, _, hint_ge, hint_le, hderiv⟩ := exists_smooth_unit_plateau
  obtain ⟨C, hC0, hC⟩ := hderiv 2
  have hmain := abs_sum_filter_modEq_sub_integral_le hφc two_pos htsupp (j := 2) le_rfl hC
    (X := 4) (by norm_num) (N := 2) (by decide) 1 (M := 8) (by norm_num)
  refine ⟨φ, C, hC0, hint_ge, hint_le, ?_⟩
  norm_num at hmain ⊢
  linarith

/-- **3D non-vacuity witness**: the 3D tensor-product plateau `x ↦ ∏ i : Fin 3, φ (x i)`
satisfies the hypotheses of `Fourier.abs_sum_three_modEq_sub_integral_le` with `R = 2`, `j = 4`,
`X = 4`, `N = 2`, `e = fun _ ↦ 1`, `M = 8`, yielding a strictly positive integral `8 ≤ ∫ Φ` and
a concrete `108 * 2^4 * C * 4^3 * (2/4)^1` error bound. -/
theorem witness_smooth_plateau_three_modEq :
    ∃ (Φ : CoordinateSpace 3 → ℝ) (C : ℝ), 0 ≤ C ∧ 8 ≤ ∫ y, Φ y ∧
      |(∑ z ∈ (Fintype.piFinset fun _ : Fin 3 ↦ Finset.Icc (-8 : ℤ) 8).filter
            (fun z ↦ ∀ i, z i ≡ (1 : ℤ) [ZMOD 2]),
            Φ ((EuclideanSpace.equiv (Fin 3) ℝ).symm (fun i ↦ (z i : ℝ) / 4))) -
          ((4 : ℝ) / 2) ^ 3 * ∫ y, Φ y| ≤
        108 * 2 ^ 4 * C * (2 * 2) ^ 3 * ((2 : ℝ) / 4) ^ (4 - 3) := by
  obtain ⟨φ, hφc, _, htsupp, _, _, _, hint_ge, _, _⟩ := exists_smooth_unit_plateau
  let Φ : CoordinateSpace 3 → ℝ := fun x ↦ ∏ i : Fin 3, φ (x i)
  have hΦc : ContDiff ℝ ∞ Φ :=
    contDiff_prod fun i _ ↦
      hφc.comp (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).comp
        (EuclideanSpace.equiv (Fin 3) ℝ : CoordinateSpace 3 →L[ℝ] (Fin 3 → ℝ))).contDiff)
  have hΦ_supp_sub : Function.support Φ ⊆ {x : CoordinateSpace 3 | ∀ i, x i ∈ Set.Icc (-2) 2} := by
    intro x hx i
    by_contra hi
    have h0 : φ (x i) = 0 := Function.notMem_support.mp fun hm ↦ hi (htsupp (subset_tsupport φ hm))
    exact hx (Finset.prod_eq_zero (Finset.mem_univ i) h0)
  have hΦ_tsupp : tsupport Φ ⊆ {x : CoordinateSpace 3 | ∀ i, x i ∈ Set.Icc (-2) 2} :=
    (box_isCompact 2).isClosed.closure_subset_iff.2 hΦ_supp_sub
  have hΦ_supp : HasCompactSupport Φ :=
    HasCompactSupport.of_support_subset_isCompact (box_isCompact 2) hΦ_supp_sub
  obtain ⟨C, hC0, hC⟩ := hΦ_supp.exists_bound_iteratedFDeriv hΦc 4
  have hmain := abs_sum_three_modEq_sub_integral_le hΦc two_pos hΦ_tsupp (j := 4) le_rfl hC
    (X := 4) (by norm_num) (N := 2) (by decide) (fun _ ↦ 1) (M := 8) (by norm_num)
  have hint_pos : 8 ≤ ∫ y, Φ y := by
    have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm volume volume :=
      EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
    have hint_eq : ∫ y : CoordinateSpace 3, Φ y = ∫ y : (Fin 3 → ℝ), ∏ i : Fin 3, φ (y i) := by
      simpa [Φ] using hmp.integral_comp' (fun y : Fin 3 → ℝ ↦ ∏ i : Fin 3, φ (y i))
    have hint_prod : (∫ y : (Fin 3 → ℝ), ∏ i : Fin 3, φ (y i)) = (∫ t, φ t) ^ 3 := by
      rw [integral_fintype_prod_volume_eq_pow φ, Fintype.card_fin]
    rw [hint_eq, hint_prod]
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ (∫ t, φ t) ^ 3 := by gcongr
  exact ⟨Φ, C, hC0, hint_pos, hmain⟩

end Fourier
