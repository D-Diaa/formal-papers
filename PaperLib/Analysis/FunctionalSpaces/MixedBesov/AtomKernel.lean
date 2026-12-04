/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Approximation.FaberSchauder.Multivariate
public import PaperLib.Analysis.FunctionalSpaces.MixedBesov.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Fourier.Monomial

/-!
# Periodic Atoms and Univariate Littlewood–Paley Kernel Bounds

Spatial atoms $a_{\mathbf{j}, \mathbf{k}}(x) = \prod_{i=1}^d \psi(2^{j_i} x_i - k_i)$ on the unit
$d$-torus `UnitAddTorus (Fin d) = (ℝ / ℤ)^d`, their exact Fourier coefficients and Littlewood–Paley
tensor factorization, and the 1D Schur bounds for the resulting block kernels via real-line Fourier
decay and discrete summation by parts.

## Main declarations

* `UnitAddTorus.periodicAtomBox`, `UnitAddTorus.periodicAtom`: spatial index box
  $\mathbb{B}_{\mathbf{j}}$ and tensorized periodic atom $a_{\mathbf{j}, \mathbf{k}}$ on
  `UnitAddTorus (Fin d)`, with support localization (`periodicAtom_eq_zero_of_notMem`),
  disjointness (`periodicAtom_mul_eq_zero_of_ne`), continuity (`continuous_periodicAtom`),
  integrability (`integrable_periodicAtom`), and exact Haar integrals (`integral_periodicAtom`,
  `integral_abs_periodicAtom`).
* `UnitAddTorus.realFourier`, `UnitAddTorus.mFourierCoeff_periodicAtom`: real-line Fourier
  transform $\widehat{\psi}$ and exact multivariate Fourier coefficients of periodic atoms.
* `UnitAddTorus.atomBlockKernel1D`, `UnitAddTorus.mixedDyadicBlock_periodicAtom`: univariate
  Littlewood–Paley block kernel of a periodic atom and the tensor factorization of
  `mixedDyadicBlock` applied to a periodic atom.
* `UnitAddTorus.exists_atomBlockKernel1D_schur_bounds`: combined 1D Schur integral and dyadic
  lattice-sum bounds for `atomBlockKernel1D`.
-/

public section
noncomputable section

open MeasureTheory Complex Filter Topology Set
open scoped BigOperators ContDiff ENNReal NNReal

namespace UnitAddTorus

/-! ### 1. Periodic Atoms and Exact Fourier Coefficients -/

section PeriodicAtoms

/-- Product box $\mathbb{B}_{\mathbf{j}} = \prod_{i=1}^d \{0, \dots, 2^{j_i} - 1\}$ of spatial
indices at dyadic level $\mathbf{j} \in \mathbb{N}^d$ (identified with
`PaperLib.FaberSchauder.dyadicIndices` via `periodicAtomBox_eq_dyadicIndices`). -/
def periodicAtomBox {d : ℕ} (j : Fin d → ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun i ↦ Finset.range (2 ^ (j i))

/-- Definitional unfolding of `UnitAddTorus.periodicAtomBox`. -/
theorem periodicAtomBox_def {d : ℕ} (j : Fin d → ℕ) :
    periodicAtomBox j = Fintype.piFinset fun i ↦ Finset.range (2 ^ (j i)) := by rfl

@[simp, grind =]
theorem mem_periodicAtomBox {d : ℕ} {j k : Fin d → ℕ} :
    k ∈ periodicAtomBox j ↔ ∀ i : Fin d, k i < 2 ^ (j i) := by simp [periodicAtomBox_def]

/-- Cardinality of `periodicAtomBox j`: $|\mathbb{B}_{\mathbf{j}}| = 2^{|\mathbf{j}|_1}$. -/
theorem card_periodicAtomBox {d : ℕ} (j : Fin d → ℕ) :
    (periodicAtomBox j).card = 2 ^ (∑ i : Fin d, j i) := by
  rw [periodicAtomBox_def, Fintype.card_piFinset]
  simp only [Finset.card_range, Finset.prod_pow_eq_pow_sum]

/-- Identification of `periodicAtomBox j` with `PaperLib.FaberSchauder.dyadicIndices` on
`ℕ`-levels. -/
theorem periodicAtomBox_eq_dyadicIndices {d : ℕ} (j : Fin d → ℕ) :
    periodicAtomBox j = PaperLib.FaberSchauder.dyadicIndices (fun i ↦ (j i : ℤ)) := by
  ext k
  simp [mem_periodicAtomBox, PaperLib.FaberSchauder.mem_dyadicIndices,
    PaperLib.FaberSchauder.dyadicCard_def]

/-- Tensorized periodic atom
$a_{\mathbf{j}, \mathbf{k}}(x) = \prod_{i=1}^d \psi(2^{j_i} x_i - k_i)$ on `UnitAddTorus (Fin d)`
evaluated via the canonical coordinate representatives in $[0, 1)$. -/
def periodicAtom {d : ℕ} (ψ : ℝ → ℝ) (j k : Fin d → ℕ) (x : UnitAddTorus (Fin d)) : ℝ :=
  ∏ i : Fin d, ψ ((2 : ℝ) ^ (j i) * (AddCircle.equivIco (1 : ℝ) 0 (x i) : ℝ) - (k i : ℝ))

/-- Definitional unfolding of `UnitAddTorus.periodicAtom`. -/
theorem periodicAtom_def {d : ℕ} (ψ : ℝ → ℝ) (j k : Fin d → ℕ) (x : UnitAddTorus (Fin d)) :
    periodicAtom ψ j k x =
      ∏ i : Fin d, ψ ((2 : ℝ) ^ (j i) * (AddCircle.equivIco (1 : ℝ) 0 (x i) : ℝ) - (k i : ℝ)) := by
  rfl

@[simp]
theorem periodicAtom_zero_left {d : ℕ} [NeZero d] (j k : Fin d → ℕ) (x : UnitAddTorus (Fin d)) :
    periodicAtom 0 j k x = 0 := by
  rw [periodicAtom_def]
  exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, NeZero.pos d⟩) rfl

private def periodicAtom1D (ψ : ℝ → ℝ) (j k : ℕ) (y : UnitAddCircle) : ℝ :=
  ψ ((2 : ℝ) ^ j * (AddCircle.equivIco (1 : ℝ) 0 y : ℝ) - (k : ℝ))

private lemma periodicAtom1D_eq_zero_of_notMem {ψ : ℝ → ℝ} (hsupp : tsupport ψ ⊆ Ioo (0 : ℝ) 1)
    {j k : ℕ} {t : ℝ}
    (ht : t ∉ Ico ((k : ℝ) / (2 : ℝ) ^ j) (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ j)) :
    ψ ((2 : ℝ) ^ j * t - (k : ℝ)) = 0 := by
  by_contra hne
  have hm := hsupp (subset_tsupport ψ hne); have hp : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  exact ht ⟨(div_le_iff₀ hp).mpr (by linarith [hm.1]),
    (lt_div_iff₀ hp).mpr (by push_cast; linarith [hm.2])⟩

private lemma periodicAtom1D_eq_zero_of_notMem_Ioo {ψ : ℝ → ℝ} (hsupp : tsupport ψ ⊆ Ioo (0 : ℝ) 1)
    {j k : ℕ} (hk : k < 2 ^ j) {t : ℝ} (ht : t ∉ Ioo (0 : ℝ) 1) :
    ψ ((2 : ℝ) ^ j * t - (k : ℝ)) = 0 := by
  by_contra hne
  have hm := hsupp (subset_tsupport ψ hne); have hp : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have hk1 : (k : ℝ) + 1 ≤ (2 : ℝ) ^ j := by exact_mod_cast Nat.succ_le_of_lt hk
  exact ht ⟨by nlinarith [hm.1, Nat.cast_nonneg (α := ℝ) k], by nlinarith [hm.2]⟩

/-- If $\mathrm{supp}(\psi) \subset (0, 1)$, then `periodicAtom ψ j k x = 0` whenever some
coordinate representative of `x` lies outside $[k_i 2^{-j_i}, (k_i + 1) 2^{-j_i})$. -/
theorem periodicAtom_eq_zero_of_notMem {d : ℕ} {ψ : ℝ → ℝ} (hsupp : tsupport ψ ⊆ Ioo (0 : ℝ) 1)
    {j k : Fin d → ℕ} {x : UnitAddTorus (Fin d)}
    (hx : ∃ i : Fin d, (AddCircle.equivIco (1 : ℝ) 0 (x i) : ℝ) ∉
      Ico ((k i : ℝ) / (2 : ℝ) ^ (j i)) (((k i + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (j i))) :
    periodicAtom ψ j k x = 0 := by
  obtain ⟨i, hi⟩ := hx; rw [periodicAtom_def]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (periodicAtom1D_eq_zero_of_notMem hsupp hi)

/-- Distinct periodic atoms at the same dyadic level `j` have pointwise disjoint supports. -/
theorem periodicAtom_mul_eq_zero_of_ne {d : ℕ} {ψ : ℝ → ℝ} (hsupp : tsupport ψ ⊆ Ioo (0 : ℝ) 1)
    {j k₁ k₂ : Fin d → ℕ} (hne : k₁ ≠ k₂) (x : UnitAddTorus (Fin d)) :
    periodicAtom ψ j k₁ x * periodicAtom ψ j k₂ x = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, k₁ i ≠ k₂ i := by by_contra h; push Not at h; exact hne (funext h)
  let t : ℝ := (AddCircle.equivIco (1 : ℝ) 0 (x i) : ℝ)
  by_cases ht1 : t ∈ Ico ((k₁ i : ℝ) / (2 : ℝ) ^ (j i)) (((k₁ i + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (j i))
  · have ht2 : t ∉ Ico ((k₂ i : ℝ) / (2 : ℝ) ^ (j i))
        (((k₂ i + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (j i)) := fun h2 ↦ by
      have hp : (0 : ℝ) < (2 : ℝ) ^ (j i) := by positivity
      have h1l := (div_le_iff₀ hp).mp ht1.1; have h1u := (lt_div_iff₀ hp).mp ht1.2
      have h2l := (div_le_iff₀ hp).mp h2.1; have h2u := (lt_div_iff₀ hp).mp h2.2
      push_cast at h1u h2u
      rcases lt_or_gt_of_ne hi with hlt | hgt
      · linarith [show (k₁ i : ℝ) + 1 ≤ k₂ i by exact_mod_cast Nat.succ_le_of_lt hlt]
      · linarith [show (k₂ i : ℝ) + 1 ≤ k₁ i by exact_mod_cast Nat.succ_le_of_lt hgt]
    rw [periodicAtom_eq_zero_of_notMem hsupp ⟨i, ht2⟩, mul_zero]
  · rw [periodicAtom_eq_zero_of_notMem hsupp ⟨i, ht1⟩, zero_mul]

private lemma equivIco_of_mem_Ico_int {t : ℝ} {m : ℤ} (h1 : (m : ℝ) ≤ t) (h2 : t < (m : ℝ) + 1) :
    (AddCircle.equivIco (1 : ℝ) 0 (t : UnitAddCircle) : ℝ) = t - (m : ℝ) := by
  have hcoe : (((t - (m : ℝ)) : ℝ) : UnitAddCircle) = (t : UnitAddCircle) := by
    rw [QuotientAddGroup.eq]; exact ⟨m, by simp⟩
  rw [← hcoe,
    AddCircle.equivIco_coe_of_mem (⟨by linarith, by linarith⟩ : t - (m : ℝ) ∈ Ico 0 (0 + 1))]

private lemma continuous_periodicAtom1D {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hsupp : tsupport ψ ⊆ Ioo (0 : ℝ) 1) {j k : ℕ} (hk : k < 2 ^ j) :
    Continuous (periodicAtom1D ψ j k) := by
  rw [(QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1 : ℝ))).continuous_iff]
  refine continuous_iff_continuousAt.mpr fun t₀ ↦ ?_
  let m : ℤ := ⌊t₀⌋
  by_cases hInt : (m : ℝ) = t₀
  · rcases Metric.isOpen_iff.mp (isClosed_tsupport ψ).isOpen_compl 0
      (fun h ↦ by linarith [(hsupp h).1]) with ⟨δ₁, hδ₁p, hδ₁⟩
    rcases Metric.isOpen_iff.mp (isClosed_tsupport ψ).isOpen_compl 1
      (fun h ↦ by linarith [(hsupp h).2]) with ⟨δ₂, hδ₂p, hδ₂⟩
    have h2jp : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    let ε : ℝ := min (min δ₁ δ₂ / (2 : ℝ) ^ j) (1 / (2 * (2 : ℝ) ^ j))
    have hεp : 0 < ε := lt_min (div_pos (lt_min hδ₁p hδ₂p) h2jp) (by positivity)
    have h2jε : (2 : ℝ) ^ j * ε < 1 := by
      have h1 := mul_le_mul_of_nonneg_left
        (min_le_right (min δ₁ δ₂ / (2 : ℝ) ^ j) (1 / (2 * (2 : ℝ) ^ j))) h2jp.le
      have h2 : (2 : ℝ) ^ j * (1 / (2 * (2 : ℝ) ^ j)) = 1 / 2 := by field_simp
      linarith
    have hε1 : ε < 1 := by nlinarith [show (1 : ℝ) ≤ (2 : ℝ) ^ j from one_le_pow₀ (by norm_num)]
    have hδb : (2 : ℝ) ^ j * ε ≤ min δ₁ δ₂ :=
      (mul_le_mul_of_nonneg_left (min_le_left _ _) h2jp.le).trans_eq (mul_div_cancel₀ _ h2jp.ne')
    have hev : (fun t : ℝ ↦ periodicAtom1D ψ j k (t : UnitAddCircle)) =ᶠ[𝓝 t₀] fun _ ↦ 0 :=
      Filter.eventually_of_mem (Ioo_mem_nhds (a := (m : ℝ) - ε) (b := (m : ℝ) + ε)
        (by linarith) (by linarith)) fun t ht ↦ by
        dsimp only [periodicAtom1D]
        by_cases htm : (m : ℝ) ≤ t
        · rw [equivIco_of_mem_Ico_int htm (by linarith [ht.2])]
          by_cases hk0 : k = 0
          · subst hk0; refine image_eq_zero_of_notMem_tsupport (hδ₁ ?_)
            rw [Metric.mem_ball, Real.dist_eq, Nat.cast_zero, sub_zero, sub_zero,
              abs_of_nonneg (by nlinarith)]
            nlinarith [ht.2, min_le_left δ₁ δ₂]
          · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
            by_contra hne; nlinarith [(hsupp (subset_tsupport ψ hne)).1, ht.2]
        · push Not at htm
          rw [equivIco_of_mem_Ico_int (m := m - 1) (by push_cast; linarith [ht.1])
            (by push_cast; linarith)]
          by_cases hktop : k + 1 = 2 ^ j
          · have hkcast : (k : ℝ) = (2 : ℝ) ^ j - 1 := by
              have : ((k + 1 : ℕ) : ℝ) = ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast hktop
              push_cast at this; linarith
            rw [show (2 : ℝ) ^ j * (t - ((m - 1 : ℤ) : ℝ)) - (k : ℝ) =
                1 - (2 : ℝ) ^ j * ((m : ℝ) - t) by push_cast; rw [hkcast]; ring]
            refine image_eq_zero_of_notMem_tsupport (hδ₂ ?_)
            rw [Metric.mem_ball, Real.dist_eq, show 1 - (2 : ℝ) ^ j * ((m : ℝ) - t) - 1 =
              -((2 : ℝ) ^ j * ((m : ℝ) - t)) by ring, abs_neg, abs_of_pos (by nlinarith)]
            nlinarith [ht.1, min_le_right δ₁ δ₂]
          · have hk_le : (k : ℝ) + 2 ≤ (2 : ℝ) ^ j := by exact_mod_cast (by omega : k + 2 ≤ 2 ^ j)
            by_contra hne; have hlt := (hsupp (subset_tsupport ψ hne)).2
            have : (2 : ℝ) ^ j * (t - ((m - 1 : ℤ) : ℝ)) =
                (2 : ℝ) ^ j - (2 : ℝ) ^ j * ((m : ℝ) - t) := by push_cast; ring
            nlinarith [ht.1]
    exact continuousAt_const.congr hev.symm
  · have hev : (fun t : ℝ ↦ periodicAtom1D ψ j k (t : UnitAddCircle)) =ᶠ[𝓝 t₀]
        fun t : ℝ ↦ ψ ((2 : ℝ) ^ j * (t - (m : ℝ)) - (k : ℝ)) :=
      Filter.eventually_of_mem (Ioo_mem_nhds (lt_of_le_of_ne (Int.floor_le t₀) hInt)
        (Int.lt_floor_add_one t₀)) fun t ht ↦ by
        dsimp only [periodicAtom1D]; rw [equivIco_of_mem_Ico_int ht.1.le ht.2]
    exact (hψ.comp (by fun_prop)).continuousAt.congr hev.symm

/-- Every periodic atom $a_{\mathbf{j}, \mathbf{k}}$ with continuous compactly supported mother atom
$\psi$ (`tsupport ψ ⊆ (0, 1)`) and $\mathbf{k} \in \mathbb{B}_{\mathbf{j}}$ is continuous. -/
theorem continuous_periodicAtom {d : ℕ} {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hsupp : tsupport ψ ⊆ Ioo (0 : ℝ) 1) {j k : Fin d → ℕ} (hk : k ∈ periodicAtomBox j) :
    Continuous (periodicAtom ψ j k) := by
  rw [show periodicAtom ψ j k = fun x ↦ ∏ i : Fin d, periodicAtom1D ψ (j i) (k i) (x i) from
    funext fun x ↦ periodicAtom_def ψ j k x]
  have hfac : ∀ i : Fin d, Continuous (fun x : UnitAddTorus (Fin d) ↦
      periodicAtom1D ψ (j i) (k i) (x i)) := fun i ↦
    (continuous_periodicAtom1D hψ hsupp (mem_periodicAtomBox.mp hk i)).comp (continuous_apply i)
  fun_prop

/-- Every continuous periodic atom is Haar-integrable on `UnitAddTorus (Fin d)`. -/
theorem integrable_periodicAtom {d : ℕ} {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hsupp : tsupport ψ ⊆ Ioo (0 : ℝ) 1) {j k : Fin d → ℕ} (hk : k ∈ periodicAtomBox j) :
    Integrable (periodicAtom ψ j k) volume :=
  (continuous_periodicAtom hψ hsupp hk).integrable_of_hasCompactSupport (.of_compactSpace _)

private lemma integral_periodicAtom1D {ψ : ℝ → ℝ} (hsupp : tsupport ψ ⊆ Ioo (0 : ℝ) 1)
    {j k : ℕ} (hk : k < 2 ^ j) :
    ∫ y : UnitAddCircle, periodicAtom1D ψ j k y = (2 : ℝ) ^ (-(j : ℤ)) * ∫ u : ℝ, ψ u := by
  rw [← UnitAddCircle.integral_preimage 0, zero_add, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo (g := fun t : ℝ ↦ ψ ((2 : ℝ) ^ j * t - (k : ℝ)))
      fun t ht ↦ by
        dsimp only [periodicAtom1D]
        rw [AddCircle.equivIco_coe_of_mem (⟨ht.1.le, by linarith [ht.2]⟩ : t ∈ Ico 0 (0 + 1))],
    ← integral_indicator measurableSet_Ioo,
    show Set.indicator (Ioo (0 : ℝ) 1) (fun t : ℝ ↦ ψ ((2 : ℝ) ^ j * t - (k : ℝ))) =
        fun t : ℝ ↦ ψ ((2 : ℝ) ^ j * t - (k : ℝ)) by
      funext t; by_cases ht : t ∈ Ioo (0 : ℝ) 1
      · rw [Set.indicator_of_mem ht]
      · rw [Set.indicator_of_notMem ht, periodicAtom1D_eq_zero_of_notMem_Ioo hsupp hk ht],
    Measure.integral_comp_mul_left (fun u : ℝ ↦ ψ (u - (k : ℝ))) ((2 : ℝ) ^ j),
    integral_sub_right_eq_self ψ (k : ℝ), smul_eq_mul,
    abs_of_pos (by positivity : (0 : ℝ) < ((2 : ℝ) ^ j)⁻¹), zpow_neg, zpow_natCast]

/-- Exact Haar integral of a periodic atom on `UnitAddTorus (Fin d)`. -/
theorem integral_periodicAtom {d : ℕ} {ψ : ℝ → ℝ} (hsupp : tsupport ψ ⊆ Ioo (0 : ℝ) 1)
    {j k : Fin d → ℕ} (hk : k ∈ periodicAtomBox j) :
    ∫ x : UnitAddTorus (Fin d), periodicAtom ψ j k x =
      (2 : ℝ) ^ (-(∑ i : Fin d, (j i : ℤ))) * (∫ u : ℝ, ψ u) ^ d := by
  change ∫ x : Fin d → UnitAddCircle, periodicAtom ψ j k x = _
  rw [show (fun x : Fin d → UnitAddCircle ↦ periodicAtom ψ j k x) =
      fun x ↦ ∏ i : Fin d, periodicAtom1D ψ (j i) (k i) (x i) from
      funext fun x ↦ periodicAtom_def ψ j k x,
    MeasureTheory.integral_fintype_prod_volume_eq_prod]
  simp_rw [fun i ↦ integral_periodicAtom1D hsupp (mem_periodicAtomBox.mp hk i)]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1; simp only [zpow_neg, zpow_natCast, Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum,
    ← Nat.cast_sum]

/-- Exact $L^1$ norm (Haar integral of absolute value) of a periodic atom on
`UnitAddTorus (Fin d)`. -/
theorem integral_abs_periodicAtom {d : ℕ} {ψ : ℝ → ℝ} (hsupp : tsupport ψ ⊆ Ioo (0 : ℝ) 1)
    {j k : Fin d → ℕ} (hk : k ∈ periodicAtomBox j) :
    ∫ x : UnitAddTorus (Fin d), |periodicAtom ψ j k x| =
      (2 : ℝ) ^ (-(∑ i : Fin d, (j i : ℤ))) * (∫ u : ℝ, |ψ u|) ^ d := by
  have hsupp_abs : tsupport (fun u : ℝ ↦ |ψ u|) ⊆ Ioo (0 : ℝ) 1 := by
    refine (closure_mono fun u hu ↦ ?_).trans hsupp
    simpa [Function.mem_support] using hu
  have heq : (fun x : UnitAddTorus (Fin d) ↦ |periodicAtom ψ j k x|) =
      periodicAtom (fun u ↦ |ψ u|) j k := by
    funext x; rw [periodicAtom_def, periodicAtom_def, Finset.abs_prod]
  rw [heq, integral_periodicAtom hsupp_abs hk]

/-- Real-line Fourier transform $\widehat{\psi}(\eta) = \int_{\mathbb{R}} \psi(u)
e^{-2\pi i \eta u}\,du$ of a real-valued function $\psi : \mathbb{R} \to \mathbb{R}$
(the real-to-complex specialization of the standard $e^{-2\pi i \eta u}$ Fourier integral). -/
def realFourier (ψ : ℝ → ℝ) (η : ℝ) : ℂ :=
  ∫ u : ℝ, (ψ u : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (η : ℂ) * (u : ℂ)))

/-- Definitional unfolding of `UnitAddTorus.realFourier`. -/
theorem realFourier_def (ψ : ℝ → ℝ) (η : ℝ) :
    realFourier ψ η =
      ∫ u : ℝ, (ψ u : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (η : ℂ) * (u : ℂ))) := by rfl

@[simp]
theorem realFourier_zero (η : ℝ) : realFourier 0 η = 0 := by simp [realFourier_def]

private lemma fourierCoeff_periodicAtom1D {ψ : ℝ → ℝ} (hsupp : tsupport ψ ⊆ Ioo (0 : ℝ) 1)
    {j k : ℕ} (hk : k < 2 ^ j) (m : ℤ) :
    ∫ y : UnitAddCircle, fourier (-m) y * (periodicAtom1D ψ j k y : ℂ) =
      ((2 : ℝ) ^ (-(j : ℤ)) : ℂ) *
        fourier (-m) ((((k : ℝ) * (2 : ℝ) ^ (-(j : ℤ))) : ℝ) : UnitAddCircle) *
        realFourier ψ ((m : ℝ) * (2 : ℝ) ^ (-(j : ℤ))) := by
  rw [← UnitAddCircle.integral_preimage 0, zero_add, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo
      (g := fun t : ℝ ↦ Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ))) *
        (ψ ((2 : ℝ) ^ j * t - (k : ℝ)) : ℂ)) fun t ht ↦ by
      rw [fourier_coe_apply, Int.cast_neg,
        show 2 * ↑Real.pi * Complex.I * -(m : ℂ) * ↑t / ↑(1 : ℝ) =
          -(2 * ↑Real.pi * Complex.I * ↑m * ↑t) by push_cast; ring]
      congr 1; dsimp only [periodicAtom1D]
      rw [AddCircle.equivIco_coe_of_mem (⟨ht.1.le, by linarith [ht.2]⟩ : t ∈ Ico 0 (0 + 1))],
    ← integral_indicator measurableSet_Ioo,
    show Set.indicator (Ioo (0 : ℝ) 1)
        (fun t : ℝ ↦ Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ))) *
          (ψ ((2 : ℝ) ^ j * t - (k : ℝ)) : ℂ)) =
        fun t : ℝ ↦ Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ))) *
          (ψ ((2 : ℝ) ^ j * t - (k : ℝ)) : ℂ) by
      funext t; by_cases ht : t ∈ Ioo (0 : ℝ) 1
      · rw [Set.indicator_of_mem ht]
      · rw [Set.indicator_of_notMem ht, periodicAtom1D_eq_zero_of_notMem_Ioo hsupp hk ht]; simp]
  have hfun : (fun t : ℝ ↦ Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ))) *
      (ψ ((2 : ℝ) ^ j * t - (k : ℝ)) : ℂ)) =
      fun t : ℝ ↦ Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) *
        (((2 : ℝ) ^ (-(j : ℤ)) : ℝ) : ℂ) * (((2 : ℝ) ^ j * t : ℝ) : ℂ))) *
        (ψ ((2 : ℝ) ^ j * t - (k : ℝ)) : ℂ) := by
    funext t; congr 2; rw [mul_assoc (2 * ↑Real.pi * Complex.I * ↑m)]
    congr 1; rw [← Complex.ofReal_mul]; congr 1
    rw [zpow_neg, zpow_natCast, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  rw [hfun, Measure.integral_comp_mul_left
      (fun v : ℝ ↦ Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) *
        (((2 : ℝ) ^ (-(j : ℤ)) : ℝ) : ℂ) * (v : ℂ))) * (ψ (v - (k : ℝ)) : ℂ)) ((2 : ℝ) ^ j),
    Complex.real_smul, abs_of_pos (by positivity : (0 : ℝ) < ((2 : ℝ) ^ j)⁻¹),
    ← integral_add_right_eq_self _ (k : ℝ)]
  have hshift : (fun v : ℝ ↦ Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) *
      (((2 : ℝ) ^ (-(j : ℤ)) : ℝ) : ℂ) * ((v + (k : ℝ) : ℝ) : ℂ))) *
      (ψ (v + (k : ℝ) - (k : ℝ)) : ℂ)) =
      fun v : ℝ ↦ fourier (-m) ((((k : ℝ) * (2 : ℝ) ^ (-(j : ℤ))) : ℝ) : UnitAddCircle) *
        ((ψ v : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I *
          (((m : ℝ) * (2 : ℝ) ^ (-(j : ℤ)) : ℝ) : ℂ) * (v : ℂ)))) := by
    funext v; rw [add_sub_cancel_right, fourier_coe_apply, Int.cast_neg,
      show -(2 * ↑Real.pi * Complex.I * ↑m * (((2 : ℝ) ^ (-(j : ℤ)) : ℝ) : ℂ) *
        ((v + (k : ℝ) : ℝ) : ℂ)) =
      2 * ↑Real.pi * Complex.I * -(m : ℂ) * ((((k : ℝ) * (2 : ℝ) ^ (-(j : ℤ))) : ℝ) : ℂ) /
        ↑(1 : ℝ) +
      -(2 * ↑Real.pi * Complex.I * (((m : ℝ) * (2 : ℝ) ^ (-(j : ℤ)) : ℝ) : ℂ) * ↑v) by
        push_cast; ring, Complex.exp_add]; ring
  rw [hshift, integral_const_mul, ← realFourier_def, ← mul_assoc]
  congr 2; rw [zpow_neg, zpow_natCast]; push_cast; rfl

/-- Exact multivariate Fourier coefficients of a periodic atom on `UnitAddTorus (Fin d)`. -/
theorem mFourierCoeff_periodicAtom {d : ℕ} {ψ : ℝ → ℝ} (hsupp : tsupport ψ ⊆ Ioo (0 : ℝ) 1)
    {j k : Fin d → ℕ} (hk : k ∈ periodicAtomBox j) (m : Fin d → ℤ) :
    mFourierCoeff (fun x : UnitAddTorus (Fin d) ↦ (periodicAtom ψ j k x : ℂ)) m =
      ∏ i : Fin d, (((2 : ℝ) ^ (-(j i : ℤ)) : ℂ) *
        fourier (-(m i)) ((((k i : ℝ) * (2 : ℝ) ^ (-(j i : ℤ))) : ℝ) : UnitAddCircle) *
        realFourier ψ ((m i : ℝ) * (2 : ℝ) ^ (-(j i : ℤ)))) := by
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  change ∫ x : Fin d → UnitAddCircle, mFourier (-m) x • (periodicAtom ψ j k x : ℂ) = _
  have hfun : (fun x : Fin d → UnitAddCircle ↦
      mFourier (-m) x • (periodicAtom ψ j k x : ℂ)) =
      fun x ↦ ∏ i : Fin d, (fourier (-(m i)) (x i) * (periodicAtom1D ψ (j i) (k i) (x i) : ℂ)) := by
    funext x; rw [smul_eq_mul, periodicAtom_def, Complex.ofReal_prod]
    change (∏ i : Fin d, fourier (-m i) (x i)) * _ = _; rw [← Finset.prod_mul_distrib]; rfl
  rw [hfun, MeasureTheory.integral_fintype_prod_volume_eq_prod
    (fun i (y : UnitAddCircle) ↦ fourier (-(m i)) y * (periodicAtom1D ψ (j i) (k i) y : ℂ))]
  exact Finset.prod_congr rfl fun i _ ↦
    fourierCoeff_periodicAtom1D hsupp (mem_periodicAtomBox.mp hk i) (m i)

/-- Univariate Littlewood–Paley block kernel of a periodic atom at frequency level `n` and spatial
scale `j`. -/
def atomBlockKernel1D (φ : ℕ → ℝ → ℝ) (ψ : ℝ → ℝ) (n j : ℕ) (y : UnitAddCircle) : ℂ :=
  ((2 : ℝ) ^ (-(j : ℤ)) : ℂ) *
    ∑ ν ∈ Finset.Icc (-(2 ^ (n + 1) : ℤ)) (2 ^ (n + 1) : ℤ),
      (φ n (ν : ℝ) : ℂ) * realFourier ψ ((ν : ℝ) * (2 : ℝ) ^ (-(j : ℤ))) * fourier ν y

/-- Definitional unfolding of `UnitAddTorus.atomBlockKernel1D`. -/
theorem atomBlockKernel1D_def (φ : ℕ → ℝ → ℝ) (ψ : ℝ → ℝ) (n j : ℕ) (y : UnitAddCircle) :
    atomBlockKernel1D φ ψ n j y =
      ((2 : ℝ) ^ (-(j : ℤ)) : ℂ) *
        ∑ ν ∈ Finset.Icc (-(2 ^ (n + 1) : ℤ)) (2 ^ (n + 1) : ℤ),
          (φ n (ν : ℝ) : ℂ) * realFourier ψ ((ν : ℝ) * (2 : ℝ) ^ (-(j : ℤ))) * fourier ν y := by
  rfl

@[simp]
theorem atomBlockKernel1D_zero_right (φ : ℕ → ℝ → ℝ) (n j : ℕ) (y : UnitAddCircle) :
    atomBlockKernel1D φ 0 n j y = 0 := by simp [atomBlockKernel1D_def]

/-- Continuity of the univariate Littlewood–Paley atom block kernel. -/
@[fun_prop]
theorem continuous_atomBlockKernel1D (φ : ℕ → ℝ → ℝ) (ψ : ℝ → ℝ) (n j : ℕ) :
    Continuous (atomBlockKernel1D φ ψ n j) := by
  rw [show atomBlockKernel1D φ ψ n j = fun y ↦ ((2 : ℝ) ^ (-(j : ℤ)) : ℂ) *
      ∑ ν ∈ Finset.Icc (-(2 ^ (n + 1) : ℤ)) (2 ^ (n + 1) : ℤ),
        (φ n (ν : ℝ) : ℂ) * realFourier ψ ((ν : ℝ) * (2 : ℝ) ^ (-(j : ℤ))) *
          fourier ν y from funext (atomBlockKernel1D_def φ ψ n j)]
  fun_prop

/-- Tensor factorization of `mixedDyadicBlock` applied to a periodic atom. -/
theorem mixedDyadicBlock_periodicAtom {d : ℕ} (φ : ℕ → ℝ → ℝ) {ψ : ℝ → ℝ}
    (hsupp : tsupport ψ ⊆ Ioo (0 : ℝ) 1) (m : Fin d → ℕ) {j k : Fin d → ℕ}
    (hk : k ∈ periodicAtomBox j) (x : UnitAddTorus (Fin d)) :
    mixedDyadicBlock φ m (fun z ↦ (periodicAtom ψ j k z : ℂ)) x =
      ∏ i : Fin d, atomBlockKernel1D φ ψ (m i) (j i)
        (x i - ((((k i : ℝ) * (2 : ℝ) ^ (-(j i : ℤ))) : ℝ) : UnitAddCircle)) := by
  rw [mixedDyadicBlock_apply, mixedFreqBox_def]
  have hmF : ∀ (ν : Fin d → ℤ), mFourier ν x = ∏ i : Fin d, fourier (ν i) (x i) := fun _ ↦ rfl
  simp_rw [mFourierCoeff_periodicAtom hsupp hk, hmF, ← Finset.prod_mul_distrib]
  rw [← Finset.prod_univ_sum
    (t := fun i ↦ Finset.Icc (-(2 ^ (m i + 1) : ℤ)) (2 ^ (m i + 1) : ℤ))
    (f := fun i ν ↦ ((2 : ℝ) ^ (-(j i : ℤ)) : ℂ) *
      fourier (-ν) ((((k i : ℝ) * (2 : ℝ) ^ (-(j i : ℤ))) : ℝ) : UnitAddCircle) *
      realFourier ψ ((ν : ℝ) * (2 : ℝ) ^ (-(j i : ℤ))) * (φ (m i) (ν : ℝ) : ℂ) *
      fourier ν (x i))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [atomBlockKernel1D_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun ν _ ↦ ?_
  have hchar : fourier (-ν) ((((k i : ℝ) * (2 : ℝ) ^ (-(j i : ℤ))) : ℝ) : UnitAddCircle) *
      fourier ν (x i) =
      fourier ν (x i - ((((k i : ℝ) * (2 : ℝ) ^ (-(j i : ℤ))) : ℝ) : UnitAddCircle)) := by
    rw [sub_eq_add_neg, TauCeti.fourier_apply_add, mul_comm]
    congr 1; rw [fourier_apply, fourier_apply, neg_zsmul, zsmul_neg]
  linear_combination (((2 : ℝ) ^ (-(j i : ℤ)) : ℂ) *
    realFourier ψ ((ν : ℝ) * (2 : ℝ) ^ (-(j i : ℤ))) * (φ (m i) (ν : ℝ) : ℂ)) * hchar

end PeriodicAtoms

/-! ### 2. 1D Fourier Decay and Discrete Summation-by-Parts Kernel Bounds -/

section KernelBounds1D

private lemma realFourier_eq_intervalIntegral {g : ℝ → ℝ} (hsupp : tsupport g ⊆ Ioo (0 : ℝ) 1)
    (η : ℝ) : realFourier g η = ∫ u in (0 : ℝ)..1,
      (g u : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (η : ℂ) * (u : ℂ))) := by
  rw [realFourier_def, intervalIntegral.integral_of_le zero_le_one,
    ← integral_indicator measurableSet_Ioc]
  congr 1; funext u; by_cases hu : u ∈ Ioc (0 : ℝ) 1
  · rw [Set.indicator_of_mem hu]
  · rw [Set.indicator_of_notMem hu, show g u = 0 by
      by_contra hne; have hm := hsupp (subset_tsupport g hne); exact hu ⟨hm.1, hm.2.le⟩]; simp

private lemma tsupport_iteratedDeriv_subset_Ioo {g : ℝ → ℝ} (hsupp : tsupport g ⊆ Ioo (0 : ℝ) 1)
    (N : ℕ) : tsupport (iteratedDeriv N g) ⊆ Ioo (0 : ℝ) 1 := by
  induction N with
  | zero => simpa using hsupp
  | succ N ih => rw [iteratedDeriv_succ]; exact (tsupport_deriv_subset (f := _)).trans ih

private lemma contDiff_iteratedDeriv_top {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (N : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv N g) := by
  induction N with
  | zero => simpa using hg
  | succ N ih => rw [iteratedDeriv_succ]; exact (contDiff_infty_iff_deriv.mp ih).2

private lemma realFourier_deriv {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hsupp : tsupport g ⊆ Ioo (0 : ℝ) 1) (η : ℝ) :
    (2 * Real.pi * Complex.I * (η : ℂ)) * realFourier g η = realFourier (deriv g) η := by
  rw [realFourier_eq_intervalIntegral hsupp,
    realFourier_eq_intervalIntegral ((tsupport_deriv_subset (f := g)).trans hsupp)]
  let c : ℂ := -(2 * Real.pi * Complex.I * (η : ℂ))
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun u _ ↦ (hg.differentiable (by simp) u).hasDerivAt.ofReal_comp)
    (fun u _ ↦ by simpa using ((Complex.ofRealCLM.hasDerivAt (x := u)).const_mul c).cexp)
    ((Complex.continuous_ofReal.comp (hg.continuous_deriv (by simp))).intervalIntegrable 0 1)
    ((by fun_prop : Continuous fun u : ℝ ↦ Complex.exp (c * (u : ℂ)) * c).intervalIntegrable 0 1)
  have hg0 : g 0 = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ by linarith [(hsupp h).1]
  have hg1 : g 1 = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ by linarith [(hsupp h).2]
  simp only [hg0, hg1, Complex.ofReal_zero, zero_mul, sub_self, zero_sub] at hibp
  have hl : ∫ u in (0 : ℝ)..1, (g u : ℂ) * (Complex.exp (c * (u : ℂ)) * c) =
      c * ∫ u in (0 : ℝ)..1, (g u : ℂ) * Complex.exp (c * (u : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; funext u; ring
  simp_rw [show ∀ u : ℝ, -(2 * ↑Real.pi * Complex.I * (η : ℂ) * (u : ℂ)) = c * (u : ℂ) from
    fun u ↦ by dsimp [c]; ring]
  have hrel : c * ∫ u in (0 : ℝ)..1, (g u : ℂ) * Complex.exp (c * (u : ℂ)) =
      -∫ u in (0 : ℝ)..1, ((deriv g u : ℝ) : ℂ) * Complex.exp (c * (u : ℂ)) := hl.symm.trans hibp
  rw [show 2 * ↑Real.pi * Complex.I * (η : ℂ) = -c by dsimp [c]; ring, neg_mul, hrel, neg_neg]

private lemma norm_realFourier_le {g : ℝ → ℝ} (hg : Continuous g)
    (hsupp : tsupport g ⊆ Ioo (0 : ℝ) 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η : ℝ, ‖realFourier g η‖ ≤ C := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hg.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun η ↦ ?_⟩
  rw [realFourier_eq_intervalIntegral hsupp, intervalIntegral.integral_of_le zero_le_one]
  have hconst : ∫ _u in Ioc (0 : ℝ) 1, max M 0 = max M 0 := by simp
  refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on
    (g := fun _ : ℝ ↦ max M 0) ?_ (integrableOn_const (by simp)) measurableSet_Ioc
    fun u hu ↦ ?_).trans_eq hconst)
  · exact ((Complex.continuous_ofReal.comp hg).mul
      (by fun_prop)).norm.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · have hexp : ‖Complex.exp (-(2 * Real.pi * Complex.I * (η : ℂ) * (u : ℂ)))‖ = 1 := by
      rw [Complex.norm_exp]; simp
    rw [norm_mul, Complex.norm_real, hexp, mul_one]
    exact (hM u ⟨hu.1.le, hu.2⟩).trans (le_max_left M 0)

private lemma norm_realFourier_decay {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hsupp : tsupport g ⊆ Ioo (0 : ℝ) 1) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η : ℝ, η ≠ 0 → ‖realFourier g η‖ ≤ C / |η| ^ N := by
  have hit : ∀ (k : ℕ) (η : ℝ), (2 * Real.pi * Complex.I * (η : ℂ)) ^ k * realFourier g η =
      realFourier (iteratedDeriv k g) η := fun k η ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc, ih, realFourier_deriv (contDiff_iteratedDeriv_top hg k)
        (tsupport_iteratedDeriv_subset_Ioo hsupp k), iteratedDeriv_succ]
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := norm_realFourier_le
    (hg.continuous_iteratedDeriv N (by simp)) (tsupport_iteratedDeriv_subset_Ioo hsupp N)
  refine ⟨C₀, hC₀_nn, fun η hη ↦ (le_div_iff₀ (by positivity : (0 : ℝ) < |η| ^ N)).mpr ?_⟩
  have h := congrArg norm (hit N η)
  simp only [norm_mul, norm_pow, Complex.norm_real, Complex.norm_I, mul_one,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos] at h
  have hpow : |η| ^ N ≤ (2 * Real.pi * |η|) ^ N := by
    rw [mul_pow]; exact le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ (by linarith [Real.pi_gt_three]))
  calc ‖realFourier g η‖ * |η| ^ N ≤ ‖realFourier g η‖ * (2 * Real.pi * |η|) ^ N := by gcongr
    _ = ‖realFourier (iteratedDeriv N g) η‖ := by rw [mul_comm]; simpa [mul_assoc] using h
    _ ≤ C₀ := hC₀ η

private lemma hasDerivAt_realFourier {g : ℝ → ℝ} (hg : Continuous g)
    (hsupp : tsupport g ⊆ Ioo (0 : ℝ) 1) (η : ℝ) :
    HasDerivAt (realFourier g)
      ((-2 * Real.pi * Complex.I) * realFourier (fun u ↦ u * g u) η) η := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hg.continuousOn
  let F : ℝ → ℝ → ℂ := fun ξ u ↦
    (g u : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (u : ℂ)))
  let F' : ℝ → ℝ → ℂ := fun ξ u ↦ (-(2 * Real.pi * Complex.I * (u : ℂ))) * (g u : ℂ) *
    Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (u : ℂ)))
  have hF_int : Integrable (F η) volume :=
    ((Complex.continuous_ofReal.comp hg).mul (by fun_prop)).integrable_of_hasCompactSupport
      (.of_support_subset_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun u hu ↦ by
        have hgne : g u ≠ 0 := fun h0 ↦ by
          apply hu; change (g u : ℂ) * _ = 0; rw [h0, Complex.ofReal_zero, zero_mul]
        have hm := hsupp (subset_tsupport g hgne); exact ⟨hm.1.le, hm.2.le⟩)
  have hbound : ∀ᵐ u ∂volume, ∀ ξ ∈ Metric.ball η 1,
      ‖F' ξ u‖ ≤ Set.indicator (Ioo (0 : ℝ) 1) (fun _ ↦ 2 * Real.pi * max M 0) u :=
    Filter.Eventually.of_forall fun u ξ _ ↦ by
      by_cases hu : u ∈ Ioo (0 : ℝ) 1
      · rw [Set.indicator_of_mem hu]
        have hexp : ‖Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (u : ℂ)))‖ = 1 := by
          rw [Complex.norm_exp]; simp
        simp only [F', norm_mul, norm_neg, hexp, mul_one, Complex.norm_real, Complex.norm_I,
          Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos hu.1,
          show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
        have hg_le : |g u| ≤ max M 0 := by
          have := (hM u ⟨hu.1.le, hu.2.le⟩).trans (le_max_left M 0)
          rwa [Real.norm_eq_abs] at this
        calc 2 * Real.pi * u * |g u| ≤ 2 * Real.pi * 1 * max M 0 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hu.2.le (by positivity)) hg_le
                (abs_nonneg _) (by positivity)
          _ = 2 * Real.pi * max M 0 := by ring
      · rw [Set.indicator_of_notMem hu]
        simp [F', image_eq_zero_of_notMem_tsupport fun h ↦ hu (hsupp h)]
  have hderiv : ∀ᵐ u ∂volume, ∀ ξ ∈ Metric.ball η 1, HasDerivAt (fun x ↦ F x u) (F' ξ u) ξ :=
    Filter.Eventually.of_forall fun u ξ _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ -(2 * Real.pi * Complex.I * (x : ℂ) * (u : ℂ)))
          (-(2 * Real.pi * Complex.I * (u : ℂ))) ξ := by
        convert (Complex.ofRealCLM.hasDerivAt (x := ξ)).const_mul
          (-(2 * Real.pi * Complex.I * (u : ℂ))) using 1
        · funext x; simp only [Complex.ofRealCLM_apply]; ring
        · simp
      convert h1.cexp.const_mul (g u : ℂ) using 1; ring
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds η zero_lt_one)
    (Filter.Eventually.of_forall fun ξ ↦
      (show Continuous (F ξ) from (Complex.continuous_ofReal.comp hg).mul
        (by fun_prop)).aestronglyMeasurable) hF_int
    (show Continuous (F' η) from
      (((by fun_prop : Continuous fun u : ℝ ↦ -(2 * Real.pi * Complex.I * (u : ℂ))).mul
        (Complex.continuous_ofReal.comp hg)).mul (by fun_prop))).aestronglyMeasurable
    hbound ((integrableOn_const (by simp)).integrable_indicator measurableSet_Ioo) hderiv).2
  convert hres using 1
  · exact funext (realFourier_def g)
  · rw [realFourier_def, ← integral_const_mul]; congr 1; funext u; dsimp [F']; push_cast; ring

private lemma norm_second_diff_le {h h' h'' : ℝ → ℂ} (ξ : ℝ) {C : ℝ}
    (h1 : ∀ t, HasDerivAt h (h' t) t) (h2 : ∀ t, HasDerivAt h' (h'' t) t)
    (hb : ∀ t ∈ Icc ξ (ξ + 2), ‖h'' t‖ ≤ C) :
    ‖h (ξ + 2) - 2 * h (ξ + 1) + h ξ‖ ≤ C := by
  have hd : ∀ t ∈ Icc ξ (ξ + 1),
      HasDerivWithinAt (fun s ↦ h (s + 1) - h s) (h' (t + 1) - h' t) (Icc ξ (ξ + 1)) t :=
    fun t _ ↦ by
      have hs : HasDerivAt (fun s : ℝ ↦ h (s + 1)) (h' (t + 1)) t := by
        simpa [Function.comp_def] using (h1 (t + 1)).scomp t ((hasDerivAt_id t).add_const (1 : ℝ))
      exact (hs.sub (h1 t)).hasDerivWithinAt
  have hbd : ∀ t ∈ Icc ξ (ξ + 1), ‖h' (t + 1) - h' t‖ ≤ C := fun t ht ↦ by
    simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ ↦ (h2 s).hasDerivWithinAt)
      (fun s hs ↦ hb s ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩)
      (convex_Icc t (t + 1)) ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
  have hmain := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hbd (convex_Icc ξ (ξ + 1))
    ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
  rw [show (h (ξ + 1 + 1) - h (ξ + 1)) - (h (ξ + 1) - h ξ) =
      h (ξ + 2) - 2 * h (ξ + 1) + h ξ by ring_nf] at hmain
  simpa [Real.norm_eq_abs] using hmain

private lemma exists_atomSymbol_secondDiff_bound {φ : ℕ → ℝ → ℝ} (hφ : IsDyadicUnityDecomp φ)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hsupp : tsupport ψ ⊆ Ioo (0 : ℝ) 1) (L : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n j : ℕ,
      (∀ ν : ℤ, ‖(φ n (ν : ℝ) : ℂ) * realFourier ψ ((ν : ℝ) * (2 : ℝ) ^ (-(j : ℤ)))‖ ≤
        C * (if n ≤ j then 1 else (2 : ℝ) ^ (-((n - j : ℕ) : ℝ) * (L : ℝ)))) ∧
      (∀ ν : ℤ,
        let a : ℤ → ℂ := fun m ↦ (φ n (m : ℝ) : ℂ) * realFourier ψ ((m : ℝ) * (2 : ℝ) ^ (-(j : ℤ)))
        ‖a (ν + 2) - 2 * a (ν + 1) + a ν‖ ≤
          C * (2 : ℝ) ^ (-(2 * (n : ℤ))) *
            (if n ≤ j then 1 else (2 : ℝ) ^ (-((n - j : ℕ) : ℝ) * (L : ℝ)))) := by
  obtain ⟨M₀, hM₀⟩ := hφ.exists_deriv_bound 0
  obtain ⟨M₁, hM₁⟩ := hφ.exists_deriv_bound 1
  obtain ⟨M₂, hM₂⟩ := hφ.exists_deriv_bound 2
  have hsupp1 : tsupport (fun u : ℝ ↦ u * ψ u) ⊆ Ioo (0 : ℝ) 1 :=
    tsupport_mul_subset_right.trans hsupp
  have hsupp2 : tsupport (fun u : ℝ ↦ u ^ 2 * ψ u) ⊆ Ioo (0 : ℝ) 1 :=
    tsupport_mul_subset_right.trans hsupp
  have hψ1 : ContDiff ℝ ∞ (fun u : ℝ ↦ u * ψ u) := contDiff_id.mul hψ
  have hψ2 : ContDiff ℝ ∞ (fun u : ℝ ↦ u ^ 2 * ψ u) := (contDiff_id.pow 2).mul hψ
  obtain ⟨B₀, _, hB₀⟩ := norm_realFourier_le hψ.continuous hsupp
  obtain ⟨B₁, _, hB₁⟩ := norm_realFourier_le hψ1.continuous hsupp1
  obtain ⟨B₂, _, hB₂⟩ := norm_realFourier_le hψ2.continuous hsupp2
  obtain ⟨D₀, hD₀_nn, hD₀⟩ := norm_realFourier_decay hψ hsupp (L + 2)
  obtain ⟨D₁, hD₁_nn, hD₁⟩ := norm_realFourier_decay hψ1 hsupp1 (L + 2)
  obtain ⟨D₂, hD₂_nn, hD₂⟩ := norm_realFourier_decay hψ2 hsupp2 (L + 2)
  let M : ℝ := max (max (max M₀ M₁) M₂) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let P : ℝ := (2 * Real.pi) ^ 2
  let B : ℝ := max (max B₀ B₁) B₂ + 1
  let D : ℝ := (2 : ℝ) ^ (L + 2) * (max (max D₀ D₁) D₂ + 1)
  let C : ℝ := 4 * M * (1 + 2 * Real.pi + P) * max B D
  have hC_pos : 0 < C := by positivity
  have hC_lin : M * max B D + 2 * M * (2 * Real.pi) * max B D + M * P * max B D ≤ C := by
    have hlin : 1 + 2 * (2 * Real.pi) + P ≤ 4 * (1 + 2 * Real.pi + P) := by nlinarith [Real.pi_pos]
    calc M * max B D + 2 * M * (2 * Real.pi) * max B D + M * P * max B D
        = M * (1 + 2 * (2 * Real.pi) + P) * max B D := by ring
      _ ≤ M * (4 * (1 + 2 * Real.pi + P)) * max B D := by gcongr
      _ = C := by dsimp [C]; ring
  have hφ_bd : ∀ (ℓ : ℕ), ℓ ≤ 2 → ∀ n : ℕ, ∀ t : ℝ,
      |iteratedDeriv ℓ (φ n) t| ≤ M * (2 : ℝ) ^ (-((n * ℓ : ℕ) : ℤ)) := fun ℓ hℓ n t ↦ by
    rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    have hle : M₀ ≤ M ∧ M₁ ≤ M ∧ M₂ ≤ M :=
      ⟨(le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)),
       (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)),
       (le_max_right _ _).trans (le_max_left _ _)⟩
    interval_cases ℓ
    · exact (hM₀ n t).trans hle.1
    · exact (hM₁ n t).trans hle.2.1
    · exact (hM₂ n t).trans hle.2.2
  have hrf_all : ∀ (n j : ℕ) (t : ℝ), (n ≤ j ∨ t ∈ tsupport (φ n)) →
      let w : ℝ := if n ≤ j then 1 else (2 : ℝ) ^ (-((n - j : ℕ) : ℝ) * (L : ℝ))
      ‖realFourier ψ (t * (2 : ℝ) ^ (-(j : ℤ)))‖ ≤ max B D * w ∧
      (2 : ℝ) ^ (-(j : ℤ)) * ‖realFourier (fun u ↦ u * ψ u) (t * (2 : ℝ) ^ (-(j : ℤ)))‖ ≤
        max B D * (2 : ℝ) ^ (-(n : ℤ)) * w ∧
      ((2 : ℝ) ^ (-(j : ℤ))) ^ 2 *
          ‖realFourier (fun u ↦ u ^ 2 * ψ u) (t * (2 : ℝ) ^ (-(j : ℤ)))‖ ≤
        max B D * (2 : ℝ) ^ (-(2 * (n : ℤ))) * w := by
    intro n j t ht
    by_cases hnj : n ≤ j
    · simp only [hnj, ↓reduceIte, mul_one]
      have hs : (2 : ℝ) ^ (-(j : ℤ)) ≤ (2 : ℝ) ^ (-(n : ℤ)) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      have hs2 : ((2 : ℝ) ^ (-(j : ℤ))) ^ 2 ≤ (2 : ℝ) ^ (-(2 * (n : ℤ))) :=
        (pow_le_pow_left₀ (by positivity) hs 2).trans_eq
          (by rw [← zpow_natCast, ← zpow_mul]; congr 1; ring)
      have hb0 : ‖realFourier ψ (t * (2 : ℝ) ^ (-(j : ℤ)))‖ ≤ max B D :=
        ((hB₀ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (by linarith)))).trans
          (le_max_left _ _)
      have hb1 : ‖realFourier (fun u ↦ u * ψ u) (t * (2 : ℝ) ^ (-(j : ℤ)))‖ ≤ max B D :=
        ((hB₁ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (by linarith)))).trans
          (le_max_left _ _)
      have hb2 : ‖realFourier (fun u ↦ u ^ 2 * ψ u) (t * (2 : ℝ) ^ (-(j : ℤ)))‖ ≤ max B D :=
        ((hB₂ _).trans ((le_max_right _ _).trans (by linarith))).trans (le_max_left _ _)
      exact ⟨hb0, (mul_le_mul hs hb1 (norm_nonneg _) (by positivity)).trans_eq (mul_comm _ _),
        (mul_le_mul hs2 hb2 (norm_nonneg _) (by positivity)).trans_eq (mul_comm _ _)⟩
    · simp only [hnj, ↓reduceIte]
      have hgt : j < n := Nat.lt_of_not_ge hnj
      have hsup := hφ.mem_tsupport_bounds (ht.resolve_left hnj)
      simp only [show n ≠ 0 by omega, ↓reduceIte] at hsup
      have hs_pos : (0 : ℝ) < (2 : ℝ) ^ (-(j : ℤ)) := by positivity
      have hge : (2 : ℝ) ^ ((n - j : ℕ) : ℤ) / 2 ≤ |t * (2 : ℝ) ^ (-(j : ℤ))| := by
        rw [abs_mul, abs_of_pos hs_pos]
        have h1 : (2 : ℝ) ^ ((n : ℤ) - 1) * (2 : ℝ) ^ (-(j : ℤ)) =
            (2 : ℝ) ^ ((n - j : ℕ) : ℤ) / 2 := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), div_eq_mul_inv, ← zpow_neg_one,
            ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; omega
        linarith [mul_le_mul_of_nonneg_right hsup.1 hs_pos.le]
      have hne : t * (2 : ℝ) ^ (-(j : ℤ)) ≠ 0 := fun h0 ↦ by
        rw [h0, abs_zero] at hge
        linarith [show (0 : ℝ) < (2 : ℝ) ^ ((n - j : ℕ) : ℤ) / 2 by positivity]
      have hdec : ∀ {D' : ℝ} {z : ℂ}, 0 ≤ D' → D' ≤ max (max D₀ D₁) D₂ + 1 →
          ‖z‖ ≤ D' / |t * (2 : ℝ) ^ (-(j : ℤ))| ^ (L + 2) →
          ‖z‖ ≤ max B D * (2 : ℝ) ^ (-((n - j : ℕ) : ℝ) * ((L + 2 : ℕ) : ℝ)) := by
        intro D' z hD' hD'le hz
        have hpr : ((2 : ℝ) ^ ((n - j) * (L + 2)))⁻¹ =
            (2 : ℝ) ^ (-((n - j : ℕ) : ℝ) * ((L + 2 : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
          congr 1; push_cast; ring
        refine (hz.trans (div_le_div_of_nonneg_left hD' (by positivity)
          (pow_le_pow_left₀ (by positivity) hge (L + 2)))).trans ?_
        rw [div_pow, div_div_eq_mul_div, div_eq_mul_inv, zpow_natCast, ← pow_mul, hpr,
          mul_comm D']
        gcongr; exact (mul_le_mul_of_nonneg_left hD'le (by positivity)).trans (le_max_right _ _)
      have hr0 := hdec hD₀_nn
        ((le_max_left _ _).trans ((le_max_left _ _).trans (by linarith))) (hD₀ _ hne)
      have hr1 := hdec hD₁_nn
        ((le_max_right _ _).trans ((le_max_left _ _).trans (by linarith))) (hD₁ _ hne)
      have hr2 := hdec hD₂_nn ((le_max_right _ _).trans (by linarith)) (hD₂ _ hne)
      have hsc0 : (2 : ℝ) ^ (-((n - j : ℕ) : ℝ) * ((L + 2 : ℕ) : ℝ)) ≤
          (2 : ℝ) ^ (-((n - j : ℕ) : ℝ) * (L : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) (n - j)])
      have hsc1 : (2 : ℝ) ^ (-(j : ℤ)) * (2 : ℝ) ^ (-((n - j : ℕ) : ℝ) * ((L + 2 : ℕ) : ℝ)) ≤
          (2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ (-((n - j : ℕ) : ℝ) * (L : ℝ)) := by
        rw [← Real.rpow_intCast, ← Real.rpow_intCast,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
          rw [Nat.cast_sub hgt.le]; push_cast
          nlinarith [show (j : ℝ) ≤ n by exact_mod_cast hgt.le])
      have hsc2 : ((2 : ℝ) ^ (-(j : ℤ))) ^ 2 *
          (2 : ℝ) ^ (-((n - j : ℕ) : ℝ) * ((L + 2 : ℕ) : ℝ)) ≤
          (2 : ℝ) ^ (-(2 * (n : ℤ))) * (2 : ℝ) ^ (-((n - j : ℕ) : ℝ) * (L : ℝ)) := by
        rw [← zpow_natCast, ← zpow_mul, ← Real.rpow_intCast, ← Real.rpow_intCast,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
          rw [Nat.cast_sub hgt.le]; push_cast
          nlinarith [show (j : ℝ) ≤ n by exact_mod_cast hgt.le])
      refine ⟨hr0.trans (mul_le_mul_of_nonneg_left hsc0 (by positivity)), ?_, ?_⟩
      · exact ((mul_le_mul_of_nonneg_left hr1 hs_pos.le).trans_eq (mul_left_comm _ _ _)).trans
          ((mul_le_mul_of_nonneg_left hsc1 (by positivity)).trans_eq (mul_assoc _ _ _).symm)
      · exact ((mul_le_mul_of_nonneg_left hr2 (sq_nonneg _)).trans_eq (mul_left_comm _ _ _)).trans
          ((mul_le_mul_of_nonneg_left hsc2 (by positivity)).trans_eq (mul_assoc _ _ _).symm)
  refine ⟨C, hC_pos, fun n j ↦ ⟨?_, ?_⟩⟩
  · intro ν
    by_cases hφ0 : φ n (ν : ℝ) = 0
    · rw [hφ0, Complex.ofReal_zero, zero_mul, norm_zero]
      exact mul_nonneg hC_pos.le (by split_ifs <;> positivity)
    · have h0 := (hrf_all n j (ν : ℝ) (Or.inr (subset_tsupport (φ n) hφ0))).1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hf0 : |φ n (ν : ℝ)| ≤ M := by simpa using hφ_bd 0 (by omega) n (ν : ℝ)
      have hMC : M * max B D ≤ C := by
        have h1 : (1 : ℝ) ≤ 4 * (1 + 2 * Real.pi + P) := by nlinarith [Real.pi_pos]
        calc M * max B D = 1 * M * max B D := by ring
          _ ≤ (4 * (1 + 2 * Real.pi + P)) * M * max B D := by gcongr
          _ = C := by dsimp [C]; ring
      exact (mul_le_mul hf0 h0 (norm_nonneg _) hM_pos.le).trans
        ((by ring : M * (max B D * _) = (M * max B D) * _).le.trans
          (mul_le_mul_of_nonneg_right hMC (by split_ifs <;> positivity)))
  · intro ν
    let s : ℝ := (2 : ℝ) ^ (-(j : ℤ))
    have hs_pos : 0 < s := by positivity
    let f : ℝ → ℂ := fun t ↦ (φ n t : ℂ)
    let f' : ℝ → ℂ := fun t ↦ ((deriv (φ n) t : ℝ) : ℂ)
    let f'' : ℝ → ℂ := fun t ↦ ((deriv (deriv (φ n)) t : ℝ) : ℂ)
    let g : ℝ → ℂ := fun t ↦ realFourier ψ (t * s)
    let g' : ℝ → ℂ := fun t ↦
      (s : ℂ) * ((-2 * Real.pi * Complex.I) * realFourier (fun u ↦ u * ψ u) (t * s))
    let g'' : ℝ → ℂ := fun t ↦
      (s : ℂ) ^ 2 * ((-2 * Real.pi * Complex.I) ^ 2 * realFourier (fun u ↦ u ^ 2 * ψ u) (t * s))
    have hmul_deriv : ∀ t, HasDerivAt (fun x : ℝ ↦ x * s) s t :=
      fun t ↦ by simpa using (hasDerivAt_id t).mul_const s
    have hf1 : ∀ t, HasDerivAt f (f' t) t := fun t ↦
      ((hφ.contDiff n).differentiable (by simp) t).hasDerivAt.ofReal_comp
    have hf2 : ∀ t, HasDerivAt f' (f'' t) t := fun t ↦
      (((contDiff_infty_iff_deriv.mp (hφ.contDiff n)).2).differentiable
        (by simp) t).hasDerivAt.ofReal_comp
    have hg1 : ∀ t, HasDerivAt g (g' t) t := fun t ↦ by
      simpa [g, g', Function.comp_def, Complex.real_smul, mul_assoc] using
        (hasDerivAt_realFourier hψ.continuous hsupp (t * s)).scomp t (hmul_deriv t)
    have hg2 : ∀ t, HasDerivAt g' (g'' t) t := fun t ↦ by
      convert ((hasDerivAt_realFourier hψ1.continuous hsupp1 (t * s)).scomp t
        (hmul_deriv t)).const_mul ((s : ℂ) * (-2 * Real.pi * Complex.I)) using 1
      · funext x; dsimp [g', Function.comp_def]; ring
      · simp only [g'', Complex.real_smul]
        rw [show (fun u : ℝ ↦ u * (u * ψ u)) = fun u ↦ u ^ 2 * ψ u by funext u; ring]; ring
    have hbd_all : ∀ t : ℝ, ‖f'' t * g t + 2 * (f' t * g' t) + f t * g'' t‖ ≤
        C * (2 : ℝ) ^ (-(2 * (n : ℤ))) *
          (if n ≤ j then 1 else (2 : ℝ) ^ (-((n - j : ℕ) : ℝ) * (L : ℝ))) := fun t ↦ by
      by_cases hmem : n ≤ j ∨ t ∈ tsupport (φ n)
      · obtain ⟨hr0, hr1, hr2⟩ := hrf_all n j t hmem
        let w : ℝ := if n ≤ j then 1 else (2 : ℝ) ^ (-((n - j : ℕ) : ℝ) * (L : ℝ))
        have hw_pos : 0 < w := by dsimp [w]; split_ifs <;> positivity
        have hf0_bd : ‖f t‖ ≤ M := by
          simpa [f, Complex.norm_real, Real.norm_eq_abs] using hφ_bd 0 (by omega) n t
        have hf1_bd : ‖f' t‖ ≤ M * (2 : ℝ) ^ (-(n : ℤ)) := by
          simpa [f', Complex.norm_real, Real.norm_eq_abs, iteratedDeriv_one] using
            hφ_bd 1 (by omega) n t
        have hf2_bd : ‖f'' t‖ ≤ M * (2 : ℝ) ^ (-(2 * (n : ℤ))) := by
          have h2 := hφ_bd 2 (by omega) n t
          rw [iteratedDeriv_succ, iteratedDeriv_one] at h2
          simpa [f'', Complex.norm_real, Real.norm_eq_abs, mul_comm (n : ℤ) 2] using h2
        have hpow2 : (2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ (-(n : ℤ)) = (2 : ℝ) ^ (-(2 * (n : ℤ))) := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
        have hg1_bd : ‖g' t‖ ≤ (2 * Real.pi) * (max B D * (2 : ℝ) ^ (-(n : ℤ)) * w) := by
          simp only [g', norm_mul, norm_neg, Complex.norm_real, Complex.norm_I, mul_one,
            Real.norm_eq_abs, abs_of_pos hs_pos, abs_of_pos Real.pi_pos,
            show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
          exact (by ring : s * (2 * Real.pi * _) = 2 * Real.pi * (s * _)).le.trans
            (mul_le_mul_of_nonneg_left hr1 (by positivity))
        have hg2_bd : ‖g'' t‖ ≤ P * (max B D * (2 : ℝ) ^ (-(2 * (n : ℤ))) * w) := by
          simp only [g'', norm_mul, norm_pow, norm_neg, Complex.norm_real, Complex.norm_I, mul_one,
            Real.norm_eq_abs, abs_of_pos hs_pos, abs_of_pos Real.pi_pos,
            show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
          exact (by dsimp [P]; ring : s ^ 2 * ((2 * Real.pi) ^ 2 * _) = P * (s ^ 2 * _)).le.trans
            (mul_le_mul_of_nonneg_left hr2 (by positivity))
        let W : ℝ := (2 : ℝ) ^ (-(2 * (n : ℤ))) * w
        have hW_pos : 0 < W := by dsimp [W]; positivity
        have h1 : ‖f'' t * g t‖ ≤ M * max B D * W := by
          rw [norm_mul]; exact (mul_le_mul hf2_bd hr0 (norm_nonneg _) (by positivity)).trans_eq
            (by dsimp [W]; ring)
        have h2 : ‖2 * (f' t * g' t)‖ ≤ 2 * M * (2 * Real.pi) * max B D * W := by
          rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
          refine (mul_le_mul_of_nonneg_left (mul_le_mul hf1_bd hg1_bd (norm_nonneg _)
            (by positivity)) zero_le_two).trans_eq ?_
          rw [show 2 * ((M * (2 : ℝ) ^ (-(n : ℤ))) *
              (2 * Real.pi * (max B D * (2 : ℝ) ^ (-(n : ℤ)) * w))) =
            2 * M * (2 * Real.pi) * max B D *
              (((2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ (-(n : ℤ))) * w) by ring, hpow2]
        have h3 : ‖f t * g'' t‖ ≤ M * P * max B D * W := by
          rw [norm_mul]; exact (mul_le_mul hf0_bd hg2_bd (norm_nonneg _) hM_pos.le).trans_eq
            (by dsimp [W]; ring)
        have htri := (norm_add_le (f'' t * g t + 2 * (f' t * g' t)) (f t * g'' t)).trans
          (add_le_add_left (norm_add_le (f'' t * g t) (2 * (f' t * g' t))) _)
        calc ‖f'' t * g t + 2 * (f' t * g' t) + f t * g'' t‖
            ≤ (M * max B D + 2 * M * (2 * Real.pi) * max B D + M * P * max B D) * W := by linarith
          _ ≤ C * W := mul_le_mul_of_nonneg_right hC_lin hW_pos.le
          _ = C * (2 : ℝ) ^ (-(2 * (n : ℤ))) * w := by dsimp [W]; ring
      · push Not at hmem
        have hf0 : f t = 0 := by simp [f, image_eq_zero_of_notMem_tsupport hmem.2]
        have hf1' : f' t = 0 := by
          simp [f', image_eq_zero_of_notMem_tsupport fun h ↦ hmem.2 (tsupport_deriv_subset h)]
        have hf2' : f'' t = 0 := by
          simp [f'', image_eq_zero_of_notMem_tsupport fun h ↦
            hmem.2 (tsupport_deriv_subset (tsupport_deriv_subset h))]
        rw [hf0, hf1', hf2']; simp only [zero_mul, mul_zero, add_zero, norm_zero]
        exact mul_nonneg (mul_nonneg hC_pos.le (by positivity)) (by split_ifs <;> positivity)
    simpa [f, g, s, Int.cast_add, Int.cast_ofNat, Int.cast_one] using
      norm_second_diff_le (h := fun x ↦ f x * g x) (ν : ℝ)
        (fun t ↦ (hf1 t).mul (hg1 t))
        (fun t ↦ by convert ((hf2 t).mul (hg1 t)).add ((hf1 t).mul (hg2 t)) using 1; ring)
        (fun t _ ↦ hbd_all t)

private lemma four_mul_norm_le_norm_fourier_sub_one (t : UnitAddCircle) :
    4 * ‖t‖ ≤ ‖fourier (1 : ℤ) t - 1‖ := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective t
  set x : ℝ := r - round r; have hx_abs : |x| ≤ 1 / 2 := abs_sub_round r
  have hround0 : (((round r : ℤ) : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr ⟨round r, by simp⟩
  have hx_coe : (x : UnitAddCircle) = (r : UnitAddCircle) := by
    dsimp only [x]; rw [QuotientAddGroup.mk_sub, hround0, sub_zero]
  rw [UnitAddCircle.norm_eq, ← hx_coe, fourier_coe_apply,
    show 2 * ↑Real.pi * Complex.I * ((1 : ℤ) : ℂ) * (x : ℂ) / (1 : ℝ) =
      ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hnsq : ‖(Real.cos (2 * Real.pi * x) : ℂ) +
      (Real.sin (2 * Real.pi * x) : ℂ) * Complex.I - 1‖ ^ 2 = (2 * Real.sin (Real.pi * x)) ^ 2 := by
    have hre : ((Real.cos (2 * Real.pi * x) : ℂ) +
        (Real.sin (2 * Real.pi * x) : ℂ) * Complex.I - 1).re = Real.cos (2 * Real.pi * x) - 1 := by
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, mul_zero, mul_one,
        sub_zero, add_zero]
    have him : ((Real.cos (2 * Real.pi * x) : ℂ) +
        (Real.sin (2 * Real.pi * x) : ℂ) * Complex.I - 1).im = Real.sin (2 * Real.pi * x) := by
      simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_im, mul_zero, mul_one,
        sub_zero, add_zero, zero_add]
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him,
      show 2 * Real.pi * x = 2 * (Real.pi * x) by ring, Real.cos_two_mul, Real.sin_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi * x)]
  have hnorm_eq := congrArg Real.sqrt hnsq
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq_eq_abs, abs_mul, abs_two] at hnorm_eq
  rw [hnorm_eq]
  have hjordan := Real.mul_abs_le_abs_sin (x := Real.pi * x)
    (by rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos])
  rw [abs_mul, abs_of_pos Real.pi_pos] at hjordan
  have hmul : 2 / Real.pi * (Real.pi * |x|) = 2 * |x| := by field_simp [Real.pi_pos.ne']
  linarith

private lemma sum_by_parts_twice (a : ℤ → ℂ) (M : ℕ)
    (hsupp : ∀ ν : ℤ, (M : ℤ) < |ν| → a ν = 0) (y : UnitAddCircle) :
    (fourier (1 : ℤ) y - 1) ^ 2 * ∑ ν ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), a ν * fourier ν y =
      ∑ ν ∈ Finset.Icc (-(M : ℤ) - 2) (M : ℤ),
        (a (ν + 2) - 2 * a (ν + 1) + a ν) * fourier (ν + 2) y := by
  have hs1 : ∀ (K : ℕ) (b : ℤ → ℂ), (∀ ν : ℤ, (K : ℤ) < |ν| → b ν = 0) →
      (fourier (1 : ℤ) y - 1) * ∑ ν ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), b ν * fourier ν y =
        ∑ ν ∈ Finset.Icc (-(K : ℤ) - 1) (K : ℤ), (b ν - b (ν + 1)) * fourier (ν + 1) y := by
    intro K b hb
    have hmul : fourier (1 : ℤ) y * ∑ ν ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), b ν * fourier ν y =
        ∑ ν ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), b ν * fourier (ν + 1) y := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [← mul_left_comm, ← fourier_add, add_comm]
    rw [sub_mul, one_mul, hmul]
    have hsA : ∑ ν ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), b ν * fourier (ν + 1) y =
        ∑ ν ∈ Finset.Icc (-(K : ℤ) - 1) (K : ℤ), b ν * fourier (ν + 1) y := by
      refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) le_rfl) fun ν hν hnot ↦ ?_
      simp only [Finset.mem_Icc] at hν hnot
      rw [hb ν (by rw [show ν = -(K : ℤ) - 1 by omega, abs_of_neg (by omega)]; omega), zero_mul]
    have hsB : ∑ ν ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), b ν * fourier ν y =
        ∑ ν ∈ Finset.Icc (-(K : ℤ) - 1) (K : ℤ), b (ν + 1) * fourier (ν + 1) y := by
      rw [Finset.sum_nbij (t := Finset.Icc (-(K : ℤ) - 1) ((K : ℤ) - 1))
        (g := fun μ ↦ b (μ + 1) * fourier (μ + 1) y) (fun ν ↦ ν - 1)
        (fun ν hν ↦ by simp only [Finset.mem_Icc] at hν ⊢; omega)
        (fun ν₁ _ ν₂ _ h ↦ by dsimp only at h; omega)
        (fun μ hμ ↦ by simp only [Finset.mem_coe, Finset.mem_Icc] at hμ
                       exact ⟨μ + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
                         by ring⟩)
        (fun ν _ ↦ by rw [sub_add_cancel])]
      refine Finset.sum_subset (Finset.Icc_subset_Icc le_rfl (by omega)) fun ν hν hnot ↦ ?_
      simp only [Finset.mem_Icc] at hν hnot
      rw [hb (ν + 1) (by rw [show ν = K by omega, abs_of_pos (by omega)]; omega), zero_mul]
    rw [hsA, hsB, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  let b : ℤ → ℂ := fun ν ↦ a ν - a (ν + 1)
  have ha_p1 : a ((M : ℤ) + 1) = 0 := hsupp _ (by rw [abs_of_pos (by omega)]; omega)
  have ha_p2 : a ((M : ℤ) + 1 + 1) = 0 := hsupp _ (by rw [abs_of_pos (by omega)]; omega)
  have ha_p3 : a ((M : ℤ) + 1 + 2) = 0 := hsupp _ (by rw [abs_of_pos (by omega)]; omega)
  have hb_supp : ∀ ν : ℤ, ((M + 1 : ℕ) : ℤ) < |ν| → b ν = 0 := fun ν hν ↦ by
    push_cast at hν
    have h2 : (M : ℤ) < |ν + 1| := by
      rcases le_or_gt 0 ν with hp | hn
      · rw [abs_of_nonneg hp] at hν; rw [abs_of_nonneg (by omega)]; omega
      · rw [abs_of_neg hn] at hν; rw [abs_of_neg (by omega)]; omega
    simp [b, hsupp ν (by omega), hsupp (ν + 1) h2]
  have hstep1' : (fourier (1 : ℤ) y - 1) * ∑ ν ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), a ν * fourier ν y =
      fourier (1 : ℤ) y *
        ∑ ν ∈ Finset.Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ), b ν * fourier ν y := by
    rw [hs1 M a hsupp, Finset.mul_sum]
    have hsub : ∑ ν ∈ Finset.Icc (-(M : ℤ) - 1) (M : ℤ), b ν * fourier (ν + 1) y =
        ∑ ν ∈ Finset.Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ), b ν * fourier (ν + 1) y := by
      refine Finset.sum_subset (fun x hx ↦ by rw [Finset.mem_Icc] at hx ⊢; push_cast at *; omega)
        fun ν hν hnot ↦ ?_
      simp only [Finset.mem_Icc] at hν hnot
      rw [show ν = (M : ℤ) + 1 by push_cast at hν hnot; omega]; simp [b, ha_p1, ha_p2]
    rw [hsub]; refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [← mul_left_comm, ← fourier_add, add_comm]
  calc (fourier (1 : ℤ) y - 1) ^ 2 * ∑ ν ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), a ν * fourier ν y
      = fourier (1 : ℤ) y * ((fourier (1 : ℤ) y - 1) *
          ∑ ν ∈ Finset.Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ), b ν * fourier ν y) := by
        rw [sq, mul_assoc, hstep1']; ring
    _ = ∑ ν ∈ Finset.Icc (-((M + 1 : ℕ) : ℤ) - 1) ((M + 1 : ℕ) : ℤ),
          (a (ν + 2) - 2 * a (ν + 1) + a ν) * fourier (ν + 2) y := by
        rw [hs1 (M + 1) b hb_supp, Finset.mul_sum]; refine Finset.sum_congr rfl fun ν _ ↦ ?_
        rw [show b ν - b (ν + 1) = a (ν + 2) - 2 * a (ν + 1) + a ν by
          dsimp [b]; rw [show ν + 1 + 1 = ν + 2 by ring]; ring,
          ← mul_left_comm, ← fourier_add, show (1 : ℤ) + (ν + 1) = ν + 2 by ring]
    _ = ∑ ν ∈ Finset.Icc (-(M : ℤ) - 2) (M : ℤ),
          (a (ν + 2) - 2 * a (ν + 1) + a ν) * fourier (ν + 2) y :=
        (Finset.sum_subset (Finset.Icc_subset_Icc (by push_cast; omega) (by push_cast; omega))
          fun ν hν hnot ↦ by
            simp only [Finset.mem_Icc] at hν hnot
            rw [show ν = (M : ℤ) + 1 by push_cast at hν hnot; omega]
            simp [ha_p1, ha_p2, ha_p3]).symm

private lemma exists_atomBlockKernel1D_pointwise {φ : ℕ → ℝ → ℝ} (hφ : IsDyadicUnityDecomp φ)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hsupp : tsupport ψ ⊆ Ioo (0 : ℝ) 1) (L : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n j : ℕ) (y : UnitAddCircle),
      ‖atomBlockKernel1D φ ψ n j y‖ ≤
        C * (if n ≤ j then 1 else (2 : ℝ) ^ (-((n - j : ℕ) : ℝ) * (L : ℝ))) *
          (2 : ℝ) ^ ((n : ℤ) - (j : ℤ)) / (1 + (2 : ℝ) ^ n * ‖y‖) ^ 2 := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_atomSymbol_secondDiff_bound hφ hψ hsupp L
  refine ⟨14 * C₀, by positivity, fun n j y ↦ ?_⟩
  let w : ℝ := if n ≤ j then 1 else (2 : ℝ) ^ (-((n - j : ℕ) : ℝ) * (L : ℝ))
  have hw_pos : 0 < w := by dsimp [w]; split_ifs <;> positivity
  let M : ℕ := 2 ^ (n + 1)
  let a : ℤ → ℂ := fun ν ↦ (φ n (ν : ℝ) : ℂ) * realFourier ψ ((ν : ℝ) * (2 : ℝ) ^ (-(j : ℤ)))
  have ha_supp : ∀ ν : ℤ, (M : ℤ) < |ν| → a ν = 0 := fun ν hν ↦ by
    have hgt : (2 : ℝ) ^ ((n : ℤ) + 1) < |(ν : ℝ)| := by
      simpa [M, Int.cast_abs, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), pow_succ] using
        (Int.cast_lt (R := ℝ)).mpr hν
    simp [a, hφ.eq_zero_of_abs_gt hgt]
  have hcard1 : ((Finset.Icc (-(M : ℤ)) (M : ℤ)).card : ℝ) ≤ 5 * (2 : ℝ) ^ n := by
    rw [Int.card_Icc, show (M : ℤ) + 1 - -(M : ℤ) = (2 * M + 1 : ℕ) by push_cast; ring,
      Int.toNat_natCast]; push_cast [M]
    have : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num); rw [pow_succ]; linarith
  have hcard2 : ((Finset.Icc (-(M : ℤ) - 2) (M : ℤ)).card : ℝ) ≤ 7 * (2 : ℝ) ^ n := by
    rw [Int.card_Icc, show (M : ℤ) + 1 - (-(M : ℤ) - 2) = (2 * M + 3 : ℕ) by push_cast; ring,
      Int.toNat_natCast]; push_cast [M]
    have : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num); rw [pow_succ]; linarith
  have hK_eq : ‖atomBlockKernel1D φ ψ n j y‖ =
      (2 : ℝ) ^ (-(j : ℤ)) * ‖∑ ν ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), a ν * fourier ν y‖ := by
    rw [atomBlockKernel1D_def, norm_mul, norm_zpow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos two_pos]; rfl
  have hbd1 : ‖∑ ν ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), a ν * fourier ν y‖ ≤
      5 * C₀ * w * (2 : ℝ) ^ n := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ C₀ * w) fun ν _ ↦ ?_).trans ?_)
    · rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]; exact (hC₀ n j).1 ν
    · rw [Finset.sum_const, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hcard1 (by positivity)).trans_eq (by ring)
  have hbd2 : (4 * ‖y‖) ^ 2 * ‖∑ ν ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), a ν * fourier ν y‖ ≤
      7 * C₀ * w * (2 : ℝ) ^ (-(n : ℤ)) := by
    have h4sq : (4 * ‖y‖) ^ 2 ≤ ‖fourier (1 : ℤ) y - 1‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) (four_mul_norm_le_norm_fourier_sub_one y) 2
    calc (4 * ‖y‖) ^ 2 * ‖∑ ν ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), a ν * fourier ν y‖
        ≤ ‖(fourier (1 : ℤ) y - 1) ^ 2 *
            ∑ ν ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), a ν * fourier ν y‖ := by
          rw [norm_mul, norm_pow]; gcongr
      _ = ‖∑ ν ∈ Finset.Icc (-(M : ℤ) - 2) (M : ℤ),
            (a (ν + 2) - 2 * a (ν + 1) + a ν) * fourier (ν + 2) y‖ := by
          rw [sum_by_parts_twice a M ha_supp y]
      _ ≤ ((Finset.Icc (-(M : ℤ) - 2) (M : ℤ)).card : ℝ) *
            (C₀ * (2 : ℝ) ^ (-(2 * (n : ℤ))) * w) := by
          refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
            (g := fun _ ↦ C₀ * (2 : ℝ) ^ (-(2 * (n : ℤ))) * w) fun ν _ ↦ ?_).trans_eq ?_)
          · rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]; exact (hC₀ n j).2 ν
          · rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (7 * (2 : ℝ) ^ n) * (C₀ * (2 : ℝ) ^ (-(2 * (n : ℤ))) * w) := by gcongr
      _ = 7 * C₀ * w * (2 : ℝ) ^ (-(n : ℤ)) := by
          rw [show (7 * (2 : ℝ) ^ n) * (C₀ * (2 : ℝ) ^ (-(2 * (n : ℤ))) * w) =
            7 * C₀ * w * ((2 : ℝ) ^ n * (2 : ℝ) ^ (-(2 * (n : ℤ)))) by ring]
          congr 1; rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
  rw [le_div_iff₀ (by positivity : 0 < (1 + (2 : ℝ) ^ n * ‖y‖) ^ 2), hK_eq]
  have hterm2 : ((2 : ℝ) ^ n * ‖y‖) ^ 2 *
      ‖∑ ν ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), a ν * fourier ν y‖ ≤
      7 / 16 * C₀ * w * (2 : ℝ) ^ n := by
    rw [show ((2 : ℝ) ^ n * ‖y‖) ^ 2 = (2 : ℝ) ^ (2 * (n : ℤ)) / 16 * (4 * ‖y‖) ^ 2 by
      rw [mul_comm (2 : ℤ) (n : ℤ), zpow_mul, zpow_natCast, zpow_two]; ring, mul_assoc]
    refine (mul_le_mul_of_nonneg_left hbd2 (by positivity)).trans_eq ?_
    rw [show (2 : ℝ) ^ (2 * (n : ℤ)) / 16 * (7 * C₀ * w * (2 : ℝ) ^ (-(n : ℤ))) =
      7 / 16 * C₀ * w * ((2 : ℝ) ^ (2 * (n : ℤ)) * (2 : ℝ) ^ (-(n : ℤ))) by ring]
    congr 1; rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      show 2 * (n : ℤ) + -(n : ℤ) = (n : ℤ) by ring, zpow_natCast]
  have hprod : (1 + (2 : ℝ) ^ n * ‖y‖) ^ 2 *
      ‖∑ ν ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), a ν * fourier ν y‖ ≤
      14 * C₀ * w * (2 : ℝ) ^ n := by
    have hsq : (1 + (2 : ℝ) ^ n * ‖y‖) ^ 2 ≤ 2 + 2 * ((2 : ℝ) ^ n * ‖y‖) ^ 2 := by
      nlinarith [sq_nonneg (1 - (2 : ℝ) ^ n * ‖y‖)]
    exact (mul_le_mul_of_nonneg_right hsq (norm_nonneg _)).trans
      (by linarith [show 0 ≤ C₀ * w * (2 : ℝ) ^ n by positivity])
  calc (2 : ℝ) ^ (-(j : ℤ)) * ‖∑ ν ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), a ν * fourier ν y‖ *
        (1 + (2 : ℝ) ^ n * ‖y‖) ^ 2
      = (2 : ℝ) ^ (-(j : ℤ)) * ((1 + (2 : ℝ) ^ n * ‖y‖) ^ 2 *
          ‖∑ ν ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), a ν * fourier ν y‖) := by ring
    _ ≤ (2 : ℝ) ^ (-(j : ℤ)) * (14 * C₀ * w * (2 : ℝ) ^ n) := by gcongr
    _ = 14 * C₀ * w * (2 : ℝ) ^ ((n : ℤ) - (j : ℤ)) := by
        rw [show (2 : ℝ) ^ (-(j : ℤ)) * (14 * C₀ * w * (2 : ℝ) ^ n) =
          14 * C₀ * w * ((2 : ℝ) ^ n * (2 : ℝ) ^ (-(j : ℤ))) by ring]
        congr 1; rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), sub_eq_add_neg]

private lemma integral_inv_sq_norm (n : ℕ) :
    ∫ y : UnitAddCircle, 1 / (1 + (2 : ℝ) ^ n * ‖y‖) ^ 2 ≤ 2 * (2 : ℝ) ^ (-(n : ℤ)) := by
  let f : UnitAddCircle → ℝ := fun y ↦ 1 / (1 + (2 : ℝ) ^ n * ‖y‖) ^ 2
  rw [← UnitAddCircle.intervalIntegral_preimage (-1 / 2) f, show (-1 / 2 : ℝ) + 1 = 1 / 2 by ring]
  have hcongr : ∫ x in (-1 / 2 : ℝ)..(1 / 2), f (x : UnitAddCircle) =
      ∫ x in (-1 / 2 : ℝ)..(1 / 2), 1 / (1 + (2 : ℝ) ^ n * |x|) ^ 2 :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at hx
      dsimp only [f]
      rw [(AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr
        (by rw [abs_one]; exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)]
  let g : ℝ → ℝ := fun x ↦ 1 / (1 + (2 : ℝ) ^ n * |x|) ^ 2
  have hg_int : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b ↦
    (continuous_const.div ((continuous_const.add (continuous_const.mul continuous_abs)).pow 2)
      fun x ↦ (by positivity : (0 : ℝ) < (1 + (2 : ℝ) ^ n * |x|) ^ 2).ne').intervalIntegrable a b
  rw [hcongr, ← intervalIntegral.integral_add_adjacent_intervals (hg_int (-1 / 2) 0)
    (hg_int 0 (1 / 2))]
  have hsymm : ∫ x in (-1 / 2 : ℝ)..0, g x = ∫ x in (0 : ℝ)..(1 / 2), g x := by
    have hcomp := intervalIntegral.integral_comp_neg (f := g) (a := (-1 / 2 : ℝ)) (b := 0)
    rw [show (fun x : ℝ ↦ g (-x)) = g from funext fun x ↦ by dsimp [g]; rw [abs_neg],
      neg_zero, show -(-1 / 2 : ℝ) = 1 / 2 by ring] at hcomp
    exact hcomp
  have hpos_le : ∫ t in (0 : ℝ)..(1 / 2), g t ≤ (2 : ℝ) ^ (-(n : ℤ)) := by
    have hpos_eq : ∫ t in (0 : ℝ)..(1 / 2), g t =
        ∫ t in (0 : ℝ)..(1 / 2), 1 / (1 + (2 : ℝ) ^ n * t) ^ 2 :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht; dsimp [g]; rw [abs_of_nonneg ht.1]
    let F : ℝ → ℝ := fun t ↦ -((2 : ℝ) ^ (-(n : ℤ))) / (1 + (2 : ℝ) ^ n * t)
    have hF : ∀ t ∈ uIcc (0 : ℝ) (1 / 2),
        HasDerivAt F (1 / (1 + (2 : ℝ) ^ n * t) ^ 2) t := fun t ht ↦ by
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
      have hp : 0 < 1 + (2 : ℝ) ^ n * t := by
        linarith [mul_nonneg (pow_nonneg (zero_le_two (α := ℝ)) n) ht.1]
      have hd : HasDerivAt (fun s ↦ 1 + (2 : ℝ) ^ n * s) ((2 : ℝ) ^ n) t := by
        simpa using ((hasDerivAt_id t).const_mul ((2 : ℝ) ^ n)).const_add 1
      convert (hd.inv hp.ne').const_mul (-((2 : ℝ) ^ (-(n : ℤ)))) using 1
      · funext s; simp [F, div_eq_mul_inv]
      · rw [zpow_neg, zpow_natCast]; field_simp [hp.ne']
    have hint : IntervalIntegrable (fun t : ℝ ↦ 1 / (1 + (2 : ℝ) ^ n * t) ^ 2) volume 0 (1 / 2) :=
      (continuousOn_const.div (by fun_prop) fun t ht ↦ by
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
        have : 1 ≤ 1 + (2 : ℝ) ^ n * t := by
          linarith [mul_nonneg (pow_nonneg (zero_le_two (α := ℝ)) n) ht.1]
        positivity).intervalIntegrable
    rw [hpos_eq, intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]; dsimp [F]
    have hle : -((2 : ℝ) ^ (-(n : ℤ))) / (1 + (2 : ℝ) ^ n * (1 / 2)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)
    simp only [mul_zero, add_zero, div_one, sub_neg_eq_add]; linarith
  rw [hsymm]; linarith

private lemma sum_inv_sq_norm_le (n j : ℕ) (x : UnitAddCircle) :
    ∑ k ∈ Finset.range (2 ^ j),
      1 / (1 + (2 : ℝ) ^ n *
        ‖x - ((((k : ℝ) * (2 : ℝ) ^ (-(j : ℤ))) : ℝ) : UnitAddCircle)‖) ^ 2 ≤
      8 * (2 : ℝ) ^ ((j : ℤ) - (n : ℤ)) * (1 + (2 : ℝ) ^ ((n : ℤ) - (j : ℤ))) ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ 1 / (1 + (2 : ℝ) ^ n * ‖x - (t : UnitAddCircle)‖) ^ 2
  have hg_cont : Continuous g :=
    continuous_const.div ((continuous_const.add (continuous_const.mul
      (continuous_norm.comp (continuous_const.sub continuous_quotient_mk')))).pow 2)
      fun t ↦ (by positivity : (0 : ℝ) < (1 + (2 : ℝ) ^ n * ‖x - (t : UnitAddCircle)‖) ^ 2).ne'
  have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  let α : ℝ := 1 + (2 : ℝ) ^ ((n : ℤ) - (j : ℤ))
  have hstep : ∀ k ∈ Finset.range (2 ^ j),
      1 / (1 + (2 : ℝ) ^ n *
          ‖x - ((((k : ℝ) * (2 : ℝ) ^ (-(j : ℤ))) : ℝ) : UnitAddCircle)‖) ^ 2 ≤
        (2 : ℝ) ^ j * α ^ 2 *
          ∫ t in ((k : ℝ) / (2 : ℝ) ^ j)..(((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ j), g t := by
    intro k _
    let a : ℝ := (k : ℝ) / (2 : ℝ) ^ j; let b : ℝ := ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ j
    have hab : a ≤ b := div_le_div_of_nonneg_right (by push_cast; linarith) h2j_pos.le
    have hlen : b - a = ((2 : ℝ) ^ j)⁻¹ := by
      dsimp [a, b]; rw [← sub_div]; push_cast; rw [add_sub_cancel_left, one_div]
    let yk : UnitAddCircle := x - ((((k : ℝ) * (2 : ℝ) ^ (-(j : ℤ))) : ℝ) : UnitAddCircle)
    have hpt : ∀ t ∈ Icc a b, 1 / (1 + (2 : ℝ) ^ n * ‖yk‖) ^ 2 ≤ α ^ 2 * g t := fun t ht ↦ by
      have htd : ‖x - (t : UnitAddCircle)‖ ≤ ‖yk‖ + (2 : ℝ) ^ (-(j : ℤ)) := by
        have hsum : yk + (((a - t) : ℝ) : UnitAddCircle) = x - (t : UnitAddCircle) := by
          dsimp [yk, a]; rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv]; abel
        have h2 := norm_add_le yk ((((a - t) : ℝ) : UnitAddCircle)); rw [hsum] at h2
        have h3 : ‖(((a - t) : ℝ) : UnitAddCircle)‖ ≤ (2 : ℝ) ^ (-(j : ℤ)) := by
          refine (QuotientAddGroup.norm_mk_le_norm (m := a - t)).trans ?_
          rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (by linarith [ht.1]), zpow_neg,
            zpow_natCast, ← hlen]; linarith [ht.2]
        linarith
      have hden : 1 + (2 : ℝ) ^ n * ‖x - (t : UnitAddCircle)‖ ≤ α * (1 + (2 : ℝ) ^ n * ‖yk‖) := by
        have hpr : (2 : ℝ) ^ n * (2 : ℝ) ^ (-(j : ℤ)) = (2 : ℝ) ^ ((n : ℤ) - (j : ℤ)) := by
          rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), sub_eq_add_neg]
        calc 1 + (2 : ℝ) ^ n * ‖x - (t : UnitAddCircle)‖
            ≤ 1 + (2 : ℝ) ^ n * (‖yk‖ + (2 : ℝ) ^ (-(j : ℤ))) := by gcongr
          _ = 1 + (2 : ℝ) ^ ((n : ℤ) - (j : ℤ)) + (2 : ℝ) ^ n * ‖yk‖ := by rw [mul_add, hpr]; ring
          _ ≤ α * (1 + (2 : ℝ) ^ n * ‖yk‖) := by
              dsimp [α]; nlinarith [mul_nonneg (zpow_nonneg (zero_le_two (α := ℝ)) ((n : ℤ) - j))
                (mul_nonneg (pow_nonneg (zero_le_two (α := ℝ)) n) (norm_nonneg yk))]
      dsimp only [g]
      have hp1 : 0 < 1 + (2 : ℝ) ^ n * ‖x - (t : UnitAddCircle)‖ := by positivity
      have hp2 : 0 < 1 + (2 : ℝ) ^ n * ‖yk‖ := by positivity
      rw [mul_one_div, le_div_iff₀ (sq_pos_of_pos hp1), div_mul_eq_mul_div, one_mul,
        div_le_iff₀ (sq_pos_of_pos hp2), ← mul_pow]
      exact pow_le_pow_left₀ hp1.le hden 2
    have hint := intervalIntegral.integral_mono_on (μ := volume) hab intervalIntegrable_const
      ((hg_cont.const_mul (α ^ 2)).intervalIntegrable a b) hpt
    rw [intervalIntegral.integral_const, hlen, smul_eq_mul, intervalIntegral.integral_const_mul]
      at hint
    calc 1 / (1 + (2 : ℝ) ^ n * ‖yk‖) ^ 2
        = (2 : ℝ) ^ j * (((2 : ℝ) ^ j)⁻¹ * (1 / (1 + (2 : ℝ) ^ n * ‖yk‖) ^ 2)) := by
          rw [← mul_assoc, mul_inv_cancel₀ h2j_pos.ne', one_mul]
      _ ≤ (2 : ℝ) ^ j * α ^ 2 * ∫ t in a..b, g t := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hint h2j_pos.le
  have hpart : ∀ K : ℕ, ∑ k ∈ Finset.range K,
      ∫ t in ((k : ℝ) / (2 : ℝ) ^ j)..(((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ j), g t =
      ∫ t in (0 : ℝ)..((K : ℝ) / (2 : ℝ) ^ j), g t := fun K ↦ by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, ih, intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)]
  have hint_tot : ∫ t in (0 : ℝ)..1, g t ≤ 2 * (2 : ℝ) ^ (-(n : ℤ)) := by
    rw [intervalIntegral.integral_of_le zero_le_one, zero_add 1 |> Eq.symm,
      UnitAddCircle.integral_preimage 0 (fun y : UnitAddCircle ↦
        1 / (1 + (2 : ℝ) ^ n * ‖x - y‖) ^ 2),
      integral_sub_left_eq_self
        (fun y : UnitAddCircle ↦ 1 / (1 + (2 : ℝ) ^ n * ‖y‖) ^ 2) volume x]
    exact integral_inv_sq_norm n
  calc ∑ k ∈ Finset.range (2 ^ j),
        1 / (1 + (2 : ℝ) ^ n *
          ‖x - ((((k : ℝ) * (2 : ℝ) ^ (-(j : ℤ))) : ℝ) : UnitAddCircle)‖) ^ 2
      ≤ ((2 : ℝ) ^ j * α ^ 2) * ∑ k ∈ Finset.range (2 ^ j),
          ∫ t in ((k : ℝ) / (2 : ℝ) ^ j)..(((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ j), g t := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hstep
    _ = ((2 : ℝ) ^ j * α ^ 2) * ∫ t in (0 : ℝ)..1, g t := by
        rw [hpart (2 ^ j), Nat.cast_pow, Nat.cast_ofNat, div_self h2j_pos.ne']
    _ ≤ ((2 : ℝ) ^ j * α ^ 2) * (2 * (2 : ℝ) ^ (-(n : ℤ))) := by gcongr
    _ ≤ 8 * (2 : ℝ) ^ ((j : ℤ) - (n : ℤ)) * α ^ 2 := by
        have hpow : (2 : ℝ) ^ j * (2 : ℝ) ^ (-(n : ℤ)) = (2 : ℝ) ^ ((j : ℤ) - (n : ℤ)) := by
          rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), sub_eq_add_neg]
        have : 0 < (2 : ℝ) ^ ((j : ℤ) - (n : ℤ)) * α ^ 2 := by positivity
        linarith [show ((2 : ℝ) ^ j * α ^ 2) * (2 * (2 : ℝ) ^ (-(n : ℤ))) =
          2 * (2 : ℝ) ^ ((j : ℤ) - (n : ℤ)) * α ^ 2 by rw [← hpow]; ring]

/-- Combined 1D Schur bounds for `atomBlockKernel1D`: both the Haar integral and the dyadic
lattice sum decay at rate `2^{-(n - j)(L - 2)}` for `n > j` and scale as `2^{-j}` and `1`
respectively for `n ≤ j`. -/
theorem exists_atomBlockKernel1D_schur_bounds {φ : ℕ → ℝ → ℝ} (hφ : IsDyadicUnityDecomp φ)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hsupp : tsupport ψ ⊆ Ioo (0 : ℝ) 1) (L : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n j : ℕ,
      (∫ y : UnitAddCircle, ‖atomBlockKernel1D φ ψ n j y‖ ≤
        C * (if n ≤ j then 1 else (2 : ℝ) ^ (-((n - j : ℕ) : ℝ) * (L : ℝ))) *
          (2 : ℝ) ^ (-(j : ℤ))) ∧
      (∀ x : UnitAddCircle,
        ∑ k ∈ Finset.range (2 ^ j),
          ‖atomBlockKernel1D φ ψ n j
            (x - ((((k : ℝ) * (2 : ℝ) ^ (-(j : ℤ))) : ℝ) : UnitAddCircle))‖ ≤
          C * (if n ≤ j then 1 else (2 : ℝ) ^ (-((n - j : ℕ) : ℝ) * ((L : ℝ) - 2)))) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_atomBlockKernel1D_pointwise hφ hψ hsupp L
  refine ⟨32 * C₀, by positivity, fun n j ↦ ⟨?_, ?_⟩⟩
  · let w : ℝ := if n ≤ j then 1 else (2 : ℝ) ^ (-((n - j : ℕ) : ℝ) * (L : ℝ))
    have hw_pos : 0 < w := by dsimp [w]; split_ifs <;> positivity
    have hK_int : Integrable (fun y : UnitAddCircle ↦ ‖atomBlockKernel1D φ ψ n j y‖) volume :=
      (continuous_atomBlockKernel1D φ ψ n j).norm.integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have hD_int : Integrable
        (fun y : UnitAddCircle ↦ 1 / (1 + (2 : ℝ) ^ n * ‖y‖) ^ 2) volume :=
      (continuous_const.div ((continuous_const.add
        (continuous_const.mul continuous_norm)).pow 2)
        fun y ↦ (by positivity : (0 : ℝ) < (1 + (2 : ℝ) ^ n * ‖y‖) ^ 2).ne'
        ).integrable_of_hasCompactSupport (.of_compactSpace _)
    calc ∫ y : UnitAddCircle, ‖atomBlockKernel1D φ ψ n j y‖
        ≤ (C₀ * w * (2 : ℝ) ^ ((n : ℤ) - (j : ℤ))) *
            ∫ y : UnitAddCircle, 1 / (1 + (2 : ℝ) ^ n * ‖y‖) ^ 2 := by
          rw [← integral_const_mul]
          exact integral_mono hK_int (hD_int.const_mul _) fun y ↦ by
            rw [mul_one_div]; exact hC₀ n j y
      _ ≤ (C₀ * w * (2 : ℝ) ^ ((n : ℤ) - (j : ℤ))) * (2 * (2 : ℝ) ^ (-(n : ℤ))) := by
          gcongr; exact integral_inv_sq_norm n
      _ = 2 * C₀ * w * (2 : ℝ) ^ (-(j : ℤ)) := by
          rw [show (C₀ * w * (2 : ℝ) ^ ((n : ℤ) - (j : ℤ))) * (2 * (2 : ℝ) ^ (-(n : ℤ))) =
            2 * C₀ * w * ((2 : ℝ) ^ ((n : ℤ) - (j : ℤ)) * (2 : ℝ) ^ (-(n : ℤ))) by ring]
          congr 1; rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
      _ ≤ 32 * C₀ * w * (2 : ℝ) ^ (-(j : ℤ)) := by gcongr; norm_num
  · intro x
    let w : ℝ := if n ≤ j then 1 else (2 : ℝ) ^ (-((n - j : ℕ) : ℝ) * (L : ℝ))
    have hw_pos : 0 < w := by dsimp [w]; split_ifs <;> positivity
    calc ∑ k ∈ Finset.range (2 ^ j),
          ‖atomBlockKernel1D φ ψ n j
            (x - ((((k : ℝ) * (2 : ℝ) ^ (-(j : ℤ))) : ℝ) : UnitAddCircle))‖
        ≤ (C₀ * w * (2 : ℝ) ^ ((n : ℤ) - (j : ℤ))) *
            (8 * (2 : ℝ) ^ ((j : ℤ) - (n : ℤ)) *
              (1 + (2 : ℝ) ^ ((n : ℤ) - (j : ℤ))) ^ 2) := by
          refine ((Finset.sum_le_sum fun k _ ↦ ?_).trans_eq (Finset.mul_sum _ _ _).symm).trans
            (mul_le_mul_of_nonneg_left (sum_inv_sq_norm_le n j x) (by positivity))
          rw [mul_one_div]; exact hC₀ n j _
      _ = 8 * C₀ * (w * (1 + (2 : ℝ) ^ ((n : ℤ) - (j : ℤ))) ^ 2) := by
          have hcanc : (2 : ℝ) ^ ((n : ℤ) - (j : ℤ)) * (2 : ℝ) ^ ((j : ℤ) - (n : ℤ)) = 1 := by
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
              show (n : ℤ) - (j : ℤ) + ((j : ℤ) - (n : ℤ)) = 0 by ring, zpow_zero]
          calc (C₀ * w * (2 : ℝ) ^ ((n : ℤ) - (j : ℤ))) *
                (8 * (2 : ℝ) ^ ((j : ℤ) - (n : ℤ)) * (1 + (2 : ℝ) ^ ((n : ℤ) - (j : ℤ))) ^ 2)
              = 8 * C₀ * (w * ((2 : ℝ) ^ ((n : ℤ) - (j : ℤ)) *
                  (2 : ℝ) ^ ((j : ℤ) - (n : ℤ))) *
                    (1 + (2 : ℝ) ^ ((n : ℤ) - (j : ℤ))) ^ 2) := by ring
            _ = 8 * C₀ * (w * (1 + (2 : ℝ) ^ ((n : ℤ) - (j : ℤ))) ^ 2) := by rw [hcanc, mul_one]
      _ ≤ 32 * C₀ * (if n ≤ j then 1 else (2 : ℝ) ^ (-((n - j : ℕ) : ℝ) * ((L : ℝ) - 2))) := by
          by_cases hnj : n ≤ j
          · simp only [w, hnj, ↓reduceIte, one_mul, mul_one]
            have hle1 : (2 : ℝ) ^ ((n : ℤ) - (j : ℤ)) ≤ 1 :=
              zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
            have hsq4 : (1 + (2 : ℝ) ^ ((n : ℤ) - (j : ℤ))) ^ 2 ≤ 4 := by
              nlinarith [zpow_nonneg (zero_le_two (α := ℝ)) ((n : ℤ) - (j : ℤ))]
            nlinarith
          · simp only [w, hnj, ↓reduceIte]
            have hgt : j < n := Nat.lt_of_not_ge hnj
            have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℤ) - (j : ℤ)) :=
              one_le_zpow₀ (by norm_num) (by omega)
            have hle_two : 1 + (2 : ℝ) ^ ((n : ℤ) - (j : ℤ)) ≤
                2 * (2 : ℝ) ^ ((n : ℤ) - (j : ℤ)) := by linarith
            have hsq : (1 + (2 : ℝ) ^ ((n : ℤ) - (j : ℤ))) ^ 2 ≤
                4 * (2 : ℝ) ^ (2 * ((n - j : ℕ) : ℝ)) := by
              refine (pow_le_pow_left₀ (by positivity) hle_two 2).trans_eq ?_
              rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]; congr 1
              rw [← Real.rpow_intCast, ← Real.rpow_natCast _ 2,
                ← Real.rpow_mul (zero_le_two (α := ℝ))]
              congr 1; rw [Nat.cast_sub hgt.le]; push_cast; ring
            calc 8 * C₀ * ((2 : ℝ) ^ (-((n - j : ℕ) : ℝ) * (L : ℝ)) *
                  (1 + (2 : ℝ) ^ ((n : ℤ) - (j : ℤ))) ^ 2)
                ≤ 8 * C₀ * ((2 : ℝ) ^ (-((n - j : ℕ) : ℝ) * (L : ℝ)) *
                    (4 * (2 : ℝ) ^ (2 * ((n - j : ℕ) : ℝ)))) := by gcongr
              _ = 32 * C₀ * ((2 : ℝ) ^ (-((n - j : ℕ) : ℝ) * (L : ℝ)) *
                    (2 : ℝ) ^ (2 * ((n - j : ℕ) : ℝ))) := by ring
              _ = 32 * C₀ * (2 : ℝ) ^ (-((n - j : ℕ) : ℝ) * ((L : ℝ) - 2)) := by
                  congr 1; rw [← Real.rpow_add (two_pos (α := ℝ))]; congr 1; ring

end KernelBounds1D

end UnitAddTorus
