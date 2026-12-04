/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.BozaCarroDiscreteHardy.LatticeCubes
public import Mathlib.MeasureTheory.Measure.Count

import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Discrete Dyadic Maximal Operator and Weak-`(q, q)` Bounds on `ℤ^n`

Foundational dyadic maximal and stopping-time theory on `ℤ^n` (`Fin n → ℤ`), proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Discrete dyadic maximal operator
   (`PaperLib.BozaCarroDiscreteHardy.discreteDyadicMaximalENorm`)**:
   sublinearity, scaling homogeneity, pointwise dominance `‖f j‖ₑ ≤ M_d f j`, and Jensen
   `q`-power estimate `discreteDyadicMaximalENorm_rpow_le` (`1 ≤ q`).
2. **Dyadic stopping-time decomposition (`PaperLib.BozaCarroDiscreteHardy.dyadicStopOmega`,
   `PaperLib.BozaCarroDiscreteHardy.dyadicStopCubes`,
   `PaperLib.BozaCarroDiscreteHardy.dyadicStop_props`)**:
   maximal dyadic cubes at level `t > 0` with pairwise disjointness and monotonicity in `t`.
3. **Weak-`(q, q)` bounds (`1 ≤ q < ∞`)**: weak-`(1, 1)` inequality
   (`PaperLib.BozaCarroDiscreteHardy.measure_count_discreteDyadicMaximalENorm_gt_le_one`) and
   weak-`(q, q)`
   inequalities (`PaperLib.BozaCarroDiscreteHardy.measure_count_discreteDyadicMaximalENorm_gt_le`,
   `PaperLib.BozaCarroDiscreteHardy.measure_count_discreteDyadicMaximalENorm_gt_le_eLpNorm`).

## Main definitions

* `PaperLib.BozaCarroDiscreteHardy.discreteDyadicMaximalENorm`: discrete dyadic Hardy–Littlewood
  maximal
  operator on `ℤ^n`.
* `PaperLib.BozaCarroDiscreteHardy.dyadicCubeAvg`: average of `‖f‖` over a discrete dyadic cube.
* `PaperLib.BozaCarroDiscreteHardy.dyadicStopOmega`,
  `PaperLib.BozaCarroDiscreteHardy.dyadicStopScale`,
  `PaperLib.BozaCarroDiscreteHardy.dyadicStopCubes`: dyadic stopping-time superlevel set, maximal
  stopping scale, and maximal stopping cubes at threshold `t > 0`.

## Main results

* `PaperLib.BozaCarroDiscreteHardy.discreteDyadicMaximalENorm_smul`,
  `PaperLib.BozaCarroDiscreteHardy.discreteDyadicMaximalENorm_add_le`,
  `PaperLib.BozaCarroDiscreteHardy.enorm_le_discreteDyadicMaximalENorm`,
  `PaperLib.BozaCarroDiscreteHardy.discreteDyadicMaximalENorm_rpow_le`: homogeneity, subadditivity,
  pointwise dominance, and Jensen `q`-power bound.
* `PaperLib.BozaCarroDiscreteHardy.dyadicStopOmega_mono`,
  `PaperLib.BozaCarroDiscreteHardy.dyadicCube_sub_lt_scale`,
  `PaperLib.BozaCarroDiscreteHardy.dyadicStop_props`: antitonicity in `t`, scale ordering, pairwise
  disjointness, and covering properties of the stopping-time cubes.
* `PaperLib.BozaCarroDiscreteHardy.measure_count_discreteDyadicMaximalENorm_gt_le_one`,
  `PaperLib.BozaCarroDiscreteHardy.measure_count_discreteDyadicMaximalENorm_gt_le`,
  `PaperLib.BozaCarroDiscreteHardy.measure_count_discreteDyadicMaximalENorm_gt_le_eLpNorm`: discrete
  weak-`(1, 1)` and weak-`(q, q)` inequalities on `ℤ^n`.

## References

* S. Boza and M. J. Carro, *Discrete Hardy spaces*, Studia Math. **129** (1998), 31–50.
* S. Boza and M. J. Carro, *Hardy spaces on `ℤ^N`*, Proc. Roy. Soc. Edinburgh Sect. A **132**
  (2002), 25–43.
-/

public section

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace PaperLib.BozaCarroDiscreteHardy

section DyadicMaximal

/-- Discrete dyadic Hardy–Littlewood maximal operator on `ℤ^n`:
`M_d f(j) = sup_{r ≥ 0} |D_{r, idx(r, j)}|^{-1} ∑_{i ∈ D_{r, idx(r, j)}} ‖f i‖`. -/
noncomputable def discreteDyadicMaximalENorm {n : ℕ} (f : (Fin n → ℤ) → ℂ)
    (j : Fin n → ℤ) : ℝ≥0∞ :=
  ⨆ r : ℕ, ENNReal.ofReal
    ((∑ i ∈ discreteDyadicCube r (discreteDyadicCubeIndex r j), ‖f i‖) /
      ((discreteDyadicCube r (discreteDyadicCubeIndex r j)).card : ℝ))

/-- Definitional unfolding of `discreteDyadicMaximalENorm`. -/
theorem discreteDyadicMaximalENorm_def {n : ℕ} (f : (Fin n → ℤ) → ℂ) (j : Fin n → ℤ) :
    discreteDyadicMaximalENorm f j =
      ⨆ r : ℕ, ENNReal.ofReal
        ((∑ i ∈ discreteDyadicCube r (discreteDyadicCubeIndex r j), ‖f i‖) /
          ((discreteDyadicCube r (discreteDyadicCubeIndex r j)).card : ℝ)) := by
  unfold discreteDyadicMaximalENorm; rfl

/-- The discrete dyadic maximal operator vanishes on the zero function. -/
@[simp] theorem discreteDyadicMaximalENorm_zero {n : ℕ} (j : Fin n → ℤ) :
    discreteDyadicMaximalENorm (0 : (Fin n → ℤ) → ℂ) j = 0 := by
  simp [discreteDyadicMaximalENorm_def]

/-- Positive homogeneity of `discreteDyadicMaximalENorm` under scalar multiplication. -/
theorem discreteDyadicMaximalENorm_smul {n : ℕ} (c : ℂ) (f : (Fin n → ℤ) → ℂ)
    (j : Fin n → ℤ) :
    discreteDyadicMaximalENorm (c • f) j = ‖c‖ₑ * discreteDyadicMaximalENorm f j := by
  rw [discreteDyadicMaximalENorm_def, discreteDyadicMaximalENorm_def]
  have hterm : ∀ r : ℕ,
      ENNReal.ofReal
        ((∑ i ∈ discreteDyadicCube r (discreteDyadicCubeIndex r j), ‖(c • f) i‖) /
          ((discreteDyadicCube r (discreteDyadicCubeIndex r j)).card : ℝ)) =
      ‖c‖ₑ * ENNReal.ofReal
        ((∑ i ∈ discreteDyadicCube r (discreteDyadicCubeIndex r j), ‖f i‖) /
          ((discreteDyadicCube r (discreteDyadicCubeIndex r j)).card : ℝ)) := fun r ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, ← Finset.mul_sum, mul_div_assoc,
      ENNReal.ofReal_mul (norm_nonneg c), ofReal_norm]
  simp_rw [hterm]
  exact (ENNReal.mul_iSup ‖c‖ₑ _).symm

/-- Subadditivity of `discreteDyadicMaximalENorm`. -/
theorem discreteDyadicMaximalENorm_add_le {n : ℕ} (f g : (Fin n → ℤ) → ℂ) (j : Fin n → ℤ) :
    discreteDyadicMaximalENorm (f + g) j ≤
      discreteDyadicMaximalENorm f j + discreteDyadicMaximalENorm g j := by
  rw [discreteDyadicMaximalENorm_def]
  refine iSup_le fun r ↦ ?_
  let D := discreteDyadicCube r (discreteDyadicCubeIndex r j)
  have havg : (∑ i ∈ D, ‖(f + g) i‖) / (D.card : ℝ) ≤
      (∑ i ∈ D, ‖f i‖) / (D.card : ℝ) + (∑ i ∈ D, ‖g i‖) / (D.card : ℝ) := by
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact (Finset.sum_le_sum fun i _ ↦ norm_add_le _ _).trans_eq Finset.sum_add_distrib
  have h1 : ENNReal.ofReal ((∑ i ∈ D, ‖f i‖) / (D.card : ℝ)) ≤
      discreteDyadicMaximalENorm f j := by
    rw [discreteDyadicMaximalENorm_def]
    exact le_iSup (fun r' ↦ ENNReal.ofReal
      ((∑ i ∈ discreteDyadicCube r' (discreteDyadicCubeIndex r' j), ‖f i‖) /
        ((discreteDyadicCube r' (discreteDyadicCubeIndex r' j)).card : ℝ))) r
  have h2 : ENNReal.ofReal ((∑ i ∈ D, ‖g i‖) / (D.card : ℝ)) ≤
      discreteDyadicMaximalENorm g j := by
    rw [discreteDyadicMaximalENorm_def]
    exact le_iSup (fun r' ↦ ENNReal.ofReal
      ((∑ i ∈ discreteDyadicCube r' (discreteDyadicCubeIndex r' j), ‖g i‖) /
        ((discreteDyadicCube r' (discreteDyadicCubeIndex r' j)).card : ℝ))) r
  calc
    ENNReal.ofReal ((∑ i ∈ D, ‖(f + g) i‖) / (D.card : ℝ))
      ≤ ENNReal.ofReal ((∑ i ∈ D, ‖f i‖) / (D.card : ℝ) + (∑ i ∈ D, ‖g i‖) / (D.card : ℝ)) :=
        ENNReal.ofReal_le_ofReal havg
    _ = ENNReal.ofReal ((∑ i ∈ D, ‖f i‖) / (D.card : ℝ)) +
          ENNReal.ofReal ((∑ i ∈ D, ‖g i‖) / (D.card : ℝ)) :=
        ENNReal.ofReal_add (div_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
          (Nat.cast_nonneg _)) (div_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
          (Nat.cast_nonneg _))
    _ ≤ discreteDyadicMaximalENorm f j + discreteDyadicMaximalENorm g j := add_le_add h1 h2

/-- Pointwise dominance `‖f j‖ₑ ≤ discreteDyadicMaximalENorm f j` from the `r = 0` cube. -/
theorem enorm_le_discreteDyadicMaximalENorm {n : ℕ} (f : (Fin n → ℤ) → ℂ) (j : Fin n → ℤ) :
    ‖f j‖ₑ ≤ discreteDyadicMaximalENorm f j := by
  have hidx : discreteDyadicCubeIndex 0 j = j := by rw [discreteDyadicCubeIndex_zero]
  have hr0 : ENNReal.ofReal
      ((∑ i ∈ discreteDyadicCube 0 (discreteDyadicCubeIndex 0 j), ‖f i‖) /
        ((discreteDyadicCube 0 (discreteDyadicCubeIndex 0 j)).card : ℝ)) = ‖f j‖ₑ := by
    rw [hidx, discreteDyadicCube_zero, Finset.sum_singleton, Finset.card_singleton,
      Nat.cast_one, div_one, ofReal_norm]
  rw [← hr0, discreteDyadicMaximalENorm_def]
  exact le_iSup (fun r ↦ ENNReal.ofReal
    ((∑ i ∈ discreteDyadicCube r (discreteDyadicCubeIndex r j), ‖f i‖) /
      ((discreteDyadicCube r (discreteDyadicCubeIndex r j)).card : ℝ))) 0

private lemma avg_rpow_le_rpow_avg {ι : Type*} (D : Finset ι) (hD : D.Nonempty)
    (g : ι → ℝ) (hg : ∀ i ∈ D, 0 ≤ g i) {q : ℝ} (hq : 1 ≤ q) :
    ((∑ i ∈ D, g i) / (D.card : ℝ)) ^ q ≤ (∑ i ∈ D, g i ^ q) / (D.card : ℝ) := by
  have hDpos : (0 : ℝ) < (D.card : ℝ) := Nat.cast_pos.mpr hD.card_pos
  have hj := Real.rpow_arith_mean_le_arith_mean_rpow D (fun _ ↦ (D.card : ℝ)⁻¹) g
    (fun _ _ ↦ inv_nonneg.mpr hDpos.le)
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hDpos.ne']) hg hq
  simp_rw [← Finset.mul_sum, inv_mul_eq_div] at hj
  exact hj

/-- Pointwise Jensen bound `(M_d f j)^q ≤ M_d (‖f‖^q) j` for exponents `1 ≤ q`. -/
theorem discreteDyadicMaximalENorm_rpow_le {n : ℕ} (f : (Fin n → ℤ) → ℂ) (j : Fin n → ℤ)
    {q : ℝ} (hq : 1 ≤ q) :
    discreteDyadicMaximalENorm f j ^ q ≤
      discreteDyadicMaximalENorm (fun i ↦ ((‖f i‖ ^ q : ℝ) : ℂ)) j := by
  have hqpos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  rw [discreteDyadicMaximalENorm_def, discreteDyadicMaximalENorm_def,
    ENNReal.iSup_rpow_of_pos hqpos]
  refine iSup_le fun r ↦ ?_
  let D := discreteDyadicCube r (discreteDyadicCubeIndex r j)
  have havg : ((∑ i ∈ D, ‖f i‖) / (D.card : ℝ)) ^ q ≤
      (∑ i ∈ D, ‖((‖f i‖ ^ q : ℝ) : ℂ)‖) / (D.card : ℝ) := by
    have h1 := avg_rpow_le_rpow_avg D (isDiscreteCube_discreteDyadicCube r _).nonempty
      (fun i ↦ ‖f i‖) (fun _ _ ↦ norm_nonneg _) hq
    refine h1.trans_eq ?_
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have hnn : 0 ≤ (∑ i ∈ D, ‖f i‖) / (D.card : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Nat.cast_nonneg _)
  have hrpow : ENNReal.ofReal ((∑ i ∈ D, ‖f i‖) / (D.card : ℝ)) ^ q =
      ENNReal.ofReal (((∑ i ∈ D, ‖f i‖) / (D.card : ℝ)) ^ q) :=
    ENNReal.ofReal_rpow_of_nonneg hnn hqpos.le
  refine hrpow.trans_le ((ENNReal.ofReal_le_ofReal havg).trans ?_)
  exact le_iSup (fun r' ↦ ENNReal.ofReal
    ((∑ i ∈ discreteDyadicCube r' (discreteDyadicCubeIndex r' j),
        ‖((‖f i‖ ^ q : ℝ) : ℂ)‖) /
      ((discreteDyadicCube r' (discreteDyadicCubeIndex r' j)).card : ℝ))) r

/-- Average of `‖f‖` over the discrete dyadic cube `D_{r, k}`. -/
@[expose] noncomputable def dyadicCubeAvg {n : ℕ} (f : (Fin n → ℤ) → ℂ) (r : ℕ)
    (k : Fin n → ℤ) : ℝ :=
  (∑ i ∈ discreteDyadicCube r k, ‖f i‖) / ((discreteDyadicCube r k).card : ℝ)

/-- Definitional unfolding of `dyadicCubeAvg`. -/
theorem dyadicCubeAvg_def {n : ℕ} (f : (Fin n → ℤ) → ℂ) (r : ℕ) (k : Fin n → ℤ) :
    dyadicCubeAvg f r k =
      (∑ i ∈ discreteDyadicCube r k, ‖f i‖) / ((discreteDyadicCube r k).card : ℝ) := rfl

private noncomputable def dyadicStopPool {n : ℕ} (S : Finset (Fin n → ℤ)) (R : ℕ) :
    Finset (Fin n → ℤ) :=
  (Finset.range R).biUnion fun r ↦
    S.biUnion fun i ↦ discreteDyadicCube r (discreteDyadicCubeIndex r i)

/-- Finite superlevel set `{j ∈ pool(S, R) | t < M_d f(j)}`. -/
noncomputable def dyadicStopOmega {n : ℕ} (f : (Fin n → ℤ) → ℂ) (S : Finset (Fin n → ℤ))
    (R : ℕ) (t : ℝ) : Finset (Fin n → ℤ) :=
  (dyadicStopPool S R).filter fun j ↦ ENNReal.ofReal t < discreteDyadicMaximalENorm f j

/-- Antitonicity of `dyadicStopOmega` in the threshold `t`. -/
theorem dyadicStopOmega_mono {n : ℕ} (f : (Fin n → ℤ) → ℂ) (S : Finset (Fin n → ℤ)) (R : ℕ)
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    dyadicStopOmega f S R t₂ ⊆ dyadicStopOmega f S R t₁ := fun _ hj ↦ by
  simp only [dyadicStopOmega, Finset.mem_filter] at hj ⊢
  exact ⟨hj.1, (ENNReal.ofReal_le_ofReal ht).trans_lt hj.2⟩

/-- Maximal stopping scale `< R` at `j` where the dyadic average of `‖f‖` exceeds `t`. -/
@[expose] noncomputable def dyadicStopScale {n : ℕ} (f : (Fin n → ℤ) → ℂ) (R : ℕ) (t : ℝ)
    (j : Fin n → ℤ) : ℕ :=
  let A := (Finset.range R).filter fun r ↦ t < dyadicCubeAvg f r (discreteDyadicCubeIndex r j)
  if h : A.Nonempty then A.max' h else 0

/-- Definitional unfolding of `dyadicStopScale`. -/
theorem dyadicStopScale_def {n : ℕ} (f : (Fin n → ℤ) → ℂ) (R : ℕ) (t : ℝ)
    (j : Fin n → ℤ) :
    dyadicStopScale f R t j =
      let A := (Finset.range R).filter fun r ↦ t < dyadicCubeAvg f r (discreteDyadicCubeIndex r j)
      if h : A.Nonempty then A.max' h else 0 := rfl

/-- Maximal dyadic Calderón–Zygmund stopping cubes covering `dyadicStopOmega f S R t`. -/
@[expose] noncomputable def dyadicStopCubes {n : ℕ} (f : (Fin n → ℤ) → ℂ)
    (S : Finset (Fin n → ℤ)) (R : ℕ) (t : ℝ) : Finset (ℕ × (Fin n → ℤ)) :=
  (dyadicStopOmega f S R t).image fun j ↦
    (dyadicStopScale f R t j, discreteDyadicCubeIndex (dyadicStopScale f R t j) j)

/-- Definitional unfolding of `dyadicStopCubes`. -/
theorem dyadicStopCubes_def {n : ℕ} (f : (Fin n → ℤ) → ℂ) (S : Finset (Fin n → ℤ))
    (R : ℕ) (t : ℝ) :
    dyadicStopCubes f S R t =
      (dyadicStopOmega f S R t).image fun j ↦
        (dyadicStopScale f R t j, discreteDyadicCubeIndex (dyadicStopScale f R t j) j) := rfl

/-- Proper containment between two discrete dyadic cubes forces a strictly smaller scale. -/
theorem dyadicCube_sub_lt_scale {n : ℕ} (hn : 0 < n) {r₁ r₂ : ℕ} {k₁ k₂ : Fin n → ℤ}
    (hsub : discreteDyadicCube r₁ k₁ ⊆ discreteDyadicCube r₂ k₂)
    (hne : (r₁, k₁) ≠ (r₂, k₂)) : r₁ < r₂ := by
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · exact hlt
  · exfalso
    obtain ⟨j, hj⟩ := (isDiscreteCube_discreteDyadicCube r₁ k₁).nonempty
    have hk : k₁ = k₂ :=
      (mem_discreteDyadicCube_iff_index_eq.mp hj).symm.trans
        (mem_discreteDyadicCube_iff_index_eq.mp (hsub hj))
    exact hne (Prod.ext rfl hk)
  · exfalso
    have hcard_lt : (discreteDyadicCube r₂ k₂).card < (discreteDyadicCube r₁ k₁).card := by
      simp only [card_discreteDyadicCube]
      exact Nat.pow_lt_pow_left (Nat.pow_lt_pow_right (by norm_num) hgt) hn.ne'
    have hle := Finset.card_le_card hsub
    omega

/-- Fundamental properties of the discrete dyadic stopping-time cubes at threshold `t > 0`. -/
theorem dyadicStop_props {n : ℕ} (hn : 0 < n) {f : (Fin n → ℤ) → ℂ} {S : Finset (Fin n → ℤ)}
    (hf : ∀ j, j ∉ S → f j = 0) {R : ℕ} {t : ℝ} (ht : 0 < t)
    (hR : ∀ r ≥ R, ∀ k : Fin n → ℤ, dyadicCubeAvg f r k ≤ t) :
    (∀ j : Fin n → ℤ,
      j ∈ dyadicStopOmega f S R t ↔ ENNReal.ofReal t < discreteDyadicMaximalENorm f j) ∧
    (∀ j ∈ dyadicStopOmega f S R t, dyadicStopScale f R t j < R ∧
      t < dyadicCubeAvg f (dyadicStopScale f R t j)
        (discreteDyadicCubeIndex (dyadicStopScale f R t j) j) ∧
      ∀ r < R, t < dyadicCubeAvg f r (discreteDyadicCubeIndex r j) →
        r ≤ dyadicStopScale f R t j) ∧
    ((dyadicStopCubes f S R t : Set (ℕ × (Fin n → ℤ))).PairwiseDisjoint
      fun p ↦ discreteDyadicCube p.1 p.2) ∧
    (∀ p ∈ dyadicStopCubes f S R t, p.1 < R ∧ t < dyadicCubeAvg f p.1 p.2) ∧
    (∀ j : Fin n → ℤ, j ∈ dyadicStopOmega f S R t ↔
      ∃ p ∈ dyadicStopCubes f S R t, j ∈ discreteDyadicCube p.1 p.2) := by
  have hmem_iff : ∀ j : Fin n → ℤ,
      j ∈ dyadicStopOmega f S R t ↔ ENNReal.ofReal t < discreteDyadicMaximalENorm f j := by
    intro j
    simp only [dyadicStopOmega, dyadicStopPool, Finset.mem_filter, and_iff_right_iff_imp]
    intro hj
    rw [discreteDyadicMaximalENorm_def, lt_iSup_iff] at hj
    obtain ⟨r, hr⟩ := hj
    have havg_gt : t < dyadicCubeAvg f r (discreteDyadicCubeIndex r j) :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le).mp hr
    have hrR : r < R := by
      by_contra hge
      exact (hR r (not_lt.mp hge) _).not_gt havg_gt
    have hsum_pos : 0 < ∑ i ∈ discreteDyadicCube r (discreteDyadicCubeIndex r j), ‖f i‖ := by
      by_contra hle
      have hsum0 : ∑ i ∈ discreteDyadicCube r (discreteDyadicCubeIndex r j), ‖f i‖ = 0 :=
        le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      have havg0 : dyadicCubeAvg f r (discreteDyadicCubeIndex r j) = 0 := by
        simp [dyadicCubeAvg, hsum0]
      linarith
    obtain ⟨i, hiD, hi0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_pos.ne'
    have hiS : i ∈ S := by by_contra hnot; simp [hf i hnot] at hi0
    have hidx : discreteDyadicCubeIndex r j = discreteDyadicCubeIndex r i :=
      (mem_discreteDyadicCube_iff_index_eq.mp hiD).symm
    exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr hrR,
      Finset.mem_biUnion.mpr ⟨i, hiS, hidx ▸ mem_discreteDyadicCube_self r j⟩⟩
  have hscale_ne : ∀ j ∈ dyadicStopOmega f S R t,
      ((Finset.range R).filter
        fun r ↦ t < dyadicCubeAvg f r (discreteDyadicCubeIndex r j)).Nonempty :=
    fun j hj ↦ by
      have hj' := (hmem_iff j).mp hj
      rw [discreteDyadicMaximalENorm_def, lt_iSup_iff] at hj'
      obtain ⟨r, hr⟩ := hj'
      have havg_gt : t < dyadicCubeAvg f r (discreteDyadicCubeIndex r j) :=
        (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le).mp hr
      have hrR : r < R := by by_contra hge; exact (hR r (not_lt.mp hge) _).not_gt havg_gt
      exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrR, havg_gt⟩⟩
  have hscale : ∀ j ∈ dyadicStopOmega f S R t, dyadicStopScale f R t j < R ∧
      t < dyadicCubeAvg f (dyadicStopScale f R t j)
        (discreteDyadicCubeIndex (dyadicStopScale f R t j) j) ∧
      ∀ r < R, t < dyadicCubeAvg f r (discreteDyadicCubeIndex r j) →
        r ≤ dyadicStopScale f R t j := by
    intro j hj
    dsimp only [dyadicStopScale]
    split_ifs with hne
    · refine ⟨Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem _ hne)).1,
        (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2, fun r hr havg ↦ ?_⟩
      exact Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, havg⟩)
    · exact absurd (hscale_ne j hj) hne
  have hdisj : (dyadicStopCubes f S R t : Set (ℕ × (Fin n → ℤ))).PairwiseDisjoint
      fun p ↦ discreteDyadicCube p.1 p.2 := by
    intro p₁ hp₁ p₂ hp₂ hne
    rcases Finset.mem_image.mp hp₁ with ⟨j₁, hj₁, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨j₂, hj₂, rfl⟩
    by_contra hnot
    rcases discreteDyadicCube_nested_or_disjoint _ _ _ _ with hsub | hsub | hdj
    · have hlt := dyadicCube_sub_lt_scale hn hsub hne
      have hj₁_in : j₁ ∈ discreteDyadicCube (dyadicStopScale f R t j₂)
          (discreteDyadicCubeIndex (dyadicStopScale f R t j₂) j₂) :=
        hsub (mem_discreteDyadicCube_self _ _)
      have hidx : discreteDyadicCubeIndex (dyadicStopScale f R t j₂) j₁ =
          discreteDyadicCubeIndex (dyadicStopScale f R t j₂) j₂ :=
        mem_discreteDyadicCube_iff_index_eq.mp hj₁_in
      have hle := (hscale j₁ hj₁).2.2 _ (hscale j₂ hj₂).1 (hidx.symm ▸ (hscale j₂ hj₂).2.1)
      omega
    · have hlt := dyadicCube_sub_lt_scale hn hsub hne.symm
      have hj₂_in : j₂ ∈ discreteDyadicCube (dyadicStopScale f R t j₁)
          (discreteDyadicCubeIndex (dyadicStopScale f R t j₁) j₁) :=
        hsub (mem_discreteDyadicCube_self _ _)
      have hidx : discreteDyadicCubeIndex (dyadicStopScale f R t j₁) j₂ =
          discreteDyadicCubeIndex (dyadicStopScale f R t j₁) j₁ :=
        mem_discreteDyadicCube_iff_index_eq.mp hj₂_in
      have hle := (hscale j₂ hj₂).2.2 _ (hscale j₁ hj₁).1 (hidx.symm ▸ (hscale j₁ hj₁).2.1)
      omega
    · exact hnot hdj
  have hcube : ∀ p ∈ dyadicStopCubes f S R t, p.1 < R ∧ t < dyadicCubeAvg f p.1 p.2 := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨j, hj, rfl⟩
    exact ⟨(hscale j hj).1, (hscale j hj).2.1⟩
  have hmem_cubes : ∀ j : Fin n → ℤ, j ∈ dyadicStopOmega f S R t ↔
      ∃ p ∈ dyadicStopCubes f S R t, j ∈ discreteDyadicCube p.1 p.2 := by
    intro j
    constructor
    · intro hj
      exact ⟨_, Finset.mem_image_of_mem _ hj, mem_discreteDyadicCube_self _ _⟩
    · rintro ⟨p, hp, hjp⟩
      rw [hmem_iff, discreteDyadicMaximalENorm_def, lt_iSup_iff]
      refine ⟨p.1, ?_⟩
      rw [mem_discreteDyadicCube_iff_index_eq.mp hjp]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le).mpr (hcube p hp).2
  exact ⟨hmem_iff, hscale, hdisj, hcube, hmem_cubes⟩

/-- Discrete weak-`(1, 1)` inequality for the dyadic maximal operator on finitely supported
sequences in `ℤ^n`. -/
theorem measure_count_discreteDyadicMaximalENorm_gt_le_one {n : ℕ} {f : (Fin n → ℤ) → ℂ}
    {S : Finset (Fin n → ℤ)} (hf : ∀ j, j ∉ S → f j = 0) {t : ℝ} (ht : 0 < t) :
    Measure.count {j : Fin n → ℤ | ENNReal.ofReal t < discreteDyadicMaximalENorm f j} ≤
      ENNReal.ofReal (t⁻¹ * ∑ j ∈ S, ‖f j‖) := by
  classical
  let Ω : Set (Fin n → ℤ) :=
    {j : Fin n → ℤ | ENNReal.ofReal t < discreteDyadicMaximalENorm f j}
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hcube0 : ∀ r : ℕ, ∀ k : Fin 0 → ℤ, discreteDyadicCube r k = {0} := fun r k ↦ by
      ext x; simp [Subsingleton.elim x 0, discreteDyadicCube_def, mem_discreteCube]
    have hmax0 : ∀ j : Fin 0 → ℤ, discreteDyadicMaximalENorm f j = ‖f 0‖ₑ := fun j ↦ by
      simp [discreteDyadicMaximalENorm_def, hcube0, ofReal_norm]
    by_cases hgt : t < ‖f 0‖
    · have h0S : (0 : Fin 0 → ℤ) ∈ S := by
        by_contra hnot; have h0 := hf 0 hnot; rw [h0, norm_zero] at hgt; exact ht.not_ge hgt.le
      have h1_le : 1 ≤ t⁻¹ * ∑ j ∈ S, ‖f j‖ := by
        rw [← div_eq_inv_mul, one_le_div ht]
        exact hgt.le.trans (Finset.single_le_sum (f := fun j ↦ ‖f j‖)
          (fun _ _ ↦ norm_nonneg _) h0S)
      have hcount_le : Measure.count Ω ≤ 1 :=
        (measure_mono (Set.subset_univ _)).trans_eq (by
          rw [Measure.count_univ, ENat.card_eq_coe_fintype_card, Fintype.card_unique]; simp)
      exact hcount_le.trans (by simpa using ENNReal.ofReal_le_ofReal h1_le)
    · have hΩ0 : Ω = ∅ := by
        ext j; simp only [Ω, Set.mem_ofPred_eq, hmax0, Set.mem_empty_iff_false, iff_false, not_lt,
          ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (not_lt.mp hgt)
      simp [Ω, hΩ0]
  · let A : ℝ := ∑ i ∈ S, ‖f i‖
    let R : ℕ := Nat.ceil (A / t) + 1
    have hR : ∀ r ≥ R, ∀ k : Fin n → ℤ, dyadicCubeAvg f r k ≤ t := fun r hr k ↦ by
      have h2R_gt : A / t < (2 ^ r : ℝ) ^ n := by
        have h1 : A / t < (R : ℝ) := by have := Nat.le_ceil (A / t); push_cast [R]; linarith
        have h2 : (R : ℝ) ≤ (2 ^ r : ℝ) := by
          exact_mod_cast (hr.trans_lt Nat.lt_two_pow_self).le
        have h3 : (2 ^ r : ℝ) ≤ (2 ^ r : ℝ) ^ n :=
          le_self_pow₀ (by exact_mod_cast Nat.one_le_two_pow) hn.ne'
        linarith
      have hsum_le : ∑ i ∈ discreteDyadicCube r k, ‖f i‖ ≤ A := by
        have hsub : ∑ i ∈ discreteDyadicCube r k, ‖f i‖ =
            ∑ i ∈ discreteDyadicCube r k ∩ S, ‖f i‖ := by
          symm; refine Finset.sum_subset Finset.inter_subset_left fun i _ hi ↦ ?_
          simp [hf i (fun hS ↦ hi (Finset.mem_inter.mpr ⟨‹_›, hS⟩))]
        rw [hsub]
        exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
          fun _ _ _ ↦ norm_nonneg _
      have hcard_pos : (0 : ℝ) < (discreteDyadicCube r k).card :=
        Nat.cast_pos.mpr (isDiscreteCube_discreteDyadicCube r k).card_pos
      have hcard_eq : ((discreteDyadicCube r k).card : ℝ) = (2 ^ r : ℝ) ^ n := by
        rw [card_discreteDyadicCube]; push_cast; rfl
      refine (div_le_div_of_nonneg_right hsum_le hcard_pos.le).trans ?_
      rw [div_le_iff₀ hcard_pos, hcard_eq]
      exact ((div_lt_iff₀ ht).mp h2R_gt).le.trans_eq (mul_comm _ _)
    obtain ⟨hmem_iff, _, hdisj, hcube, hmem_cubes⟩ := dyadicStop_props hn hf ht hR
    have hΩ_sub : dyadicStopOmega f S R t ⊆
        (dyadicStopCubes f S R t).biUnion fun p ↦ discreteDyadicCube p.1 p.2 :=
      fun j hj ↦ Finset.mem_biUnion.mpr ⟨_, Finset.mem_image_of_mem _ hj,
        mem_discreteDyadicCube_self _ _⟩
    have hdisj_S : (dyadicStopCubes f S R t : Set (ℕ × (Fin n → ℤ))).PairwiseDisjoint
        fun p ↦ discreteDyadicCube p.1 p.2 ∩ S := fun p₁ hp₁ p₂ hp₂ hne ↦
      (hdisj hp₁ hp₂ hne).mono Finset.inter_subset_left Finset.inter_subset_left
    have ht_card : t * ((dyadicStopOmega f S R t).card : ℝ) ≤ A := by
      calc
        t * ((dyadicStopOmega f S R t).card : ℝ)
          ≤ t * (((dyadicStopCubes f S R t).biUnion
              fun p ↦ discreteDyadicCube p.1 p.2).card : ℝ) := by gcongr
        _ = ∑ p ∈ dyadicStopCubes f S R t, t * ((discreteDyadicCube p.1 p.2).card : ℝ) := by
            rw [Finset.card_biUnion hdisj, Nat.cast_sum, Finset.mul_sum]
        _ ≤ ∑ p ∈ dyadicStopCubes f S R t, ∑ i ∈ discreteDyadicCube p.1 p.2, ‖f i‖ := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            have hcard_pos : (0 : ℝ) < (discreteDyadicCube p.1 p.2).card :=
              Nat.cast_pos.mpr (isDiscreteCube_discreteDyadicCube p.1 p.2).card_pos
            exact ((lt_div_iff₀ hcard_pos).mp (hcube p hp).2).le
        _ = ∑ p ∈ dyadicStopCubes f S R t, ∑ i ∈ discreteDyadicCube p.1 p.2 ∩ S, ‖f i‖ := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_; symm
            refine Finset.sum_subset Finset.inter_subset_left fun i _ hi ↦ ?_
            simp [hf i (fun hS ↦ hi (Finset.mem_inter.mpr ⟨‹_›, hS⟩))]
        _ = ∑ i ∈ (dyadicStopCubes f S R t).biUnion (fun p ↦ discreteDyadicCube p.1 p.2 ∩ S),
              ‖f i‖ := by
            rw [Finset.sum_biUnion hdisj_S]
        _ ≤ A := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_right)
            fun _ _ _ ↦ norm_nonneg _
    have hΩ_eq : Ω = (dyadicStopOmega f S R t : Set (Fin n → ℤ)) := by
      ext j; simp only [Ω, Set.mem_ofPred_eq, Finset.mem_coe]; exact (hmem_iff j).symm
    have hcard_le : ((dyadicStopOmega f S R t).card : ℝ) ≤ t⁻¹ * A := by
      rw [← div_eq_inv_mul, le_div_iff₀ ht]; linarith
    change Measure.count Ω ≤ ENNReal.ofReal (t⁻¹ * A)
    rw [hΩ_eq, Measure.count_apply_finset']
    · simpa [← ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hcard_le
    · exact MeasurableSet.of_discrete

/-- Discrete weak-`(q, q)` inequality (`1 ≤ q < ∞`) for the dyadic maximal operator on finitely
supported sequences in `ℤ^n`, deduced from weak-`(1, 1)` and Jensen's inequality. -/
theorem measure_count_discreteDyadicMaximalENorm_gt_le {n : ℕ} {f : (Fin n → ℤ) → ℂ}
    {S : Finset (Fin n → ℤ)} (hf : ∀ j, j ∉ S → f j = 0) {q : ℝ} (hq : 1 ≤ q)
    {t : ℝ} (ht : 0 < t) :
    Measure.count {j : Fin n → ℤ | ENNReal.ofReal t < discreteDyadicMaximalENorm f j} ≤
      ENNReal.ofReal ((t ^ q)⁻¹ * ∑ j ∈ S, ‖f j‖ ^ q) := by
  have hqpos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  let g : (Fin n → ℤ) → ℂ := fun j ↦ ((‖f j‖ ^ q : ℝ) : ℂ)
  have hg_supp : ∀ j, j ∉ S → g j = 0 := fun j hj ↦ by
    simp [g, hf j hj, Real.zero_rpow hqpos.ne']
  have hsub : {j : Fin n → ℤ | ENNReal.ofReal t < discreteDyadicMaximalENorm f j} ⊆
      {j : Fin n → ℤ | ENNReal.ofReal (t ^ q) < discreteDyadicMaximalENorm g j} := fun j hj ↦ by
    simp only [Set.mem_ofPred_eq] at hj ⊢
    have hp := ENNReal.rpow_lt_rpow hj hqpos
    rw [ENNReal.ofReal_rpow_of_nonneg ht.le hqpos.le] at hp
    exact hp.trans_le (discreteDyadicMaximalENorm_rpow_le f j hq)
  have hwk := measure_count_discreteDyadicMaximalENorm_gt_le_one hg_supp (Real.rpow_pos_of_pos ht q)
  refine (measure_mono hsub).trans (hwk.trans_eq ?_)
  congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]

/-- Discrete weak-`(q, q)` inequality in `eLpNorm` form for finitely supported sequences. -/
theorem measure_count_discreteDyadicMaximalENorm_gt_le_eLpNorm {n : ℕ} {f : (Fin n → ℤ) → ℂ}
    {S : Finset (Fin n → ℤ)} (hf : ∀ j, j ∉ S → f j = 0) {q : ℝ} (hq : 1 ≤ q)
    {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal t ^ q *
        Measure.count {j : Fin n → ℤ | ENNReal.ofReal t < discreteDyadicMaximalENorm f j} ≤
      eLpNorm f (ENNReal.ofReal q) Measure.count ^ q := by
  have hqpos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hwk := measure_count_discreteDyadicMaximalENorm_gt_le hf hq ht
  have hpow : ENNReal.ofReal (∑ j ∈ S, ‖f j‖ ^ q) =
      eLpNorm f (ENNReal.ofReal q) Measure.count ^ q := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hqpos).ne'
      ENNReal.ofReal_ne_top (measurable_of_countable f).aestronglyMeasurable, lintegral_count,
      ENNReal.toReal_ofReal hqpos.le, ← ENNReal.rpow_mul, one_div_mul_cancel hqpos.ne',
      ENNReal.rpow_one, tsum_eq_sum (s := S) fun j hj ↦ by
        simp [hf j hj, ENNReal.zero_rpow_of_pos hqpos],
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hqpos.le]
  rw [← hpow]
  calc
    ENNReal.ofReal t ^ q *
        Measure.count {j : Fin n → ℤ | ENNReal.ofReal t < discreteDyadicMaximalENorm f j}
      ≤ ENNReal.ofReal t ^ q * ENNReal.ofReal ((t ^ q)⁻¹ * ∑ j ∈ S, ‖f j‖ ^ q) :=
        mul_le_mul_of_nonneg_left hwk bot_le
    _ = ENNReal.ofReal (t ^ q) *
          (ENNReal.ofReal (t ^ q)⁻¹ * ENNReal.ofReal (∑ j ∈ S, ‖f j‖ ^ q)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg ht.le hqpos.le,
          ENNReal.ofReal_mul (inv_nonneg.mpr (Real.rpow_nonneg ht.le q))]
    _ = ENNReal.ofReal (∑ j ∈ S, ‖f j‖ ^ q) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le q),
          mul_inv_cancel₀ (Real.rpow_pos_of_pos ht q).ne', ENNReal.ofReal_one, one_mul]

-- Non-vacuity witness jointly inhabiting `dyadicStop_props` with nonempty `dyadicStopOmega`
-- and `dyadicStopCubes`.
example :
    let S : Finset (Fin 1 → ℤ) := {0}
    let f : (Fin 1 → ℤ) → ℂ := Pi.single 0 1
    (∀ j, j ∉ S → f j = 0) ∧
    (0 : ℝ) < 1 / 2 ∧
    (∀ r ≥ 1, ∀ k : Fin 1 → ℤ, dyadicCubeAvg f r k ≤ 1 / 2) ∧
    (dyadicStopOmega f S 1 (1 / 2)).Nonempty ∧
    (dyadicStopCubes f S 1 (1 / 2)).Nonempty := by
  intro S f
  have hf : ∀ j, j ∉ S → f j = 0 := fun j hj ↦ by
    simp [f, Pi.single_eq_of_ne (show j ≠ 0 by simpa [S] using hj)]
  have hR : ∀ r ≥ 1, ∀ k : Fin 1 → ℤ, dyadicCubeAvg f r k ≤ 1 / 2 := fun r hr k ↦ by
    rw [dyadicCubeAvg_def, card_discreteDyadicCube, pow_one]
    have hsum : ∑ i ∈ discreteDyadicCube r k, ‖f i‖ ≤ 1 := by
      by_cases h0 : (0 : Fin 1 → ℤ) ∈ discreteDyadicCube r k
      · rw [Finset.sum_eq_single 0]
        · simp [f]
        · intro i _ hi; simp [f, Pi.single_eq_of_ne hi]
        · intro hnot; exact absurd h0 hnot
      · rw [Finset.sum_eq_zero]
        · norm_num
        · intro i hi; simp [f, Pi.single_eq_of_ne (fun h : i = 0 ↦ h0 (h ▸ hi))]
    have h2 : (2 : ℝ) ≤ ((2 ^ r : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right (n := 2) (by norm_num) hr
    exact (div_le_div_of_nonneg_right hsum (by positivity)).trans
      (div_le_div_of_nonneg_left zero_le_one zero_lt_two h2)
  obtain ⟨hmem_iff, _⟩ := dyadicStop_props Nat.zero_lt_one hf (by norm_num) hR
  have h0_mem : (0 : Fin 1 → ℤ) ∈ dyadicStopOmega f S 1 (1 / 2) := by
    rw [hmem_iff]
    have h1 : (1 : ℝ≥0∞) ≤ discreteDyadicMaximalENorm f 0 := by
      simpa [f] using enorm_le_discreteDyadicMaximalENorm f 0
    exact (ENNReal.ofReal_lt_one.mpr (by norm_num)).trans_le h1
  refine ⟨hf, by norm_num, hR, ⟨0, h0_mem⟩, ?_⟩
  rw [dyadicStopCubes_def]
  exact ⟨_, Finset.mem_image_of_mem _ h0_mem⟩

-- Separation witness for `discreteDyadicMaximalENorm`: `M_d δ₀ 0 = 1` vs `M_d δ₀ 1 = 1 / 2 < 1`.
example :
    let f : (Fin 1 → ℤ) → ℂ := Pi.single 0 1
    let j₁ : Fin 1 → ℤ := fun _ ↦ 1
    discreteDyadicMaximalENorm f 0 = 1 ∧
    discreteDyadicMaximalENorm f j₁ = ENNReal.ofReal (1 / 2) ∧
    discreteDyadicMaximalENorm f j₁ < 1 := by
  intro f j₁
  have hsum_le : ∀ r : ℕ, ∀ k : Fin 1 → ℤ, ∑ i ∈ discreteDyadicCube r k, ‖f i‖ ≤ 1 := by
    intro r k
    by_cases h0 : (0 : Fin 1 → ℤ) ∈ discreteDyadicCube r k
    · rw [Finset.sum_eq_single 0]
      · simp [f]
      · intro i _ hi; simp [f, Pi.single_eq_of_ne hi]
      · intro hnot; exact absurd h0 hnot
    · rw [Finset.sum_eq_zero]
      · norm_num
      · intro i hi; simp [f, Pi.single_eq_of_ne (fun h : i = 0 ↦ h0 (h ▸ hi))]
  have h0_eq : discreteDyadicMaximalENorm f 0 = 1 := by
    apply le_antisymm
    · rw [discreteDyadicMaximalENorm_def]
      refine iSup_le fun r ↦ ?_
      have hcard : (1 : ℝ) ≤
          ((discreteDyadicCube r (discreteDyadicCubeIndex r (0 : Fin 1 → ℤ))).card : ℝ) := by
        rw [card_discreteDyadicCube, pow_one]; exact_mod_cast Nat.one_le_two_pow
      exact ENNReal.ofReal_le_one.mpr ((div_le_one (by positivity)).mpr ((hsum_le r _).trans hcard))
    · simpa [f] using enorm_le_discreteDyadicMaximalENorm f 0
  have h1_eq : discreteDyadicMaximalENorm f j₁ = ENNReal.ofReal (1 / 2) := by
    apply le_antisymm
    · rw [discreteDyadicMaximalENorm_def]
      refine iSup_le fun r ↦ ?_
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · have hj1_ne : j₁ ≠ 0 := fun h ↦ by simpa [j₁] using congrFun h 0
        simp [f, Pi.single_eq_of_ne hj1_ne]
      · have hcard : (2 : ℝ) ≤
            ((discreteDyadicCube r (discreteDyadicCubeIndex r j₁)).card : ℝ) := by
          rw [card_discreteDyadicCube, pow_one]
          exact_mod_cast Nat.pow_le_pow_right (n := 2) (by norm_num) hr
        exact ENNReal.ofReal_le_ofReal ((div_le_div_of_nonneg_right (hsum_le r _)
          (by positivity)).trans (div_le_div_of_nonneg_left zero_le_one zero_lt_two hcard))
    · rw [discreteDyadicMaximalENorm_def]
      refine le_iSup_of_le 1 (le_of_eq ?_)
      have hidx : discreteDyadicCubeIndex 1 j₁ = 0 := by
        ext i; simp [discreteDyadicCubeIndex_def, j₁]
      have h0_mem : (0 : Fin 1 → ℤ) ∈ discreteDyadicCube 1 (discreteDyadicCubeIndex 1 j₁) := by
        rw [hidx, mem_discreteDyadicCube_iff_index_eq]
        ext i; simp [discreteDyadicCubeIndex_def]
      have hsum1 : ∑ i ∈ discreteDyadicCube 1 (discreteDyadicCubeIndex 1 j₁), ‖f i‖ = 1 := by
        rw [Finset.sum_eq_single 0]
        · simp [f]
        · intro i _ hi; simp [f, Pi.single_eq_of_ne hi]
        · intro hnot; exact absurd h0_mem hnot
      rw [hsum1, card_discreteDyadicCube, pow_one]
      norm_num
  exact ⟨h0_eq, h1_eq, h1_eq ▸ ENNReal.ofReal_lt_one.mpr (by norm_num)⟩

end DyadicMaximal

end PaperLib.BozaCarroDiscreteHardy
