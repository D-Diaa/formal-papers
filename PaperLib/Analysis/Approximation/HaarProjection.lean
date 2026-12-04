module

public import PaperLib.Analysis.HarmonicAnalysis.DyadicHaar.Expansion
public import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Average

/-!
# Dyadic Cell-Average Haar Projection and $H^1(a, b)$ Convergence Rates

General $L^2$ cell-average Haar projection theory on bounded intervals $(a, b) \subset \mathbb{R}$
and its $O(M^{-1})$ convergence theory on the Sobolev space
$H^1(a, b) = \mathrm{W1p}\;\mathrm{volume}\;(\mathrm{Ioo}\;a\;b)\;2$, bridging `TauCeti.W1p`
Poincaré–Wirtinger (`TauCeti.W1p.setIntegral_value_sub_setAverage_sq_le_of_ball_subset`) and 1D
dyadic Haar expansions (`PaperLib.Analysis.HarmonicAnalysis.DyadicHaar.Expansion`).

## Main definitions

* `PaperLib.Approximation.haarCell`, `PaperLib.Approximation.haarCellOpen`: equal dyadic
  half-open and open cell partitions on $[a, b)$ of resolution $M = 2^J$.
* `PaperLib.Approximation.haarCellProj`: cell-average Haar projection operator on $[a, b)$ at
  dyadic level $J$.

## Main results

* `PaperLib.Approximation.haarCell_subset_Ico`, `PaperLib.Approximation.haarCellOpen_subset_Ioo`,
  `PaperLib.Approximation.haarCell_pairwiseDisjoint`,
  `PaperLib.Approximation.haarCellOpen_pairwiseDisjoint`,
  `PaperLib.Approximation.iUnion_haarCell_eq_Ico`, `PaperLib.Approximation.volume_haarCell`,
  `PaperLib.Approximation.volume_real_haarCell`, `PaperLib.Approximation.ball_midpoint_eq_Ioo`,
  `PaperLib.Approximation.ball_midpoint_eq_haarCellOpen`,
  `PaperLib.Approximation.haarCell_zero_one_eq_dyadicInterval1D`:
  partition, volume, open-ball identification, and 1D dyadic interval bridge.
* `PaperLib.Approximation.haarCellProj_eq_on_haarCell`,
  `PaperLib.Approximation.haarCellProj_eq_zero_of_notMem`,
  `PaperLib.Approximation.measurable_haarCellProj`, `PaperLib.Approximation.memLp_haarCellProj`,
  `PaperLib.Approximation.haarCellProj_const`,
  `PaperLib.Approximation.haarCellProj_const_eq_indicator`,
  `PaperLib.Approximation.haarCellProj_idempotent`, `PaperLib.Approximation.haarCellProj_smul`,
  `PaperLib.Approximation.haarCellProj_add`,
  `PaperLib.Approximation.setIntegral_Ioo_sub_haarCellProj_mul_haarCellProj_eq_zero`,
  `PaperLib.Approximation.setIntegral_Ioo_sq_eq_haarCellProj_add_sub`,
  `PaperLib.Approximation.haarInner1D_haarCellProj_eq`,
  `PaperLib.Approximation.haarCellProj_zero_one_eq_sum_haar1D`:
  measurability, $L^2$ orthogonality, Pythagorean identity, and finite `haar1D` expansion bridge.
* `PaperLib.Approximation.setIntegral_haarCell_sub_average_sq_le`,
  `PaperLib.Approximation.setIntegral_Ioo_value_sub_haarCellProj_sq_le`,
  `PaperLib.Approximation.l2Norm_value_sub_haarCellProj_le`,
  `PaperLib.Approximation.eLpNorm_value_sub_haarCellProj_le`,
  `PaperLib.Approximation.setIntegral_Ioo_zero_sub_haarCellProj_sq_le`,
  `PaperLib.Approximation.l2Norm_value_sub_haarCellProj_zero_le`,
  `PaperLib.Approximation.haarCellProj_const_eq_zero_error`:
  cellwise Poincaré bound, global $O(M^{-1})$ $L^2$ error bounds on $(a, b)$ and $(0, b)$,
  and exact vanishing on constants.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Graduate Texts in Mathematics **249**,
  Springer, New York, 2014, `doi:10.1007/978-1-4939-1194-3`.
* P. Wojtaszczyk, *A Mathematical Introduction to Wavelets*, London Mathematical Society Student
  Texts **37**, Cambridge University Press, 1997, `doi:10.1017/cbo9780511623790`.
* I. Novikov and E. Semenov, *Haar Series and Linear Operators*, Mathematics and Its Applications
  **367**, Springer, Dordrecht, 1997, `doi:10.1007/978-94-017-1726-7`.
* F. Weisz, *Martingale Hardy Spaces and their Applications in Fourier Analysis*, Lecture Notes in
  Mathematics **1568**, Springer, Berlin, 1994, `doi:10.1007/bfb0073448`.
* Ü. Lepik and H. Hein, *Haar Wavelets*, Mathematical Engineering, Springer, Cham, 2014,
  `doi:10.1007/978-3-319-04295-4`.
* A. Seeger and T. Ullrich, "Haar projection numbers and failure of unconditional convergence in
  Sobolev spaces", *Math. Z.* **285** (2017), 91–119, `doi:10.1007/s00209-016-1697-7`.
-/

public section

noncomputable section

namespace PaperLib.Approximation

open _root_.MeasureTheory Set Filter TopologicalSpace TauCeti
open PaperLib.MeasureTheory
open scoped BigOperators ENNReal Gradient

/-! ### 1. Equal Dyadic Cell Partition on `[a, b)` -/

/-- The `j`-th half-open cell of the equal `2^J`-partition of `[a, b)`. -/
def haarCell (a b : ℝ) (J : ℕ) (j : Fin (2 ^ J)) : Set ℝ :=
  Set.Ico (a + (j : ℝ) * ((b - a) / (2 ^ J : ℝ)))
    (a + ((j : ℝ) + 1) * ((b - a) / (2 ^ J : ℝ)))

/-- The `j`-th open cell of the equal `2^J`-partition of `(a, b)`. -/
def haarCellOpen (a b : ℝ) (J : ℕ) (j : Fin (2 ^ J)) : Set ℝ :=
  Set.Ioo (a + (j : ℝ) * ((b - a) / (2 ^ J : ℝ)))
    (a + ((j : ℝ) + 1) * ((b - a) / (2 ^ J : ℝ)))

theorem haarCell_def (a b : ℝ) (J : ℕ) (j : Fin (2 ^ J)) :
    haarCell a b J j =
      Set.Ico (a + (j : ℝ) * ((b - a) / (2 ^ J : ℝ)))
        (a + ((j : ℝ) + 1) * ((b - a) / (2 ^ J : ℝ))) := by rfl

theorem haarCellOpen_def (a b : ℝ) (J : ℕ) (j : Fin (2 ^ J)) :
    haarCellOpen a b J j =
      Set.Ioo (a + (j : ℝ) * ((b - a) / (2 ^ J : ℝ)))
        (a + ((j : ℝ) + 1) * ((b - a) / (2 ^ J : ℝ))) := by rfl

@[grind =] theorem mem_haarCell_iff {a b : ℝ} {J : ℕ} {j : Fin (2 ^ J)} {x : ℝ} :
    x ∈ haarCell a b J j ↔
      a + (j : ℝ) * ((b - a) / (2 ^ J : ℝ)) ≤ x ∧
        x < a + ((j : ℝ) + 1) * ((b - a) / (2 ^ J : ℝ)) := by rfl

@[grind =] theorem mem_haarCellOpen_iff {a b : ℝ} {J : ℕ} {j : Fin (2 ^ J)} {x : ℝ} :
    x ∈ haarCellOpen a b J j ↔
      a + (j : ℝ) * ((b - a) / (2 ^ J : ℝ)) < x ∧
        x < a + ((j : ℝ) + 1) * ((b - a) / (2 ^ J : ℝ)) := by rfl

@[measurability] theorem measurableSet_haarCell (a b : ℝ) (J : ℕ) (j : Fin (2 ^ J)) :
    MeasurableSet (haarCell a b J j) := measurableSet_Ico

@[measurability] theorem measurableSet_haarCellOpen (a b : ℝ) (J : ℕ) (j : Fin (2 ^ J)) :
    MeasurableSet (haarCellOpen a b J j) := measurableSet_Ioo

/-- Every open dyadic cell is contained in its half-open counterpart. -/
theorem haarCellOpen_subset_haarCell (a b : ℝ) (J : ℕ) (j : Fin (2 ^ J)) :
    haarCellOpen a b J j ⊆ haarCell a b J j := Ioo_subset_Ico_self

/-- Each open dyadic cell agrees almost everywhere with its half-open cell. -/
theorem haarCellOpen_ae_eq_haarCell (a b : ℝ) (J : ℕ) (j : Fin (2 ^ J)) :
    haarCellOpen a b J j =ᵐ[volume] haarCell a b J j := Ioo_ae_eq_Ico

/-- Restricting Lebesgue measure to an open cell agrees with restricting to its half-open cell. -/
theorem restrict_haarCellOpen_eq_restrict_haarCell (a b : ℝ) (J : ℕ) (j : Fin (2 ^ J)) :
    volume.restrict (haarCellOpen a b J j) = volume.restrict (haarCell a b J j) :=
  restrict_Ioo_eq_restrict_Ico

private lemma haarCell_nonempty_lt {a b : ℝ} {J : ℕ} {j : Fin (2 ^ J)} {x : ℝ}
    (h1 : a + (j : ℝ) * ((b - a) / (2 ^ J : ℝ)) ≤ x)
    (h2 : x < a + ((j : ℝ) + 1) * ((b - a) / (2 ^ J : ℝ))) : a < b := by
  have h2pow : (0 : ℝ) < (2 ^ J : ℝ) := by positivity
  have hpos : 0 < (b - a) / (2 ^ J : ℝ) := by linarith
  linarith [(div_pos_iff_of_pos_right h2pow).mp hpos]

/-- Every dyadic cell `haarCell a b J j` is contained in `[a, b)`. -/
theorem haarCell_subset_Ico (a b : ℝ) (J : ℕ) (j : Fin (2 ^ J)) :
    haarCell a b J j ⊆ Set.Ico a b := by
  intro x hx
  rw [mem_haarCell_iff] at hx
  have hab : a < b := haarCell_nonempty_lt hx.1 hx.2
  have h2pow : (0 : ℝ) < (2 ^ J : ℝ) := by positivity
  have hh : 0 ≤ (b - a) / (2 ^ J : ℝ) := div_nonneg (sub_nonneg.mpr hab.le) h2pow.le
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
  have hj1 : ((j : ℝ) + 1) ≤ (2 ^ J : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt j.isLt
  refine ⟨le_trans (le_add_of_nonneg_right (mul_nonneg hj0 hh)) hx.1, hx.2.trans_le ?_⟩
  calc a + ((j : ℝ) + 1) * ((b - a) / (2 ^ J : ℝ))
      ≤ a + (2 ^ J : ℝ) * ((b - a) / (2 ^ J : ℝ)) := by gcongr
    _ = b := by field_simp [h2pow.ne']; ring

/-- Every open dyadic cell `haarCellOpen a b J j` is contained in `(a, b)`. -/
theorem haarCellOpen_subset_Ioo (a b : ℝ) (J : ℕ) (j : Fin (2 ^ J)) :
    haarCellOpen a b J j ⊆ Set.Ioo a b := by
  intro x hx
  rw [mem_haarCellOpen_iff] at hx
  have hab : a < b := haarCell_nonempty_lt hx.1.le hx.2
  have h2pow : (0 : ℝ) < (2 ^ J : ℝ) := by positivity
  have hh : 0 ≤ (b - a) / (2 ^ J : ℝ) := div_nonneg (sub_nonneg.mpr hab.le) h2pow.le
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
  have hj1 : ((j : ℝ) + 1) ≤ (2 ^ J : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt j.isLt
  refine ⟨lt_of_le_of_lt (le_add_of_nonneg_right (mul_nonneg hj0 hh)) hx.1, hx.2.trans_le ?_⟩
  calc a + ((j : ℝ) + 1) * ((b - a) / (2 ^ J : ℝ))
      ≤ a + (2 ^ J : ℝ) * ((b - a) / (2 ^ J : ℝ)) := by gcongr
    _ = b := by field_simp [h2pow.ne']; ring

/-- Distinct cells in `haarCell a b J` are pairwise disjoint. -/
theorem haarCell_pairwiseDisjoint (a b : ℝ) (J : ℕ) :
    (Set.univ : Set (Fin (2 ^ J))).PairwiseDisjoint (haarCell a b J) := by
  intro j₁ _ j₂ _ hne
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rw [mem_haarCell_iff] at hx₁ hx₂
  have hab : a < b := haarCell_nonempty_lt hx₁.1 hx₁.2
  have _hh : 0 < (b - a) / (2 ^ J : ℝ) := div_pos (sub_pos.mpr hab) (by positivity)
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hle : ((j₁ : ℝ) + 1) ≤ (j₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    have hsep : a + ((j₁ : ℝ) + 1) * ((b - a) / (2 ^ J : ℝ)) ≤
        a + (j₂ : ℝ) * ((b - a) / (2 ^ J : ℝ)) := by gcongr
    linarith
  · have hle : ((j₂ : ℝ) + 1) ≤ (j₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    have hsep : a + ((j₂ : ℝ) + 1) * ((b - a) / (2 ^ J : ℝ)) ≤
        a + (j₁ : ℝ) * ((b - a) / (2 ^ J : ℝ)) := by gcongr
    linarith

/-- Distinct open cells in `haarCellOpen a b J` are pairwise disjoint. -/
theorem haarCellOpen_pairwiseDisjoint (a b : ℝ) (J : ℕ) :
    (Set.univ : Set (Fin (2 ^ J))).PairwiseDisjoint (haarCellOpen a b J) :=
  fun j₁ hj₁ j₂ hj₂ hne ↦
    (haarCell_pairwiseDisjoint a b J hj₁ hj₂ hne).mono
      (haarCellOpen_subset_haarCell a b J j₁) (haarCellOpen_subset_haarCell a b J j₂)

/-- The `2^J` half-open cells partition `[a, b)`. -/
theorem iUnion_haarCell_eq_Ico (a b : ℝ) (J : ℕ) :
    (⋃ j : Fin (2 ^ J), haarCell a b J j) = Set.Ico a b := by
  ext x
  simp only [Set.mem_iUnion, mem_haarCell_iff, Set.mem_Ico]
  constructor
  · rintro ⟨j, hx⟩
    exact haarCell_subset_Ico a b J j (mem_haarCell_iff.mpr hx)
  · intro ⟨hax, hxb⟩
    have hba : a < b := hax.trans_lt hxb
    have h2pow : (0 : ℝ) < (2 ^ J : ℝ) := by positivity
    set h : ℝ := (b - a) / (2 ^ J : ℝ)
    have hh : 0 < h := div_pos (sub_pos.mpr hba) h2pow
    have hratio_nn : 0 ≤ (x - a) / h := div_nonneg (sub_nonneg.mpr hax) hh.le
    have hratio_lt : (x - a) / h < ((2 ^ J : ℕ) : ℝ) := by
      rw [div_lt_iff₀ hh]
      calc x - a < b - a := sub_lt_sub_right hxb a
        _ = ((2 ^ J : ℕ) : ℝ) * h := by
            dsimp only [h]; push_cast; field_simp [h2pow.ne']
    set k : ℕ := ⌊(x - a) / h⌋₊
    have hk_lt : k < 2 ^ J := by
      rw [← Nat.cast_lt (α := ℝ)]
      exact (Nat.floor_le hratio_nn).trans_lt hratio_lt
    refine ⟨⟨k, hk_lt⟩, ?_, ?_⟩
    · change a + (k : ℝ) * h ≤ x
      have hk1 : (k : ℝ) * h ≤ x - a := by
        rw [← le_div_iff₀ hh]
        exact Nat.floor_le hratio_nn
      linarith
    · change x < a + ((k : ℝ) + 1) * h
      have hk2 : x - a < ((k : ℝ) + 1) * h := by
        rw [← div_lt_iff₀ hh]
        exact Nat.lt_floor_add_one ((x - a) / h)
      linarith

/-- Lebesgue measure of `haarCell a b J j`. -/
theorem volume_haarCell (a b : ℝ) (J : ℕ) (j : Fin (2 ^ J)) :
    volume (haarCell a b J j) = ENNReal.ofReal ((b - a) / (2 ^ J : ℝ)) := by
  rw [haarCell_def, Real.volume_Ico]
  congr 1; ring

/-- Lebesgue measure of `haarCellOpen a b J j`. -/
theorem volume_haarCellOpen (a b : ℝ) (J : ℕ) (j : Fin (2 ^ J)) :
    volume (haarCellOpen a b J j) = ENNReal.ofReal ((b - a) / (2 ^ J : ℝ)) := by
  rw [haarCellOpen_def, Real.volume_Ioo]
  congr 1; ring

/-- Real-valued Lebesgue volume of `haarCell a b J j` for `a ≤ b`. -/
theorem volume_real_haarCell {a b : ℝ} (hab : a ≤ b) (J : ℕ) (j : Fin (2 ^ J)) :
    volume.real (haarCell a b J j) = (b - a) / (2 ^ J : ℝ) := by
  have h2pow : (0 : ℝ) < (2 ^ J : ℝ) := by positivity
  rw [measureReal_def, volume_haarCell a b J j,
    ENNReal.toReal_ofReal (div_nonneg (sub_nonneg.mpr hab) h2pow.le)]

private lemma volume_haarCell_ne_zero {a b : ℝ} (hab : a < b) (J : ℕ) (j : Fin (2 ^ J)) :
    volume (haarCell a b J j) ≠ 0 := by
  rw [volume_haarCell a b J j, ne_eq, ENNReal.ofReal_eq_zero, not_le]
  exact div_pos (sub_pos.mpr hab) (by positivity)

private lemma volume_haarCell_ne_top (a b : ℝ) (J : ℕ) (j : Fin (2 ^ J)) :
    volume (haarCell a b J j) ≠ ⊤ := by
  rw [haarCell_def, Real.volume_Ico]
  exact ENNReal.ofReal_ne_top

/-- On `[0, 1)`, `haarCell 0 1 J j` coincides with the 1D dyadic interval `dyadicInterval1D J j`. -/
theorem haarCell_zero_one_eq_dyadicInterval1D (J : ℕ) (j : Fin (2 ^ J)) :
    haarCell 0 1 J j = dyadicInterval1D (J : ℤ) ((j : ℕ) : ℤ) := by
  rw [haarCell_def, dyadicInterval1D_def]
  have h2 : (1 - (0 : ℝ)) / (2 ^ J : ℝ) = (2 : ℝ) ^ (-(J : ℤ)) := by
    rw [sub_zero, zpow_neg, zpow_natCast, one_div]
  simp only [h2, zero_add, Int.cast_natCast]

/-- An open interval `(l, r)` equals the open metric ball centered at `(l + r) / 2` with
half-width `(r - l) / 2`. -/
theorem ball_midpoint_eq_Ioo (l r : ℝ) :
    Metric.ball ((l + r) / 2) ((r - l) / 2) = Set.Ioo l r := by
  rw [Real.ball_eq_Ioo]
  congr 1 <;> ring

/-- Every open dyadic cell `haarCellOpen a b J j` equals the open metric ball around its midpoint
with radius equal to half the cell width. -/
theorem ball_midpoint_eq_haarCellOpen (a b : ℝ) (J : ℕ) (j : Fin (2 ^ J)) :
    Metric.ball (a + ((j : ℝ) + 1 / 2) * ((b - a) / (2 ^ J : ℝ)))
        (((b - a) / (2 ^ J : ℝ)) / 2) =
      haarCellOpen a b J j := by
  rw [haarCellOpen_def, ← ball_midpoint_eq_Ioo]
  congr 1 <;> ring

/-! ### 2. Cell-Average Haar Projection -/

/-- The `L^2` Haar cell-average projection at dyadic level `J` on `[a, b)`, replacing `f` on each
cell `haarCell a b J j` by its Lebesgue cell average. -/
def haarCellProj (a b : ℝ) (J : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ j : Fin (2 ^ J), (haarCell a b J j).indicator (fun _ ↦ ⨍ y in haarCell a b J j, f y) x

theorem haarCellProj_def (a b : ℝ) (J : ℕ) (f : ℝ → ℝ) :
    haarCellProj a b J f =
      fun x ↦ ∑ j : Fin (2 ^ J),
        (haarCell a b J j).indicator (fun _ ↦ ⨍ y in haarCell a b J j, f y) x := by rfl

@[grind =] theorem haarCellProj_apply (a b : ℝ) (J : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    haarCellProj a b J f x =
      ∑ j : Fin (2 ^ J),
        (haarCell a b J j).indicator (fun _ ↦ ⨍ y in haarCell a b J j, f y) x := by rfl

/-- On each cell `haarCell a b J j`, `haarCellProj a b J f` equals the cell average of `f`. -/
theorem haarCellProj_eq_on_haarCell (a b : ℝ) (J : ℕ) (f : ℝ → ℝ) (j : Fin (2 ^ J)) {x : ℝ}
    (hx : x ∈ haarCell a b J j) :
    haarCellProj a b J f x = ⨍ y in haarCell a b J j, f y := by
  rw [haarCellProj_apply, Finset.sum_eq_single j]
  · rw [Set.indicator_of_mem hx]
  · intro k _ hkj
    have hdisj := haarCell_pairwiseDisjoint a b J (Set.mem_univ k) (Set.mem_univ j) hkj
    rw [Set.indicator_of_notMem (Set.disjoint_left.mp hdisj.symm hx)]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

/-- Outside `[a, b)`, `haarCellProj a b J f` vanishes identically. -/
theorem haarCellProj_eq_zero_of_notMem (a b : ℝ) (J : ℕ) (f : ℝ → ℝ) {x : ℝ}
    (hx : x ∉ Set.Ico a b) : haarCellProj a b J f x = 0 := by
  rw [haarCellProj_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [Set.indicator_of_notMem fun hmem ↦ hx (haarCell_subset_Ico a b J j hmem)]

/-- The Haar cell-average projection is measurable. -/
@[fun_prop] theorem measurable_haarCellProj (a b : ℝ) (J : ℕ) (f : ℝ → ℝ) :
    Measurable (haarCellProj a b J f) := by
  rw [haarCellProj_def]
  exact Finset.measurable_sum _ fun j _ ↦
    measurable_const.indicator (measurableSet_haarCell a b J j)

/-- The Haar cell-average projection is square-integrable on `(a, b)` for every `f`. -/
theorem memLp_haarCellProj (a b : ℝ) (J : ℕ) (f : ℝ → ℝ) :
    MemLp (haarCellProj a b J f) 2 (volume.restrict (Set.Ioo a b)) := by
  have hbound : ∃ C : ℝ, ∀ x, ‖haarCellProj a b J f x‖ ≤ C := by
    refine ⟨∑ j : Fin (2 ^ J), |⨍ y in haarCell a b J j, f y|, fun x ↦ ?_⟩
    rw [Real.norm_eq_abs, haarCellProj_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    by_cases hx : x ∈ haarCell a b J j
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, abs_zero]
      exact abs_nonneg _
  obtain ⟨C, hC⟩ := hbound
  exact MemLp.of_bound (measurable_haarCellProj a b J f).aestronglyMeasurable C
    (ae_of_all _ hC)

/-- On `[a, b)`, `haarCellProj a b J` preserves every constant function when `a < b`. -/
theorem haarCellProj_const {a b : ℝ} (hab : a < b) (J : ℕ) (c : ℝ) {x : ℝ}
    (hx : x ∈ Set.Ico a b) :
    haarCellProj a b J (fun _ ↦ c) x = c := by
  rw [← iUnion_haarCell_eq_Ico a b J, Set.mem_iUnion] at hx
  obtain ⟨j, hj⟩ := hx
  rw [haarCellProj_eq_on_haarCell a b J _ j hj,
    setAverage_const (volume_haarCell_ne_zero hab J j) (volume_haarCell_ne_top a b J j) c]

/-- Globally on `ℝ`, `haarCellProj a b J` maps the constant `c` to the indicator of `[a, b)`. -/
theorem haarCellProj_const_eq_indicator {a b : ℝ} (hab : a < b) (J : ℕ) (c : ℝ) (x : ℝ) :
    haarCellProj a b J (fun _ ↦ c) x = (Set.Ico a b).indicator (fun _ ↦ c) x := by
  by_cases hx : x ∈ Set.Ico a b
  · rw [Set.indicator_of_mem hx, haarCellProj_const hab J c hx]
  · rw [Set.indicator_of_notMem hx, haarCellProj_eq_zero_of_notMem a b J _ hx]

/-- The Haar cell-average projection is idempotent on all functions `f : ℝ → ℝ`. -/
theorem haarCellProj_idempotent (a b : ℝ) (J : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    haarCellProj a b J (haarCellProj a b J f) x = haarCellProj a b J f x := by
  rcases le_or_gt b a with hba | hab
  · have hnot : ∀ j : Fin (2 ^ J), x ∉ haarCell a b J j := fun j hmem ↦
      not_lt.mpr hba (haarCell_nonempty_lt (mem_haarCell_iff.mp hmem).1
        (mem_haarCell_iff.mp hmem).2)
    simp only [haarCellProj_apply]
    rw [Finset.sum_eq_zero fun j _ ↦ Set.indicator_of_notMem (hnot j) _,
      Finset.sum_eq_zero fun j _ ↦ Set.indicator_of_notMem (hnot j) _]
  · conv_lhs => rw [haarCellProj_apply]
    conv_rhs => rw [haarCellProj_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have havg : ⨍ y in haarCell a b J j, haarCellProj a b J f y =
        ⨍ y in haarCell a b J j, f y := by
      have hcongr : Set.EqOn (haarCellProj a b J f)
          (fun _ ↦ ⨍ z in haarCell a b J j, f z) (haarCell a b J j) :=
        fun y hy ↦ haarCellProj_eq_on_haarCell a b J f j hy
      rw [setAverage_congr_fun (measurableSet_haarCell a b J j) (ae_of_all _ hcongr),
        setAverage_const (volume_haarCell_ne_zero hab J j) (volume_haarCell_ne_top a b J j) _]
    rw [havg]

/-- Scalar homogeneity of `haarCellProj`. -/
theorem haarCellProj_smul (a b : ℝ) (J : ℕ) (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    haarCellProj a b J (fun y ↦ c * f y) x = c * haarCellProj a b J f x := by
  simp only [haarCellProj_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have havg : ⨍ y in haarCell a b J j, c * f y = c * ⨍ y in haarCell a b J j, f y :=
    average_const_mul _ c f
  by_cases hx : x ∈ haarCell a b J j
  · simp [Set.indicator_of_mem hx, havg]
  · simp [Set.indicator_of_notMem hx]

/-- Additivity of `haarCellProj` for functions integrable on `(a, b)`. -/
theorem haarCellProj_add {a b : ℝ} {J : ℕ} {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ioo a b) volume) (hg : IntegrableOn g (Set.Ioo a b) volume)
    (x : ℝ) :
    haarCellProj a b J (fun y ↦ f y + g y) x =
      haarCellProj a b J f x + haarCellProj a b J g x := by
  simp only [haarCellProj_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsub : haarCell a b J j ⊆ Set.Ico a b := haarCell_subset_Ico a b J j
  have hf_ico : IntegrableOn f (Set.Ico a b) volume := by
    rwa [IntegrableOn, ← restrict_Ioo_eq_restrict_Ico]
  have hg_ico : IntegrableOn g (Set.Ico a b) volume := by
    rwa [IntegrableOn, ← restrict_Ioo_eq_restrict_Ico]
  have hf_cell : IntegrableOn f (haarCell a b J j) volume := hf_ico.mono_set hsub
  have hg_cell : IntegrableOn g (haarCell a b J j) volume := hg_ico.mono_set hsub
  have havg : ⨍ y in haarCell a b J j, (f y + g y) =
      (⨍ y in haarCell a b J j, f y) + ⨍ y in haarCell a b J j, g y :=
    setAverage_fun_add hf_cell hg_cell
  by_cases hx : x ∈ haarCell a b J j
  · simp [Set.indicator_of_mem hx, havg]
  · simp [Set.indicator_of_notMem hx]

/-- $L^2$-orthogonality of the residual `f - haarCellProj a b J f` to `haarCellProj a b J f` on
`(a, b)`. -/
theorem setIntegral_Ioo_sub_haarCellProj_mul_haarCellProj_eq_zero {a b : ℝ} {J : ℕ} {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ioo a b) volume) :
    ∫ x in Set.Ioo a b, (f x - haarCellProj a b J f x) * haarCellProj a b J f x = 0 := by
  rcases le_or_gt b a with hba | _hab
  · simp [Set.Ioo_eq_empty_of_le hba]
  rw [restrict_Ioo_eq_restrict_Ico]
  have hf_ico : IntegrableOn f (Set.Ico a b) volume := by
    rwa [IntegrableOn, ← restrict_Ioo_eq_restrict_Ico]
  have hpart : Set.Ico a b = ⋃ j : Fin (2 ^ J), haarCell a b J j :=
    (iUnion_haarCell_eq_Ico a b J).symm
  have hint : ∀ j : Fin (2 ^ J),
      IntegrableOn (fun x ↦ (f x - haarCellProj a b J f x) * haarCellProj a b J f x)
        (haarCell a b J j) volume := fun j ↦ by
    have hf_j : IntegrableOn f (haarCell a b J j) volume :=
      hf_ico.mono_set (haarCell_subset_Ico a b J j)
    have hconst_j : IntegrableOn
        (fun x ↦ (f x - ⨍ y in haarCell a b J j, f y) * ⨍ y in haarCell a b J j, f y)
        (haarCell a b J j) volume :=
      (hf_j.sub (integrableOn_const (volume_haarCell_ne_top a b J j))).mul_const _
    refine hconst_j.congr_fun (fun x hx ↦ ?_) (measurableSet_haarCell a b J j)
    rw [haarCellProj_eq_on_haarCell a b J f j hx]
  rw [hpart, integral_iUnion_fintype (measurableSet_haarCell a b J)
    (fun i j hne ↦ haarCell_pairwiseDisjoint a b J (Set.mem_univ i) (Set.mem_univ j) hne) hint]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  set m : ℝ := ⨍ y in haarCell a b J j, f y
  have hcongr : Set.EqOn
      (fun x ↦ (f x - haarCellProj a b J f x) * haarCellProj a b J f x)
      (fun x ↦ (f x - m) * m) (haarCell a b J j) := fun x hx ↦ by
    dsimp only
    rw [haarCellProj_eq_on_haarCell a b J f j hx]
  have hf_j : IntegrableOn f (haarCell a b J j) volume :=
    hf_ico.mono_set (haarCell_subset_Ico a b J j)
  have hm : volume.real (haarCell a b J j) * m = ∫ x in haarCell a b J j, f x := by
    simpa only [smul_eq_mul] using measure_smul_setAverage f (volume_haarCell_ne_top a b J j)
  rw [setIntegral_congr_fun (measurableSet_haarCell a b J j) hcongr,
    integral_mul_const, integral_sub hf_j (integrableOn_const (volume_haarCell_ne_top a b J j)),
    setIntegral_const, smul_eq_mul, hm, sub_self, zero_mul]

/-- Pythagorean $L^2((a, b))$ decomposition for the Haar cell-average projection. -/
theorem setIntegral_Ioo_sq_eq_haarCellProj_add_sub {a b : ℝ} {J : ℕ} {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioo a b))) :
    ∫ x in Set.Ioo a b, f x ^ 2 =
      (∫ x in Set.Ioo a b, haarCellProj a b J f x ^ 2) +
        ∫ x in Set.Ioo a b, (f x - haarCellProj a b J f x) ^ 2 := by
  have hp : MemLp (haarCellProj a b J f) 2 (volume.restrict (Set.Ioo a b)) :=
    memLp_haarCellProj a b J f
  have hr : MemLp (fun x ↦ f x - haarCellProj a b J f x) 2 (volume.restrict (Set.Ioo a b)) :=
    hf.sub hp
  have hint_p : IntegrableOn (fun x ↦ haarCellProj a b J f x ^ 2) (Set.Ioo a b) volume := by
    rw [IntegrableOn]
    simpa only [Real.norm_eq_abs, sq_abs] using hp.integrable_norm_pow two_ne_zero
  have hint_r : IntegrableOn (fun x ↦ (f x - haarCellProj a b J f x) ^ 2) (Set.Ioo a b) volume := by
    rw [IntegrableOn]
    simpa only [Real.norm_eq_abs, sq_abs] using hr.integrable_norm_pow two_ne_zero
  have hint_pr : IntegrableOn
      (fun x ↦ haarCellProj a b J f x ^ 2 + (f x - haarCellProj a b J f x) ^ 2)
      (Set.Ioo a b) volume := hint_p.add hint_r
  have hint_cross : IntegrableOn
      (fun x ↦ 2 * ((f x - haarCellProj a b J f x) * haarCellProj a b J f x))
      (Set.Ioo a b) volume :=
    (hr.integrable_mul hp).const_mul 2
  have hpt : ∀ x, f x ^ 2 = haarCellProj a b J f x ^ 2 +
      (f x - haarCellProj a b J f x) ^ 2 +
      2 * ((f x - haarCellProj a b J f x) * haarCellProj a b J f x) := fun x ↦ by ring
  simp_rw [hpt]
  rw [integral_add hint_pr hint_cross, integral_add hint_p hint_r,
    integral_const_mul,
    setIntegral_Ioo_sub_haarCellProj_mul_haarCellProj_eq_zero (hf.integrable one_le_two),
    mul_zero, add_zero]

private lemma exists_const_haar1D_on_haarCell {J s p : ℕ} (hs : s ≤ J)
    (hp : p < haarPosBound s) (j : Fin (2 ^ J)) :
    ∃ c : ℝ, ∀ x ∈ haarCell 0 1 J j, haar1D s p x = c := by
  cases s with
  | zero =>
    refine ⟨1, fun x hx ↦ ?_⟩
    rw [haar1D_zero, Set.indicator_of_mem (haarCell_subset_Ico 0 1 J j hx), Pi.one_apply]
  | succ k =>
    have hkJ : ((k : ℤ) + 1) ≤ (J : ℤ) := by exact_mod_cast hs
    have hcell : haarCell 0 1 J j = dyadicInterval1D (J : ℤ) ((j : ℕ) : ℤ) :=
      haarCell_zero_one_eq_dyadicInterval1D J j
    rcases dyadicInterval1D_subset_or_disjoint (a := 2 * (p : ℤ)) (a' := ((j : ℕ) : ℤ)) hkJ with
      he_sub | he_disj
    · refine ⟨1, fun x hx ↦ ?_⟩
      have hx' : x ∈ dyadicInterval1D (J : ℤ) ((j : ℕ) : ℤ) := hcell ▸ hx
      have hmem_e : x ∈ dyadicInterval1D ((k : ℤ) + 1) (2 * (p : ℤ)) := he_sub hx'
      have hnot_o : x ∉ dyadicInterval1D ((k : ℤ) + 1) (2 * (p : ℤ) + 1) :=
        Set.disjoint_left.mp (disjoint_dyadicInterval1DEven_odd (k : ℤ) (p : ℤ)) hmem_e
      rw [haar1D_succ, Set.indicator_of_mem hmem_e, Set.indicator_of_notMem hnot_o,
        Pi.one_apply, sub_zero]
    · rcases dyadicInterval1D_subset_or_disjoint (a := 2 * (p : ℤ) + 1) (a' := ((j : ℕ) : ℤ)) hkJ
        with ho_sub | ho_disj
      · refine ⟨-1, fun x hx ↦ ?_⟩
        have hx' : x ∈ dyadicInterval1D (J : ℤ) ((j : ℕ) : ℤ) := hcell ▸ hx
        have hmem_o : x ∈ dyadicInterval1D ((k : ℤ) + 1) (2 * (p : ℤ) + 1) := ho_sub hx'
        have hnot_e : x ∉ dyadicInterval1D ((k : ℤ) + 1) (2 * (p : ℤ)) :=
          Set.disjoint_right.mp (disjoint_dyadicInterval1DEven_odd (k : ℤ) (p : ℤ)) hmem_o
        rw [haar1D_succ, Set.indicator_of_notMem hnot_e, Set.indicator_of_mem hmem_o,
          Pi.one_apply, zero_sub]
      · refine ⟨0, fun x hx ↦ ?_⟩
        have hx' : x ∈ dyadicInterval1D (J : ℤ) ((j : ℕ) : ℤ) := hcell ▸ hx
        rw [haar1D_succ, Set.indicator_of_notMem (Set.disjoint_left.mp he_disj hx'),
          Set.indicator_of_notMem (Set.disjoint_left.mp ho_disj hx'), sub_self]

/-- On `[0, 1)`, the 1D Haar inner products of `haarCellProj 0 1 J f` up to scale `J` coincide
with those of `f`. -/
theorem haarInner1D_haarCellProj_eq {J s p : ℕ} {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ico (0 : ℝ) 1) volume) (hs : s ≤ J) (hp : p < haarPosBound s) :
    haarInner1D (haarCellProj 0 1 J f) s p = haarInner1D f s p := by
  rw [haarInner1D_def, haarInner1D_def]
  have hp_int : IntegrableOn (fun x ↦ haarCellProj 0 1 J f x * haar1D s p x)
      (Set.Ico (0 : ℝ) 1) volume := by
    have hmem_p : MemLp (haarCellProj 0 1 J f) 2 (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
      rw [← restrict_Ioo_eq_restrict_Ico]
      exact memLp_haarCellProj 0 1 J f
    have hmem_h : MemLp (haar1D s p) 2 (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
      MemLp.of_bound (measurable_haar1D s p).aestronglyMeasurable 1
        (ae_of_all _ fun x ↦ by simpa only [Real.norm_eq_abs] using abs_haar1D_le_one s p x)
    exact hmem_p.integrable_mul hmem_h
  have hf_int : IntegrableOn (fun x ↦ f x * haar1D s p x) (Set.Ico (0 : ℝ) 1) volume := by
    have hcomm : (fun x ↦ f x * haar1D s p x) = fun x ↦ haar1D s p x * f x :=
      funext fun x ↦ mul_comm _ _
    rw [hcomm]
    exact hf.bdd_mul (measurable_haar1D s p).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by simpa only [Real.norm_eq_abs] using abs_haar1D_le_one s p x)
  have hpart : Set.Ico (0 : ℝ) 1 = ⋃ j : Fin (2 ^ J), haarCell 0 1 J j :=
    (iUnion_haarCell_eq_Ico 0 1 J).symm
  rw [hpart,
    integral_iUnion_fintype (measurableSet_haarCell 0 1 J)
      (fun i j hne ↦ haarCell_pairwiseDisjoint 0 1 J (Set.mem_univ i) (Set.mem_univ j) hne)
      (fun j ↦ hp_int.mono_set (haarCell_subset_Ico 0 1 J j)),
    integral_iUnion_fintype (measurableSet_haarCell 0 1 J)
      (fun i j hne ↦ haarCell_pairwiseDisjoint 0 1 J (Set.mem_univ i) (Set.mem_univ j) hne)
      (fun j ↦ hf_int.mono_set (haarCell_subset_Ico 0 1 J j))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  obtain ⟨c, hc⟩ := exists_const_haar1D_on_haarCell hs hp j
  have hL : Set.EqOn (fun x ↦ haarCellProj 0 1 J f x * haar1D s p x)
      (fun _ ↦ (⨍ y in haarCell 0 1 J j, f y) * c) (haarCell 0 1 J j) := fun x hx ↦ by
    dsimp only
    rw [haarCellProj_eq_on_haarCell 0 1 J f j hx, hc x hx]
  have hR : Set.EqOn (fun x ↦ f x * haar1D s p x) (fun x ↦ f x * c) (haarCell 0 1 J j) :=
    fun x hx ↦ by dsimp only; rw [hc x hx]
  have hm : volume.real (haarCell 0 1 J j) * ⨍ y in haarCell 0 1 J j, f y =
      ∫ x in haarCell 0 1 J j, f x := by
    simpa only [smul_eq_mul] using measure_smul_setAverage f (volume_haarCell_ne_top 0 1 J j)
  rw [setIntegral_congr_fun (measurableSet_haarCell 0 1 J j) hL,
    setIntegral_congr_fun (measurableSet_haarCell 0 1 J j) hR,
    setIntegral_const, smul_eq_mul, ← mul_assoc, hm, integral_mul_const]

/-- Bridge between the cell-average Haar projection on `[0, 1)` and the finite 1D dyadic Haar
wavelet expansion over `haar1DFinset J`. -/
theorem haarCellProj_zero_one_eq_sum_haar1D {J : ℕ} {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ico (0 : ℝ) 1) volume) (x : ℝ) :
    haarCellProj 0 1 J f x =
      ∑ q ∈ haar1DFinset J, haarCoeff1D f q.1 q.2 * haar1D q.1 q.2 x := by
  let m (j : Fin (2 ^ J)) : ℝ := ⨍ y in haarCell 0 1 J j, f y
  let c (q : ℕ × ℕ) : ℝ :=
    ∑ j : Fin (2 ^ J), m j * haarCoeff1D ((haarCell 0 1 J j).indicator 1) q.1 q.2
  have hexp : ∀ t : ℝ, haarCellProj 0 1 J f t =
      ∑ q ∈ haar1DFinset J, c q * haar1D q.1 q.2 t := fun t ↦ by
    rw [haarCellProj_apply]
    have hterm : ∀ j : Fin (2 ^ J),
        (haarCell 0 1 J j).indicator (fun _ ↦ ⨍ y in haarCell 0 1 J j, f y) t =
          ∑ q ∈ haar1DFinset J,
            (m j * haarCoeff1D ((haarCell 0 1 J j).indicator 1) q.1 q.2) *
              haar1D q.1 q.2 t := fun j ↦ by
      have hind_mul :
          (haarCell 0 1 J j).indicator (fun _ ↦ ⨍ y in haarCell 0 1 J j, f y) t =
            m j * (haarCell 0 1 J j).indicator (1 : ℝ → ℝ) t := by
        by_cases ht : t ∈ haarCell 0 1 J j
        · simp [Set.indicator_of_mem ht, m]
        · simp [Set.indicator_of_notMem ht]
      rw [hind_mul, haarCell_zero_one_eq_dyadicInterval1D J j,
        indicator_dyadicInterval1D_eq_sum (Int.natCast_nonneg j) (by exact_mod_cast j.isLt)
          le_rfl t,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [mul_assoc]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← Finset.sum_mul]
  have hcoeff : ∀ q ∈ haar1DFinset J, c q = haarCoeff1D f q.1 q.2 := fun q hq ↦ by
    have hq' := mem_haar1DFinset_iff.mp hq
    have hint_mul : ∀ r₁ r₂ : ℕ × ℕ,
        IntegrableOn (fun t ↦ haar1D r₁.1 r₁.2 t * haar1D r₂.1 r₂.2 t)
          (Set.Ico (0 : ℝ) 1) volume := fun r₁ r₂ ↦ by
      refine IntegrableOn.of_bound (by rw [Real.volume_Ico]; simp)
        ((measurable_haar1D r₁.1 r₁.2).mul (measurable_haar1D r₂.1 r₂.2)).aestronglyMeasurable
        1 ?_
      filter_upwards with t
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (abs_haar1D_le_one _ _ _) (abs_haar1D_le_one _ _ _)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have hinner : haarInner1D (haarCellProj 0 1 J f) q.1 q.2 = c q * haarNormSq1D q.1 q.2 := by
      rw [haarInner1D_def]
      have hmul : ∀ t, haarCellProj 0 1 J f t * haar1D q.1 q.2 t =
          ∑ r ∈ haar1DFinset J, c r * (haar1D r.1 r.2 t * haar1D q.1 q.2 t) := fun t ↦ by
        rw [hexp t, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      simp_rw [hmul]
      rw [integral_finsetSum (haar1DFinset J) fun r _ ↦ (hint_mul r q).const_mul (c r),
        Finset.sum_eq_single q]
      · rw [integral_const_mul, haarNormSq1D_def, haarInner1D_def]
      · intro r hr hrne
        have hr' := mem_haar1DFinset_iff.mp hr
        have hne' : r.1 ≠ q.1 ∨ r.2 ≠ q.2 := by
          by_contra hc; push Not at hc; exact hrne (Prod.ext hc.1 hc.2)
        rw [integral_const_mul,
          setIntegral_Ico_haar1D_mul_haar1D_of_ne hr'.2 hq'.2 hne', mul_zero]
      · exact fun hnot ↦ (hnot hq).elim
    have hnorm_pos : 0 < haarNormSq1D q.1 q.2 := by
      rw [haarNormSq1D_def, haarInner1D_def, setIntegral_Ico_haar1D_mul_haar1D_self hq'.2]
      split_ifs
      · exact zero_lt_one
      · exact zpow_pos two_pos _
    rw [haarInner1D_haarCellProj_eq hf hq'.1 hq'.2] at hinner
    rw [haarCoeff1D_def, hinner, mul_div_cancel_right₀ _ hnorm_pos.ne']
  rw [hexp x]
  exact Finset.sum_congr rfl fun q hq ↦ by rw [hcoeff q hq]

/-! ### 3. Cellwise Poincaré Inequality and $O(M^{-1})$ Convergence in $H^1(a, b)$ -/

section HaarProjectionConvergence

local instance instFiniteMeasureHaarProjIoo (a b : ℝ) :
    IsFiniteMeasure (volume.restrict ((⟨Set.Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
  ⟨by simp⟩

/-- Cellwise $L^2$ Poincaré inequality for $u \in H^1(a, b)$ on each dyadic cell
`haarCell a b J j`. -/
theorem setIntegral_haarCell_sub_average_sq_le {a b : ℝ}
    (u : W1p volume ⟨Set.Ioo a b, isOpen_Ioo⟩ 2) (J : ℕ) (j : Fin (2 ^ J)) :
    ∫ x in haarCell a b J j,
        (W1p.value u x - ⨍ y in haarCell a b J j, W1p.value u y) ^ 2 ≤
      (2 * ((b - a) / (2 ^ J : ℝ))) ^ 2 *
        ∫ x in haarCell a b J j, ‖W1p.gradient u x‖ ^ 2 := by
  set c : ℝ := a + ((j : ℝ) + 1 / 2) * ((b - a) / (2 ^ J : ℝ))
  set R : ℝ := ((b - a) / (2 ^ J : ℝ)) / 2
  have hball_eq : Metric.ball c R = haarCellOpen a b J j :=
    ball_midpoint_eq_haarCellOpen a b J j
  have hball_sub : Metric.ball c R ⊆ ((⟨Set.Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ) := by
    rw [hball_eq]
    exact haarCellOpen_subset_Ioo a b J j
  have hP := W1p.setIntegral_value_sub_setAverage_sq_le_of_ball_subset hball_sub u
  have hdim : Module.finrank ℝ ℝ = 1 := CommSemiring.finrank_self ℝ
  have hconst : (2 : ℝ) ^ (Module.finrank ℝ ℝ + 1) * R = 2 * ((b - a) / (2 ^ J : ℝ)) := by
    rw [hdim]
    dsimp only [R]
    ring
  have hrestrict : volume.restrict (Metric.ball c R) = volume.restrict (haarCell a b J j) := by
    rw [hball_eq, restrict_haarCellOpen_eq_restrict_haarCell]
  have havg : ⨍ y in Metric.ball c R, W1p.value u y = ⨍ y in haarCell a b J j, W1p.value u y := by
    simp only [setAverage_eq, hrestrict, measureReal_def]
  rw [hconst, havg] at hP
  simpa only [hrestrict] using hP

/-- Global squared $L^2$ convergence bound for `haarCellProj` on $H^1(a, b)$:
$\int_a^b (u - P_J u)^2 \le (2 (b - a) / 2^J)^2 \int_a^b \|u'\|^2$. -/
theorem setIntegral_Ioo_value_sub_haarCellProj_sq_le {a b : ℝ}
    (u : W1p volume ⟨Set.Ioo a b, isOpen_Ioo⟩ 2) (J : ℕ) :
    ∫ x in Set.Ioo a b, (W1p.value u x - haarCellProj a b J (W1p.value u) x) ^ 2 ≤
      (2 * ((b - a) / (2 ^ J : ℝ))) ^ 2 *
        ∫ x in Set.Ioo a b, ‖W1p.gradient u x‖ ^ 2 := by
  have hu_mem : MemLp (fun x ↦ W1p.value u x - haarCellProj a b J (W1p.value u) x) 2
      (volume.restrict (Set.Ioo a b)) :=
    (Lp.memLp (W1p.value u)).sub (memLp_haarCellProj a b J (W1p.value u))
  have herr_ico : IntegrableOn
      (fun x ↦ (W1p.value u x - haarCellProj a b J (W1p.value u) x) ^ 2)
      (Set.Ico a b) volume := by
    rw [IntegrableOn, ← restrict_Ioo_eq_restrict_Ico]
    simpa only [Real.norm_eq_abs, sq_abs] using hu_mem.integrable_norm_pow two_ne_zero
  have hgrad_ico : IntegrableOn (fun x ↦ ‖W1p.gradient u x‖ ^ 2) (Set.Ico a b) volume := by
    rw [IntegrableOn, ← restrict_Ioo_eq_restrict_Ico]
    exact (Lp.memLp (W1p.gradient u)).norm.integrable_sq
  have hpart : Set.Ico a b = ⋃ j : Fin (2 ^ J), haarCell a b J j :=
    (iUnion_haarCell_eq_Ico a b J).symm
  rw [restrict_Ioo_eq_restrict_Ico, hpart,
    integral_iUnion_fintype (measurableSet_haarCell a b J)
      (fun i j hne ↦ haarCell_pairwiseDisjoint a b J (Set.mem_univ i) (Set.mem_univ j) hne)
      (fun j ↦ herr_ico.mono_set (haarCell_subset_Ico a b J j)),
    integral_iUnion_fintype (measurableSet_haarCell a b J)
      (fun i j hne ↦ haarCell_pairwiseDisjoint a b J (Set.mem_univ i) (Set.mem_univ j) hne)
      (fun j ↦ hgrad_ico.mono_set (haarCell_subset_Ico a b J j)),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hcongr : Set.EqOn
      (fun x ↦ (W1p.value u x - haarCellProj a b J (W1p.value u) x) ^ 2)
      (fun x ↦ (W1p.value u x - ⨍ y in haarCell a b J j, W1p.value u y) ^ 2)
      (haarCell a b J j) := fun x hx ↦ by
    dsimp only
    rw [haarCellProj_eq_on_haarCell a b J (W1p.value u) j hx]
  rw [setIntegral_congr_fun (measurableSet_haarCell a b J j) hcongr]
  exact setIntegral_haarCell_sub_average_sq_le u J j

/-- Global $L^2$ norm convergence bound for `haarCellProj` on $H^1(a, b)$:
$\|u - P_J u\|_{L^2(a, b)} \le 2 (b - a) (2^J)^{-1} \|u'\|_{L^2(a, b)}$. -/
theorem l2Norm_value_sub_haarCellProj_le {a b : ℝ} (hab : a < b)
    (u : W1p volume ⟨Set.Ioo a b, isOpen_Ioo⟩ 2) (J : ℕ) :
    Real.sqrt (∫ x in Set.Ioo a b,
        (W1p.value u x - haarCellProj a b J (W1p.value u) x) ^ 2) ≤
      2 * (b - a) * (2 ^ J : ℝ)⁻¹ *
        Real.sqrt (∫ x in Set.Ioo a b, ‖W1p.gradient u x‖ ^ 2) := by
  have hsq := setIntegral_Ioo_value_sub_haarCellProj_sq_le u J
  have hrew : 2 * ((b - a) / (2 ^ J : ℝ)) = 2 * (b - a) * (2 ^ J : ℝ)⁻¹ := by ring
  rw [hrew] at hsq
  have hcoeff_nn : 0 ≤ 2 * (b - a) * (2 ^ J : ℝ)⁻¹ := by
    have : 0 ≤ b - a := sub_nonneg.mpr hab.le
    positivity
  calc Real.sqrt (∫ x in Set.Ioo a b,
          (W1p.value u x - haarCellProj a b J (W1p.value u) x) ^ 2)
      ≤ Real.sqrt ((2 * (b - a) * (2 ^ J : ℝ)⁻¹) ^ 2 *
          ∫ x in Set.Ioo a b, ‖W1p.gradient u x‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt ((2 * (b - a) * (2 ^ J : ℝ)⁻¹) ^ 2) *
          Real.sqrt (∫ x in Set.Ioo a b, ‖W1p.gradient u x‖ ^ 2) :=
        Real.sqrt_mul (sq_nonneg _) _
    _ = 2 * (b - a) * (2 ^ J : ℝ)⁻¹ *
          Real.sqrt (∫ x in Set.Ioo a b, ‖W1p.gradient u x‖ ^ 2) := by
        rw [Real.sqrt_sq hcoeff_nn]

/-- Extended $L^2$ seminorm convergence bound for `haarCellProj` on $H^1(a, b)$. -/
theorem eLpNorm_value_sub_haarCellProj_le {a b : ℝ} (hab : a < b)
    (u : W1p volume ⟨Set.Ioo a b, isOpen_Ioo⟩ 2) (J : ℕ) :
    eLpNorm (fun x ↦ W1p.value u x - haarCellProj a b J (W1p.value u) x) 2
        (volume.restrict (Set.Ioo a b)) ≤
      ENNReal.ofReal (2 * (b - a) * (2 ^ J : ℝ)⁻¹) * ‖W1p.gradient u‖ₑ := by
  have hu_mem : MemLp (fun x ↦ W1p.value u x - haarCellProj a b J (W1p.value u) x) 2
      (volume.restrict (Set.Ioo a b)) :=
    (Lp.memLp (W1p.value u)).sub (memLp_haarCellProj a b J (W1p.value u))
  have hl2 : ‖hu_mem.toLp _‖ = Real.sqrt (∫ x in Set.Ioo a b,
      (W1p.value u x - haarCellProj a b J (W1p.value u) x) ^ 2) := by
    have hsq : ‖hu_mem.toLp _‖ ^ 2 = ∫ x in Set.Ioo a b,
        (W1p.value u x - haarCellProj a b J (W1p.value u) x) ^ 2 := by
      rw [hu_mem.norm_toLp_sq]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [Real.norm_eq_abs, sq_abs])
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hgrad : ‖W1p.gradient u‖ = Real.sqrt (∫ x in Set.Ioo a b, ‖W1p.gradient u x‖ ^ 2) := by
    have hsq : ‖W1p.gradient u‖ ^ 2 = ∫ x in Set.Ioo a b, ‖W1p.gradient u x‖ ^ 2 :=
      (W1p.integral_norm_gradient_sq_eq_norm_gradient_sq u).symm
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hle : ‖hu_mem.toLp _‖ ≤ 2 * (b - a) * (2 ^ J : ℝ)⁻¹ * ‖W1p.gradient u‖ := by
    rw [hl2, hgrad]
    exact l2Norm_value_sub_haarCellProj_le hab u J
  have hcoeff_nn : 0 ≤ 2 * (b - a) * (2 ^ J : ℝ)⁻¹ := by
    have : 0 ≤ b - a := sub_nonneg.mpr hab.le
    positivity
  have hofReal : ENNReal.ofReal ‖hu_mem.toLp _‖ ≤
      ENNReal.ofReal (2 * (b - a) * (2 ^ J : ℝ)⁻¹) * ENNReal.ofReal ‖W1p.gradient u‖ := by
    rw [← ENNReal.ofReal_mul hcoeff_nn]
    exact ENNReal.ofReal_le_ofReal hle
  rwa [ofReal_norm, Lp.eNorm_toLp, ofReal_norm] at hofReal

/-- Specialization of the squared $L^2$ convergence bound to an interval starting at `0`. -/
theorem setIntegral_Ioo_zero_sub_haarCellProj_sq_le {Smax : ℝ}
    (u : W1p volume ⟨Set.Ioo 0 Smax, isOpen_Ioo⟩ 2) (J : ℕ) :
    ∫ x in Set.Ioo 0 Smax, (W1p.value u x - haarCellProj 0 Smax J (W1p.value u) x) ^ 2 ≤
      (2 * Smax / (2 ^ J : ℝ)) ^ 2 * ∫ x in Set.Ioo 0 Smax, ‖W1p.gradient u x‖ ^ 2 := by
  have h := setIntegral_Ioo_value_sub_haarCellProj_sq_le u J
  simpa only [sub_zero, mul_div_assoc'] using h

/-- Specialization of the $L^2$ norm convergence bound to an interval starting at `0`. -/
theorem l2Norm_value_sub_haarCellProj_zero_le {Smax : ℝ} (hS : 0 < Smax)
    (u : W1p volume ⟨Set.Ioo 0 Smax, isOpen_Ioo⟩ 2) (J : ℕ) :
    Real.sqrt (∫ x in Set.Ioo 0 Smax,
        (W1p.value u x - haarCellProj 0 Smax J (W1p.value u) x) ^ 2) ≤
      (2 * Smax / (2 ^ J : ℝ)) *
        Real.sqrt (∫ x in Set.Ioo 0 Smax, ‖W1p.gradient u x‖ ^ 2) := by
  have h := l2Norm_value_sub_haarCellProj_le hS u J
  simpa only [sub_zero, mul_div_assoc', div_eq_mul_inv] using h

end HaarProjectionConvergence

/-! ### 4. Non-Vacuity on Constants and Sharpness on `(0, 1)` -/

section HaarProjectionSharpness

local instance instFiniteMeasureHaarProjIooSharp (a b : ℝ) :
    IsFiniteMeasure (volume.restrict ((⟨Set.Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
  ⟨by simp⟩

/-- The Haar cell-average projection error vanishes identically on constant Sobolev functions. -/
theorem haarCellProj_const_eq_zero_error {a b : ℝ} (hab : a < b) (c : ℝ) (J : ℕ) :
    ∫ x in Set.Ioo a b,
        (W1p.value (W1p.const c : W1p volume ⟨Set.Ioo a b, isOpen_Ioo⟩ 2) x -
          haarCellProj a b J
            (W1p.value (W1p.const c : W1p volume ⟨Set.Ioo a b, isOpen_Ioo⟩ 2)) x) ^ 2 = 0 := by
  set u : W1p volume ⟨Set.Ioo a b, isOpen_Ioo⟩ 2 := W1p.const c
  have hval : W1p.value u =ᵐ[volume.restrict (Set.Ioo a b)] fun _ ↦ c := by
    have h0 := Lp.coeFn_const 2
      (volume.restrict ((⟨Set.Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) c
    dsimp only [u]
    rw [W1p.value_const]
    exact h0
  have hcell_avg : ∀ j : Fin (2 ^ J),
      ⨍ y in haarCell a b J j, W1p.value u y = c := fun j ↦ by
    have hval_j : W1p.value u =ᵐ[volume.restrict (haarCell a b J j)] fun _ ↦ c := by
      have hico : W1p.value u =ᵐ[volume.restrict (Set.Ico a b)] fun _ ↦ c := by
        rwa [← restrict_Ioo_eq_restrict_Ico]
      exact ae_restrict_of_ae_restrict_of_subset (haarCell_subset_Ico a b J j) hico
    rw [average_congr hval_j,
      setAverage_const (volume_haarCell_ne_zero hab J j) (volume_haarCell_ne_top a b J j) c]
  have hproj : ∀ x ∈ Set.Ioo a b, haarCellProj a b J (W1p.value u) x = c := fun x hx ↦ by
    have hx_ico : x ∈ Set.Ico a b := Ioo_subset_Ico_self hx
    rw [← iUnion_haarCell_eq_Ico a b J, Set.mem_iUnion] at hx_ico
    obtain ⟨j, hj⟩ := hx_ico
    rw [haarCellProj_eq_on_haarCell a b J (W1p.value u) j hj, hcell_avg j]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hval, ae_restrict_mem measurableSet_Ioo] with x hxu hx
  rw [Pi.zero_apply, hxu, hproj x hx, sub_self, sq, mul_zero]

private lemma setAverage_haarCell_zero_one_id (J : ℕ) (j : Fin (2 ^ J)) :
    ⨍ y in haarCell 0 1 J j, y = ((j : ℝ) + 1 / 2) * (2 ^ J : ℝ)⁻¹ := by
  set h : ℝ := (2 ^ J : ℝ)⁻¹
  have hh_pos : 0 < h := by positivity
  set l : ℝ := (j : ℝ) * h
  set r : ℝ := ((j : ℝ) + 1) * h
  have hle : l ≤ r := by dsimp only [l, r]; nlinarith
  have hcell : haarCell 0 1 J j = Set.Ico l r := by
    rw [haarCell_def]
    simp only [zero_add, sub_zero, one_div, l, r, h]
  have hvol : volume.real (haarCell 0 1 J j) = h := by
    rw [volume_real_haarCell zero_le_one J j, sub_zero, one_div]
  have hint : ∫ y in haarCell 0 1 J j, y = (r ^ 2 - l ^ 2) / 2 := by
    rw [hcell, ← restrict_Ioo_eq_restrict_Ico, restrict_Ioo_eq_restrict_Ioc,
      ← intervalIntegral.integral_of_le hle, integral_id]
  rw [setAverage_eq, smul_eq_mul, hvol, hint]
  dsimp only [l, r]
  field_simp [hh_pos.ne']
  ring

private lemma setIntegral_haarCell_zero_one_id_sub_avg_sq (J : ℕ) (j : Fin (2 ^ J)) :
    ∫ x in haarCell 0 1 J j, (x - ((j : ℝ) + 1 / 2) * (2 ^ J : ℝ)⁻¹) ^ 2 =
      (1 / 12 : ℝ) * ((2 ^ J : ℝ)⁻¹) ^ 3 := by
  set h : ℝ := (2 ^ J : ℝ)⁻¹
  have hh_pos : 0 < h := by positivity
  set l : ℝ := (j : ℝ) * h
  set r : ℝ := ((j : ℝ) + 1) * h
  set m : ℝ := ((j : ℝ) + 1 / 2) * h
  have hle : l ≤ r := by dsimp only [l, r]; nlinarith
  have hcell : haarCell 0 1 J j = Set.Ico l r := by
    rw [haarCell_def]
    simp only [zero_add, sub_zero, one_div, l, r, h]
  rw [hcell, ← restrict_Ioo_eq_restrict_Ico, restrict_Ioo_eq_restrict_Ioc,
    ← intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_comp_sub_right (f := fun y ↦ y ^ 2) m, integral_pow]
  have hl : l - m = -(h / 2) := by dsimp only [l, m]; ring
  have hr : r - m = h / 2 := by dsimp only [r, m]; ring
  rw [hl, hr]
  norm_num
  ring

private lemma setIntegral_Ioo_zero_one_id_sub_haarCellProj_sq (J : ℕ) :
    ∫ x in Set.Ioo (0 : ℝ) 1, (x - haarCellProj 0 1 J (fun t : ℝ ↦ t) x) ^ 2 =
      1 / (12 * ((2 ^ J : ℝ) ^ 2)) := by
  let f : ℝ → ℝ := fun t ↦ t
  have hint_ico : IntegrableOn (fun x ↦ (x - haarCellProj 0 1 J f x) ^ 2)
      (Set.Ico 0 1) volume := by
    have hf_ico : MemLp f 2 (volume.restrict (Set.Ico 0 1)) := by
      rw [← restrict_Ioo_eq_restrict_Ico]
      exact ContinuousOn.memLp_restrict_of_subset_isCompact (μ := volume)
        continuous_id.continuousOn isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
    have hp_ico : MemLp (haarCellProj 0 1 J f) 2 (volume.restrict (Set.Ico 0 1)) := by
      rw [← restrict_Ioo_eq_restrict_Ico]
      exact memLp_haarCellProj 0 1 J f
    rw [IntegrableOn]
    simpa only [Real.norm_eq_abs, sq_abs, Pi.sub_apply] using
      (hf_ico.sub hp_ico).integrable_norm_pow two_ne_zero
  have hpart : Set.Ico (0 : ℝ) 1 = ⋃ j : Fin (2 ^ J), haarCell 0 1 J j :=
    (iUnion_haarCell_eq_Ico 0 1 J).symm
  rw [restrict_Ioo_eq_restrict_Ico, hpart,
    integral_iUnion_fintype (measurableSet_haarCell 0 1 J)
      (fun i j hne ↦ haarCell_pairwiseDisjoint 0 1 J (Set.mem_univ i) (Set.mem_univ j) hne)
      (fun j ↦ hint_ico.mono_set (haarCell_subset_Ico 0 1 J j))]
  have hterm : ∀ j : Fin (2 ^ J),
      ∫ x in haarCell 0 1 J j, (x - haarCellProj 0 1 J f x) ^ 2 =
        (1 / 12 : ℝ) * ((2 ^ J : ℝ)⁻¹) ^ 3 := fun j ↦ by
    have hcongr_j : Set.EqOn (fun x ↦ (x - haarCellProj 0 1 J f x) ^ 2)
        (fun x ↦ (x - ((j : ℝ) + 1 / 2) * (2 ^ J : ℝ)⁻¹) ^ 2) (haarCell 0 1 J j) :=
      fun x hx ↦ by
        dsimp only
        rw [haarCellProj_eq_on_haarCell 0 1 J f j hx, setAverage_haarCell_zero_one_id J j]
    rw [setIntegral_congr_fun (measurableSet_haarCell 0 1 J j) hcongr_j]
    exact setIntegral_haarCell_zero_one_id_sub_avg_sq J j
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h2 : (2 ^ J : ℝ) ≠ 0 := by positivity
  field_simp [h2]

-- Sharpness and non-vacuity check on `(0, 1)`: the linear Sobolev function
-- `u(x) = x` belongs to `H^1(0, 1)` with weak gradient `1` and exact squared `L^2`
-- projection error `1 / (12 * (2 ^ J) ^ 2)` at every dyadic resolution `J`.
example :
    ∃ u : W1p volume ⟨Set.Ioo 0 1, isOpen_Ioo⟩ 2,
      (∫ x in Set.Ioo 0 1, ‖W1p.gradient u x‖ ^ 2 = 1) ∧
      ∀ J : ℕ,
        ∫ x in Set.Ioo 0 1,
            (W1p.value u x - haarCellProj 0 1 J (W1p.value u) x) ^ 2 =
          1 / (12 * ((2 ^ J : ℝ) ^ 2)) ∧
        0 < 1 / (12 * ((2 ^ J : ℝ) ^ 2)) := by
  let Ω : Opens ℝ := ⟨Set.Ioo 0 1, isOpen_Ioo⟩
  have hcont : ContDiffOn ℝ 1 (id : ℝ → ℝ) Ω := contDiffOn_id
  have hv : MemLp (id : ℝ → ℝ) 2 (volume.restrict Ω) :=
    ContinuousOn.memLp_restrict_of_subset_isCompact (μ := volume)
      continuous_id.continuousOn isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
  have hgrad_eq : (∇ (id : ℝ → ℝ)) = fun _ ↦ 1 := by
    refine gradient_eq fun x ↦ hasGradientAt_iff_hasFDerivAt.2 ?_
    have hid : (InnerProductSpace.toDual ℝ ℝ) 1 = ContinuousLinearMap.id ℝ ℝ := by
      apply ContinuousLinearMap.ext_ring
      simp
    rw [hid]
    exact hasFDerivAt_id x
  have hg : MemLp (∇ (id : ℝ → ℝ)) 2 (volume.restrict Ω) := by
    rw [hgrad_eq]
    exact memLp_const (1 : ℝ)
  obtain ⟨u, hval_u, hgrad_u⟩ :=
    W1p.exists_value_gradient_ae_eq_of_contDiffOn (Omega := Ω) hcont hv hg
  have hgrad_u' : W1p.gradient u =ᵐ[volume.restrict (Set.Ioo 0 1)] fun _ ↦ (1 : ℝ) := by
    rwa [hgrad_eq] at hgrad_u
  refine ⟨u, ?_, fun J ↦ ⟨?_, by positivity⟩⟩
  · have hcongr : (fun x ↦ ‖W1p.gradient u x‖ ^ 2) =ᵐ[volume.restrict (Set.Ioo 0 1)]
        fun _ ↦ (1 : ℝ) := by
      filter_upwards [hgrad_u'] with x hx
      rw [hx]
      norm_num
    rw [integral_congr_ae hcongr, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_def, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one]
  · have hval_ico : W1p.value u =ᵐ[volume.restrict (Set.Ico 0 1)] fun t : ℝ ↦ t := by
      rw [← restrict_Ioo_eq_restrict_Ico]
      exact hval_u
    have havg_u : ∀ j : Fin (2 ^ J),
        ⨍ y in haarCell 0 1 J j, W1p.value u y =
          ⨍ y in haarCell 0 1 J j, y := fun j ↦
      average_congr (ae_restrict_of_ae_restrict_of_subset (haarCell_subset_Ico 0 1 J j) hval_ico)
    have hcongr_ico : (fun x ↦ (W1p.value u x - haarCellProj 0 1 J (W1p.value u) x) ^ 2)
        =ᵐ[volume.restrict (Set.Ico 0 1)]
        fun x ↦ (x - haarCellProj 0 1 J (fun t : ℝ ↦ t) x) ^ 2 := by
      filter_upwards [hval_ico, ae_restrict_mem measurableSet_Ico] with x hx hx_ico
      have hx_u := hx_ico
      rw [← iUnion_haarCell_eq_Ico 0 1 J, Set.mem_iUnion] at hx_u
      obtain ⟨j, hj⟩ := hx_u
      rw [hx, haarCellProj_eq_on_haarCell 0 1 J (W1p.value u) j hj,
        haarCellProj_eq_on_haarCell 0 1 J (fun t : ℝ ↦ t) j hj, havg_u j]
    rw [restrict_Ioo_eq_restrict_Ico, integral_congr_ae hcongr_ico, ← restrict_Ioo_eq_restrict_Ico]
    exact setIntegral_Ioo_zero_one_id_sub_haarCellProj_sq J

end HaarProjectionSharpness

end PaperLib.Approximation
