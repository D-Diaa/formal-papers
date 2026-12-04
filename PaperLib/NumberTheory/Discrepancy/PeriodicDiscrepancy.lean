module

public import PaperLib.NumberTheory.Discrepancy.Sequence

import PaperLib.NumberTheory.Analytic.ErdosTuran
import PaperLib.NumberTheory.Analytic.VaalerApproximation

/-!
# The Multidimensional Erdős–Turán–Koksma Inequality

Multidimensional periodic $L_\infty$ discrepancy, Erdős–Turán–Koksma frequency weights, Cochrane's
tensor-product Vaaler proof of the multidimensional Erdős–Turán–Koksma discrepancy inequality with
explicit constant $C_{\mathrm{ETK}}(d) = (d + 1) 2^d$ for star, extreme, and periodic $L_\infty$
discrepancies, quantitative box-hitting and multidimensional Weyl equidistribution corollaries, and
sharpness / vanishing-exponential-sum witnesses in dimensions $d = 1$ and $d \ge 0$.

## Main declarations

* `NumberTheory.Discrepancy.linfPeriodicDiscrepancy`,
  `NumberTheory.Discrepancy.seqPeriodicDiscrepancy`,
  `NumberTheory.Discrepancy.linfExtremeDiscrepancy_le_linfPeriodicDiscrepancy`,
  `NumberTheory.Discrepancy.seqExtremeDiscrepancy_le_periodic`:
  unnormalized and normalized periodic $L_\infty$ discrepancies and domination over extreme and
  star discrepancies.
* `NumberTheory.Discrepancy.erdosTuranWeight`,
  `NumberTheory.Discrepancy.erdosTuranFreqFinset`,
  `NumberTheory.Discrepancy.erdosTuranConst`:
  product frequency weights $R(\mathbf{h}) = \prod_{i=1}^d \max(1, |h_i|)$, truncated nonzero
  frequency box $\Lambda_d(N)$, and dimensional constant $C_{\mathrm{ETK}}(d) = (d + 1) 2^d$.
* `NumberTheory.Discrepancy.linfStarDiscrepancy_fract_le_erdos_turan_koksma`,
  `NumberTheory.Discrepancy.linfPeriodicDiscrepancy_fract_le_erdos_turan_koksma`,
  `NumberTheory.Discrepancy.linfExtremeDiscrepancy_fract_le_erdos_turan_koksma`,
  `NumberTheory.Discrepancy.seqPeriodicDiscrepancy_fract_le_erdos_turan_koksma`,
  `NumberTheory.Discrepancy.seqExtremeDiscrepancy_fract_le_erdos_turan_koksma`,
  `NumberTheory.Discrepancy.seqStarDiscrepancy_fract_le_erdos_turan_koksma`:
  unnormalized and normalized multidimensional Erdős–Turán–Koksma inequalities.
* `NumberTheory.Discrepancy.exists_mem_Icc_fract_mem_axisBox_of_seqExtremeDiscrepancy_lt`,
  `NumberTheory.Discrepancy.exists_mem_Icc_fract_mem_axisBox_of_erdos_turan_koksma_lt`,
  `NumberTheory.Discrepancy.exists_mem_Icc_fract_mem_periodicBox_of_seqPeriodicDiscrepancy_lt`,
  `NumberTheory.Discrepancy.isUniformlyDistributedCube_fract_of_tendsto_stdExp`:
  quantitative box-hitting principles and multidimensional Weyl sufficiency criterion.
* `NumberTheory.Discrepancy.seqStarDiscrepancy_const_zero_finOne`,
  `NumberTheory.Discrepancy.seqExtremeDiscrepancy_const_zero_finOne`,
  `NumberTheory.Discrepancy.not_seqExtremeDiscrepancy_const_zero_le_const_div`,
  `NumberTheory.Discrepancy.seqPeriodicDiscrepancy_fract_div_natCast_le`,
  `NumberTheory.Discrepancy.seqExtremeDiscrepancy_fract_div_natCast_le`,
  `NumberTheory.Discrepancy.seqPeriodicDiscrepancy_korobovLattice_le`,
  `NumberTheory.Discrepancy.seqExtremeDiscrepancy_korobovLattice_le`:
  sharpness witness for the exponential-sum term and vanishing-sum rational grid / Korobov lattice
  benchmarks in dimension $1$ and arbitrary dimension $d$.
-/

@[expose] public section

open MeasureTheory Set
open PaperLib.MeasureTheory
open scoped BigOperators

namespace NumberTheory.Discrepancy

/-! ### 1. Periodic $L_\infty$ Discrepancy and Erdős–Turán–Koksma Weights -/

/-- Unnormalized periodic $L_\infty$ discrepancy
$D_N^{\mathrm{per}}(\mathcal{P}) = \sup_{x, y \in [0, 1)^d} |\Delta(\mathcal{P}, I(x, y))|$. -/
noncomputable def linfPeriodicDiscrepancy {d N : ℕ} (P : Fin N → Fin d → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x ∈ unitCube d, ∃ y ∈ unitCube d,
    r = |localDiscrepancy P (periodicBox x y)|}

theorem linfPeriodicDiscrepancy_def {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    linfPeriodicDiscrepancy P =
      sSup {r : ℝ | ∃ x ∈ unitCube d, ∃ y ∈ unitCube d,
        r = |localDiscrepancy P (periodicBox x y)|} := rfl

private lemma abs_localDiscrepancy_periodicBox_le_card {d N : ℕ} (P : Fin N → Fin d → ℝ)
    {x y : Fin d → ℝ} (hx : x ∈ unitCube d) (hy : y ∈ unitCube d) :
    |localDiscrepancy P (periodicBox x y)| ≤ (N : ℝ) := by
  refine abs_localDiscrepancy_le P ?_
  rw [volume_real_periodicBox hx hy]
  refine Finset.prod_le_one₀ (fun i _ ↦ ?_) (fun i _ ↦ ?_)
  · have hxi := mem_unitCube.mp hx i
    have hyi := mem_unitCube.mp hy i
    split_ifs <;> linarith [hxi.1, hxi.2, hyi.1, hyi.2]
  · have hxi := mem_unitCube.mp hx i
    have hyi := mem_unitCube.mp hy i
    split_ifs <;> linarith [hxi.1, hxi.2, hyi.1, hyi.2]

/-- Boundedness above of the supremum set defining `linfPeriodicDiscrepancy`. -/
theorem bddAbove_abs_localDiscrepancy_periodic {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    BddAbove {r : ℝ | ∃ x ∈ unitCube d, ∃ y ∈ unitCube d,
      r = |localDiscrepancy P (periodicBox x y)|} := by
  refine ⟨(N : ℝ), ?_⟩
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact abs_localDiscrepancy_periodicBox_le_card P hx hy

/-- Pointwise bound on `|localDiscrepancy P (periodicBox x y)|` by `linfPeriodicDiscrepancy P`. -/
theorem abs_localDiscrepancy_le_linfPeriodicDiscrepancy {d N : ℕ} (P : Fin N → Fin d → ℝ)
    {x y : Fin d → ℝ} (hx : x ∈ unitCube d) (hy : y ∈ unitCube d) :
    |localDiscrepancy P (periodicBox x y)| ≤ linfPeriodicDiscrepancy P :=
  le_csSup (bddAbove_abs_localDiscrepancy_periodic P) ⟨x, hx, y, hy, rfl⟩

/-- Nonnegativity of `linfPeriodicDiscrepancy`. -/
theorem linfPeriodicDiscrepancy_nonneg {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    0 ≤ linfPeriodicDiscrepancy P :=
  (abs_nonneg _).trans
    (abs_localDiscrepancy_le_linfPeriodicDiscrepancy P (zero_mem_unitCube d) (zero_mem_unitCube d))

/-- Unnormalized periodic $L_\infty$ discrepancy never exceeds the number of points $N$. -/
theorem linfPeriodicDiscrepancy_le_card {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    linfPeriodicDiscrepancy P ≤ (N : ℝ) := by
  rw [linfPeriodicDiscrepancy_def]
  refine csSup_le ⟨|localDiscrepancy P (periodicBox 0 0)|, 0, zero_mem_unitCube d, 0,
    zero_mem_unitCube d, rfl⟩ ?_
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact abs_localDiscrepancy_periodicBox_le_card P hx hy

/-- Permutation invariance of `linfPeriodicDiscrepancy`. -/
theorem linfPeriodicDiscrepancy_comp_equiv {d M N : ℕ} (P : Fin N → Fin d → ℝ)
    (e : Fin M ≃ Fin N) : linfPeriodicDiscrepancy (P ∘ e) = linfPeriodicDiscrepancy P := by
  simp_rw [linfPeriodicDiscrepancy_def, localDiscrepancy_comp_equiv]

/-- Domination $D_N(\mathcal{P}) \le D_N^{\mathrm{per}}(\mathcal{P})$ of extreme $L_\infty$
discrepancy by periodic $L_\infty$ discrepancy. -/
theorem linfExtremeDiscrepancy_le_linfPeriodicDiscrepancy {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    linfExtremeDiscrepancy P ≤ linfPeriodicDiscrepancy P := by
  rw [linfExtremeDiscrepancy_def]
  refine csSup_le ⟨|localDiscrepancy P (axisBox 0 0)|, 0, ⟨le_rfl, fun _ ↦ zero_le_one⟩, 0,
    ⟨le_rfl, fun _ ↦ zero_le_one⟩, fun _ ↦ le_rfl, rfl⟩ ?_
  rintro _ ⟨x, hx, y, hy, hxy, rfl⟩
  by_cases hlt : ∀ i, x i < y i
  · let y' : Fin d → ℝ := fun i ↦ if y i < 1 then y i else 0
    have hx_mem : x ∈ unitCube d :=
      mem_unitCube.mpr fun i ↦ ⟨hx.1 i, (hlt i).trans_le (hy.2 i)⟩
    have hy'_mem : y' ∈ unitCube d := mem_unitCube.mpr fun i ↦ by
      dsimp only [y']
      split_ifs with h1
      · exact ⟨(hx.1 i).trans (hlt i).le, h1⟩
      · exact ⟨le_rfl, zero_lt_one⟩
    have hbox : axisBox x y = periodicBox x y' := by
      ext z
      simp only [mem_axisBox, mem_periodicBox]
      refine forall_congr' fun i ↦ ?_
      dsimp only [y']
      by_cases h1 : y i < 1
      · simp [h1, periodicIco_def, hlt i]
      · have hy1 : y i = 1 := le_antisymm (hy.2 i) (not_lt.mp h1)
        have hnx0 : ¬ (x i < 0) := not_lt.mpr (hx.1 i)
        simp [hy1, periodicIco_def, hnx0]
    rw [hbox]
    exact abs_localDiscrepancy_le_linfPeriodicDiscrepancy P hx_mem hy'_mem
  · push Not at hlt
    obtain ⟨i₀, hi₀⟩ := hlt
    have hempty : axisBox x y = ∅ := by
      ext z
      simp only [mem_axisBox, Set.mem_Ico, Set.mem_empty_iff_false, iff_false]
      intro hz
      linarith [(hz i₀).1, (hz i₀).2, hi₀]
    rw [hempty, localDiscrepancy_empty, abs_zero]
    exact linfPeriodicDiscrepancy_nonneg P

/-- Normalized periodic $L_\infty$ discrepancy
$D_N^{\mathrm{per}}(\omega) = N^{-1} D_N^{\mathrm{per}}(\omega_1, \dots, \omega_N)$. -/
noncomputable def seqPeriodicDiscrepancy {d : ℕ} (ω : ℕ → Fin d → ℝ) (N : ℕ) : ℝ :=
  linfPeriodicDiscrepancy (seqPrefix ω N) / (N : ℝ)

theorem seqPeriodicDiscrepancy_def {d : ℕ} (ω : ℕ → Fin d → ℝ) (N : ℕ) :
    seqPeriodicDiscrepancy ω N = linfPeriodicDiscrepancy (seqPrefix ω N) / (N : ℝ) := rfl

@[simp, grind =] theorem seqPeriodicDiscrepancy_zero {d : ℕ} (ω : ℕ → Fin d → ℝ) :
    seqPeriodicDiscrepancy ω 0 = 0 := by simp [seqPeriodicDiscrepancy_def]

/-- Nonnegativity of `seqPeriodicDiscrepancy`. -/
theorem seqPeriodicDiscrepancy_nonneg {d : ℕ} (ω : ℕ → Fin d → ℝ) (N : ℕ) :
    0 ≤ seqPeriodicDiscrepancy ω N :=
  div_nonneg (linfPeriodicDiscrepancy_nonneg _) (Nat.cast_nonneg N)

/-- Upper bound `seqPeriodicDiscrepancy ω N ≤ 1`. -/
theorem seqPeriodicDiscrepancy_le_one {d : ℕ} (ω : ℕ → Fin d → ℝ) (N : ℕ) :
    seqPeriodicDiscrepancy ω N ≤ 1 := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · exact (div_le_one (by positivity)).mpr (linfPeriodicDiscrepancy_le_card _)

/-- Extreme sequence discrepancy never exceeds periodic sequence discrepancy. -/
theorem seqExtremeDiscrepancy_le_periodic {d : ℕ} (ω : ℕ → Fin d → ℝ) (N : ℕ) :
    seqExtremeDiscrepancy ω N ≤ seqPeriodicDiscrepancy ω N :=
  div_le_div_of_nonneg_right
    (linfExtremeDiscrepancy_le_linfPeriodicDiscrepancy _) (Nat.cast_nonneg N)

/-- Pointwise periodic-box frequency error is bounded by `seqPeriodicDiscrepancy ω N` for
$N \ge 1$. -/
theorem abs_div_card_filter_periodicBox_sub_volume_le_seqPeriodicDiscrepancy {d : ℕ}
    (ω : ℕ → Fin d → ℝ) {N : ℕ} (hN : 1 ≤ N) {x y : Fin d → ℝ}
    (hx : x ∈ unitCube d) (hy : y ∈ unitCube d)
    [DecidablePred fun j : ℕ ↦ ω j ∈ periodicBox x y] :
    |(((Finset.Icc 1 N).filter fun j ↦ ω j ∈ periodicBox x y).card : ℝ) / (N : ℝ) -
        volume.real (periodicBox x y)| ≤ seqPeriodicDiscrepancy ω N := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  rw [← pointCount_seqPrefix_eq_card_Icc, seqPeriodicDiscrepancy_def,
    show (pointCount (seqPrefix ω N) (periodicBox x y) : ℝ) / (N : ℝ) -
        volume.real (periodicBox x y) =
      localDiscrepancy (seqPrefix ω N) (periodicBox x y) / (N : ℝ) by
      rw [localDiscrepancy_def]; field_simp [hNpos.ne'], abs_div, abs_of_pos hNpos]
  exact div_le_div_of_nonneg_right
    (abs_localDiscrepancy_le_linfPeriodicDiscrepancy _ hx hy) hNpos.le

/-- Multidimensional Erdős–Turán–Koksma product frequency weight
$R(\mathbf{h}) = \prod_{i=1}^d \max(1, |h_i|)$. -/
def erdosTuranWeight {d : ℕ} (h : Fin d → ℤ) : ℕ :=
  ∏ i : Fin d, max 1 (h i).natAbs

theorem erdosTuranWeight_def {d : ℕ} (h : Fin d → ℤ) :
    erdosTuranWeight h = ∏ i : Fin d, max 1 (h i).natAbs := rfl

@[simp, grind =] theorem erdosTuranWeight_zero (d : ℕ) :
    erdosTuranWeight (0 : Fin d → ℤ) = 1 := by simp [erdosTuranWeight_def]

@[simp, grind =] theorem erdosTuranWeight_neg {d : ℕ} (h : Fin d → ℤ) :
    erdosTuranWeight (-h) = erdosTuranWeight h := by simp [erdosTuranWeight_def]

/-- Every Erdős–Turán–Koksma frequency weight is at least $1$. -/
theorem one_le_erdosTuranWeight {d : ℕ} (h : Fin d → ℤ) : 1 ≤ erdosTuranWeight h :=
  Finset.one_le_prod fun _ _ ↦ le_max_left 1 _

/-- Strict positivity of `erdosTuranWeight`. -/
theorem erdosTuranWeight_pos {d : ℕ} (h : Fin d → ℤ) : 0 < erdosTuranWeight h :=
  lt_of_lt_of_le zero_lt_one (one_le_erdosTuranWeight h)

/-- Real cast of `erdosTuranWeight` as $\prod_{i=1}^d \max(1, |h_i|)$. -/
theorem cast_erdosTuranWeight_eq_prod_max {d : ℕ} (h : Fin d → ℤ) :
    (erdosTuranWeight h : ℝ) = ∏ i : Fin d, max (1 : ℝ) |(h i : ℝ)| := by
  rw [erdosTuranWeight_def, Nat.cast_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Nat.cast_max, Nat.cast_one, Nat.cast_natAbs, Int.cast_abs]

/-- Truncated nonzero integer frequency box
$\Lambda_d(N) = ([-N, N] \cap \mathbb{Z})^d \setminus \{0\}$. -/
def erdosTuranFreqFinset (d N : ℕ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(N : ℤ)) N).erase 0

theorem erdosTuranFreqFinset_def (d N : ℕ) :
    erdosTuranFreqFinset d N =
      (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(N : ℤ)) N).erase 0 := rfl

@[grind =] theorem mem_erdosTuranFreqFinset {d N : ℕ} {h : Fin d → ℤ} :
    h ∈ erdosTuranFreqFinset d N ↔ h ≠ 0 ∧ ∀ i : Fin d, |h i| ≤ (N : ℤ) := by
  rw [erdosTuranFreqFinset_def, Finset.mem_erase, Fintype.mem_piFinset]
  simp_rw [Finset.mem_Icc, ← abs_le]

@[simp, grind =] theorem erdosTuranFreqFinset_zero_right (d : ℕ) :
    erdosTuranFreqFinset d 0 = ∅ := by
  ext h
  simp only [mem_erdosTuranFreqFinset, Nat.cast_zero, abs_nonpos_iff, Finset.notMem_empty,
    iff_false, not_and]
  intro hne hall
  exact hne (funext hall)

@[simp, grind =] theorem erdosTuranFreqFinset_zero_left (N : ℕ) :
    erdosTuranFreqFinset 0 N = ∅ := by
  ext h
  simp [mem_erdosTuranFreqFinset, Subsingleton.elim h 0]

/-- Dimensional constant $C_{\mathrm{ETK}}(d) = (d + 1) 2^d$ in the Erdős–Turán–Koksma
inequality. -/
noncomputable def erdosTuranConst (d : ℕ) : ℝ :=
  ((d + 1 : ℕ) : ℝ) * (2 : ℝ) ^ d

theorem erdosTuranConst_def (d : ℕ) :
    erdosTuranConst d = ((d + 1 : ℕ) : ℝ) * (2 : ℝ) ^ d := rfl

/-- Strict positivity of `erdosTuranConst d` for all $d \in \mathbb{N}$. -/
theorem erdosTuranConst_pos (d : ℕ) : 0 < erdosTuranConst d := by
  rw [erdosTuranConst_def]; positivity

@[simp, grind =] theorem erdosTuranConst_zero : erdosTuranConst 0 = 1 := by
  simp [erdosTuranConst_def]

@[simp, grind =] theorem erdosTuranConst_one : erdosTuranConst 1 = 4 := by
  norm_num [erdosTuranConst_def]

/-! ### 2. Tensor-Product Vaaler Majorants and Erdős–Turán–Koksma Inequality -/

private lemma eval_distInt_eq_of_even_intCast {f : ℝ → ℝ} (heven : ∀ x, f (-x) = f x)
    (hper : ∀ x (m : ℤ), f (x + m) = f x) (y : ℝ) : f (Real.distInt y) = f y := by
  rw [Real.distInt_def]
  rcases le_or_gt 0 (y - round y) with h | h
  · rw [abs_of_nonneg h,
      show y - (round y : ℝ) = y + ((-round y : ℤ) : ℝ) by push_cast; ring, hper]
  · rw [abs_of_neg h, heven,
      show y - (round y : ℝ) = y + ((-round y : ℤ) : ℝ) by push_cast; ring, hper]

private lemma abs_indicator_Ico_fract_sub_vaaler_le (N : ℕ) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (u : ℝ) :
    |(Set.Ico (0 : ℝ) t).indicator (1 : ℝ → ℝ) (Int.fract u) -
        (t - CircleMethod.vaalerSawtoothDiff N (t / 2) (u - t / 2))| ≤
      CircleMethod.vaalerErrorSum N (t / 2) (u - t / 2) := by
  let δ : ℝ := t / 2
  let y : ℝ := u - t / 2
  have hδ₀ : 0 ≤ δ := by dsimp [δ]; linarith
  have hδ₁ : δ ≤ 1 / 2 := by dsimp [δ]; linarith
  have ht_eq : t = 2 * δ := by dsimp [δ]; ring
  change |(Set.Ico (0 : ℝ) t).indicator (1 : ℝ → ℝ) (Int.fract u) -
      (t - CircleMethod.vaalerSawtoothDiff N δ y)| ≤ CircleMethod.vaalerErrorSum N δ y
  by_cases hmem : Int.fract u ∈ Set.Ico (0 : ℝ) t
  · have hdist_le : Real.distInt y ≤ δ := by
      have hshift : Real.distInt y = Real.distInt (Int.fract u - t / 2) := by
        rw [show y = (Int.fract u - t / 2) + (⌊u⌋ : ℤ) by
          dsimp [y]; linarith [Int.fract_add_floor u], Real.distInt_add_intCast]
      rw [hshift]
      refine (Real.distInt_le_abs_sub_int _ 0).trans ?_
      rw [Int.cast_zero, sub_zero, abs_le]
      exact ⟨by dsimp [δ]; linarith [hmem.1], by dsimp [δ]; linarith [hmem.2]⟩
    have hind := CircleMethod.abs_indicator_distInt_sub_vaaler_le N hδ₀ hδ₁ y
    simp only [hdist_le, ↓reduceIte, ← ht_eq] at hind
    rwa [Set.indicator_of_mem hmem, Pi.one_apply]
  · rw [Set.indicator_of_notMem hmem]
    have hnot_lt : ¬ (Real.distInt y < δ) := fun hlt ↦ by
      have hIoo : Int.fract u ∈ Set.Ioo (0 : ℝ) t :=
        (Real.fract_mem_Ioo_iff_distInt_lt (le_rfl : (0 : ℝ) ≤ 0) ht₁ u).mpr
          (by simpa [y, δ] using hlt)
      exact hmem ⟨hIoo.1.le, hIoo.2⟩
    rcases lt_or_eq_of_le (not_lt.mp hnot_lt) with hgt | heq
    · have hind := CircleMethod.abs_indicator_distInt_sub_vaaler_le N hδ₀ hδ₁ y
      simp only [not_le.mpr hgt, ↓reduceIte, ← ht_eq] at hind
      exact hind
    · rw [← eval_distInt_eq_of_even_intCast (CircleMethod.vaalerSawtoothDiff_neg_right N δ)
            (CircleMethod.vaalerSawtoothDiff_add_intCast_right N δ) y,
          ← eval_distInt_eq_of_even_intCast (CircleMethod.vaalerErrorSum_neg_right N δ)
            (CircleMethod.vaalerErrorSum_add_intCast_right N δ) y, ← heq]
      rcases eq_or_lt_of_le ht₀ with rfl | ht_pos
      · have hδ0 : δ = 0 := by dsimp [δ]; ring
        rw [hδ0, CircleMethod.vaalerSawtoothDiff_zero_mid, sub_self, sub_zero, abs_zero]
        exact CircleMethod.vaalerErrorSum_nonneg N 0 0
      rcases eq_or_lt_of_le ht₁ with rfl | ht_lt
      · exfalso
        exact hmem ⟨Int.fract_nonneg u, Int.fract_lt_one u⟩
      · have hvaal := CircleMethod.abs_vaalerSawtooth_sub_periodicBernoulli_le N t
        rw [Asymptotics.periodicBernoulli_one_eq,
          Int.fract_eq_self.mpr ⟨ht_pos.le, ht_lt⟩] at hvaal
        have hdiff : CircleMethod.vaalerSawtoothDiff N δ δ = CircleMethod.vaalerSawtooth N t := by
          rw [CircleMethod.vaalerSawtoothDiff_def, sub_self, CircleMethod.vaalerSawtooth_zero_right,
            show -δ - δ = -t by dsimp [δ]; ring, CircleMethod.vaalerSawtooth_neg]; ring
        have herr : CircleMethod.vaalerErrorSum N δ δ = 1 / 2 + CircleMethod.vaalerError N t := by
          rw [CircleMethod.vaalerErrorSum_def, sub_self, CircleMethod.vaalerError_zero_right,
            show -δ - δ = -t by dsimp [δ]; ring, CircleMethod.vaalerError_neg]
        have hhalf : |(-1 / 2 : ℝ)| = 1 / 2 := by norm_num
        rw [hdiff, herr, show (0 : ℝ) - (t - CircleMethod.vaalerSawtooth N t) =
          (CircleMethod.vaalerSawtooth N t - (t - 1 / 2)) + (-1 / 2) by ring]
        calc |(CircleMethod.vaalerSawtooth N t - (t - 1 / 2)) + (-1 / 2)|
            ≤ |CircleMethod.vaalerSawtooth N t - (t - 1 / 2)| + |(-1 / 2 : ℝ)| := abs_add_le _ _
          _ ≤ CircleMethod.vaalerError N t + 1 / 2 := by rw [hhalf]; linarith
          _ = 1 / 2 + CircleMethod.vaalerError N t := add_comm _ _

private lemma stdExp_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    CircleMethod.stdExp (∑ i ∈ s, f i) = ∏ i ∈ s, CircleMethod.stdExp (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, CircleMethod.stdExp_add, ih]

private lemma prod_add_const_sub_prod_le :
    ∀ (s : ℕ) (a : Fin s → ℝ) {ε : ℝ},
      (∀ i, 0 ≤ a i) → (∀ i, a i ≤ 1) → 0 ≤ ε → ε ≤ 1 →
      (∏ i : Fin s, (a i + ε)) - (∏ i : Fin s, a i) ≤ ((2 : ℝ) ^ s - 1) * ε
  | 0, _, _, _, _, _, _ => by simp
  | s + 1, a, ε, ha0, ha1, hε0, hε1 => by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    set P₁ := ∏ i : Fin s, (a i.succ + ε)
    set P₀ := ∏ i : Fin s, a i.succ
    have hP₀_le_P₁ : P₀ ≤ P₁ :=
      Finset.prod_le_prod₀ (fun i _ ↦ ha0 i.succ) (fun i _ ↦ by linarith)
    have hP₁_le : P₁ ≤ (2 : ℝ) ^ s := by
      calc P₁ ≤ ∏ _i : Fin s, (2 : ℝ) :=
            Finset.prod_le_prod₀ (fun i _ ↦ add_nonneg (ha0 i.succ) hε0)
              (fun i _ ↦ by linarith [ha1 i.succ])
        _ = (2 : ℝ) ^ s := by simp
    have hih := prod_add_const_sub_prod_le s (fun i ↦ a i.succ)
      (fun i ↦ ha0 i.succ) (fun i ↦ ha1 i.succ) hε0 hε1
    have h00 := ha0 0
    have h01 := ha1 0
    rw [pow_succ]
    nlinarith

private lemma one_sub_prod_eq_sum_filter_lt :
    ∀ (d : ℕ) (x : Fin d → ℝ),
      1 - ∏ i : Fin d, x i =
        ∑ k : Fin d, (∏ i ∈ Finset.univ.filter (· < k), x i) * (1 - x k)
  | 0, _ => by simp
  | d + 1, x => by
    rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
    have hcast (k : Fin d) :
        (Finset.univ : Finset (Fin (d + 1))).filter (· < k.castSucc) =
          (Finset.univ.filter (· < k)).map Fin.castSuccEmb := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.castSuccEmb_apply]
      refine ⟨fun hi ↦ ?_, ?_⟩
      · have hlt : i.val < d := lt_trans hi k.isLt
        exact ⟨⟨i.val, hlt⟩, hi, rfl⟩
      · rintro ⟨j, hjk, rfl⟩
        exact Fin.castSucc_lt_castSucc_iff.mpr hjk
    have hlast :
        (Finset.univ : Finset (Fin (d + 1))).filter (· < Fin.last d) =
          (Finset.univ : Finset (Fin d)).map Fin.castSuccEmb := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.castSuccEmb_apply]
      refine ⟨fun hi ↦ ⟨⟨i.val, hi⟩, rfl⟩, ?_⟩
      rintro ⟨j, rfl⟩
      exact Fin.castSucc_lt_last j
    have hsum :
        ∑ k : Fin d,
          (∏ i ∈ (Finset.univ : Finset (Fin (d + 1))).filter (· < k.castSucc), x i) *
            (1 - x k.castSucc) =
        1 - ∏ j : Fin d, x j.castSucc := by
      rw [show (∑ k : Fin d,
            (∏ i ∈ (Finset.univ : Finset (Fin (d + 1))).filter (· < k.castSucc), x i) *
              (1 - x k.castSucc)) =
          ∑ k : Fin d,
            (∏ j ∈ (Finset.univ : Finset (Fin d)).filter (· < k), x j.castSucc) *
              (1 - x k.castSucc) from
        Finset.sum_congr rfl fun k _ ↦ by
          rw [hcast k, Finset.prod_map]
          simp only [Fin.castSuccEmb_apply]]
      exact (one_sub_prod_eq_sum_filter_lt d (fun j : Fin d ↦ x j.castSucc)).symm
    rw [hsum, hlast, Finset.prod_map]
    simp only [Fin.castSuccEmb_apply]
    ring

private lemma prod_ite_lt_eq {d : ℕ} (k : Fin d) (f g : Fin d → ℝ) :
    (∏ i : Fin d, if i < k then f i else if i = k then g i else 1) =
      (∏ i ∈ Finset.univ.filter (· < k), f i) * g k := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  simp only [lt_irrefl, ↓reduceIte]
  have herase :
      ∏ i ∈ Finset.univ.erase k, (if i < k then f i else if i = k then g i else 1) =
        ∏ i ∈ (Finset.univ.erase k).filter (· < k), f i := by
    rw [show (∏ i ∈ Finset.univ.erase k,
          (if i < k then f i else if i = k then g i else 1)) =
        ∏ i ∈ Finset.univ.erase k, (if i < k then f i else 1) from
      Finset.prod_congr rfl fun i hi ↦ by simp only [Finset.ne_of_mem_erase hi, ↓reduceIte]]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
  have hfilt : (Finset.univ.erase k).filter (· < k) = Finset.univ.filter (· < k) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and,
      and_iff_right_iff_imp]
    exact ne_of_lt
  rw [herase, hfilt, mul_comm]

private noncomputable def vaalerPlusCoeff (N : ℕ) (t : ℝ) (h : ℤ) : ℂ :=
  if h = 0 then ((t + 1 / ((N : ℝ) + 1) : ℝ) : ℂ)
  else (CircleMethod.vaalerErrorSumCoeff N (t / 2) h -
    CircleMethod.vaalerDiffCoeff N (t / 2) h) * CircleMethod.stdExp (-((h : ℝ) * (t / 2)))

private noncomputable def vaalerMinusCoeff (N : ℕ) (t : ℝ) (h : ℤ) : ℂ :=
  if h = 0 then (((1 - t) + 1 / ((N : ℝ) + 1) : ℝ) : ℂ)
  else (CircleMethod.vaalerErrorSumCoeff N (t / 2) h +
    CircleMethod.vaalerDiffCoeff N (t / 2) h) * CircleMethod.stdExp (-((h : ℝ) * (t / 2)))

private lemma vaalerPlus_eq_sum_stdExp (N : ℕ) (t u : ℝ) :
    ((t - CircleMethod.vaalerSawtoothDiff N (t / 2) (u - t / 2) +
        CircleMethod.vaalerErrorSum N (t / 2) (u - t / 2) : ℝ) : ℂ) =
      ∑ h ∈ Finset.Icc (-(N : ℤ)) N, vaalerPlusCoeff N t h * CircleMethod.stdExp ((h : ℝ) * u) := by
  have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(N : ℤ)) N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [← Finset.add_sum_erase (Finset.Icc (-(N : ℤ)) N) _ h0_mem]
  simp only [vaalerPlusCoeff, ↓reduceIte, Int.cast_zero, zero_mul, CircleMethod.stdExp_zero,
    mul_one, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_natCast, CircleMethod.vaalerSawtoothDiff_eq_sum_stdExp,
    CircleMethod.vaalerErrorSum_eq_inv_add_sum_stdExp]
  have hsum :
      ∑ h ∈ (Finset.Icc (-(N : ℤ)) N).erase 0,
        (if h = 0 then (t : ℂ) + 1 / ((N : ℂ) + 1)
         else (CircleMethod.vaalerErrorSumCoeff N (t / 2) h -
           CircleMethod.vaalerDiffCoeff N (t / 2) h) *
             CircleMethod.stdExp (-((h : ℝ) * (t / 2)))) *
          CircleMethod.stdExp ((h : ℝ) * u) =
      (∑ h ∈ (Finset.Icc (-(N : ℤ)) N).erase 0,
          CircleMethod.vaalerErrorSumCoeff N (t / 2) h *
            CircleMethod.stdExp ((h : ℝ) * (u - t / 2))) -
        ∑ h ∈ (Finset.Icc (-(N : ℤ)) N).erase 0,
          CircleMethod.vaalerDiffCoeff N (t / 2) h *
            CircleMethod.stdExp ((h : ℝ) * (u - t / 2)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun h hh ↦ ?_
    simp only [Finset.ne_of_mem_erase hh, ↓reduceIte]
    rw [mul_assoc, ← CircleMethod.stdExp_add,
      show -((h : ℝ) * (t / 2)) + (h : ℝ) * u = (h : ℝ) * (u - t / 2) by ring]
    ring
  rw [hsum]; ring

private lemma vaalerMinus_eq_sum_stdExp (N : ℕ) (t u : ℝ) :
    (((1 - (t - CircleMethod.vaalerSawtoothDiff N (t / 2) (u - t / 2)) +
        CircleMethod.vaalerErrorSum N (t / 2) (u - t / 2)) : ℝ) : ℂ) =
      ∑ h ∈ Finset.Icc (-(N : ℤ)) N,
        vaalerMinusCoeff N t h * CircleMethod.stdExp ((h : ℝ) * u) := by
  have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(N : ℤ)) N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [← Finset.add_sum_erase (Finset.Icc (-(N : ℤ)) N) _ h0_mem]
  simp only [vaalerMinusCoeff, ↓reduceIte, Int.cast_zero, zero_mul, CircleMethod.stdExp_zero,
    mul_one, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_natCast, CircleMethod.vaalerSawtoothDiff_eq_sum_stdExp,
    CircleMethod.vaalerErrorSum_eq_inv_add_sum_stdExp]
  have hsum :
      ∑ h ∈ (Finset.Icc (-(N : ℤ)) N).erase 0,
        (if h = 0 then 1 - (t : ℂ) + 1 / ((N : ℂ) + 1)
         else (CircleMethod.vaalerErrorSumCoeff N (t / 2) h +
           CircleMethod.vaalerDiffCoeff N (t / 2) h) *
             CircleMethod.stdExp (-((h : ℝ) * (t / 2)))) *
          CircleMethod.stdExp ((h : ℝ) * u) =
      (∑ h ∈ (Finset.Icc (-(N : ℤ)) N).erase 0,
          CircleMethod.vaalerErrorSumCoeff N (t / 2) h *
            CircleMethod.stdExp ((h : ℝ) * (u - t / 2))) +
        ∑ h ∈ (Finset.Icc (-(N : ℤ)) N).erase 0,
          CircleMethod.vaalerDiffCoeff N (t / 2) h *
            CircleMethod.stdExp ((h : ℝ) * (u - t / 2)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun h hh ↦ ?_
    simp only [Finset.ne_of_mem_erase hh, ↓reduceIte]
    rw [mul_assoc, ← CircleMethod.stdExp_add,
      show -((h : ℝ) * (t / 2)) + (h : ℝ) * u = (h : ℝ) * (u - t / 2) by ring]
    ring
  rw [hsum]; ring

private lemma norm_vaalerPlusMinus_nonzero_le {N : ℕ} {t : ℝ} (ht₀ : 0 ≤ t)
    {h : ℤ} (hh_mem : h ∈ Finset.Icc (-(N : ℤ)) N) (hh : h ≠ 0) :
    ‖CircleMethod.vaalerErrorSumCoeff N (t / 2) h‖ +
      ‖CircleMethod.vaalerDiffCoeff N (t / 2) h‖ ≤
      (3 / 2 : ℝ) / max (1 : ℝ) |(h : ℝ)| := by
  have hh_le_N : |(h : ℝ)| ≤ (N : ℝ) := by
    rw [Finset.mem_Icc, ← abs_le] at hh_mem
    exact_mod_cast hh_mem
  have hh1 : (1 : ℝ) ≤ |(h : ℝ)| := by exact_mod_cast Int.one_le_abs hh
  have hpos : 0 < |(h : ℝ)| := lt_of_lt_of_le zero_lt_one hh1
  have hmax : max (1 : ℝ) |(h : ℝ)| = |(h : ℝ)| := max_eq_right hh1
  have herr := (CircleMethod.norm_vaalerErrorSumCoeff_le N (t / 2) h).trans
    (one_div_le_one_div_of_le hpos (by linarith))
  have hdiff : ‖CircleMethod.vaalerDiffCoeff N (t / 2) h‖ ≤ (1 / 2 : ℝ) * (1 / |(h : ℝ)|) := by
    refine (CircleMethod.norm_vaalerDiffCoeff_le N (by positivity) hh).trans
      ((min_le_right _ _).trans ?_)
    rw [one_div_mul_one_div, one_div_le_one_div (mul_pos Real.pi_pos hpos) (by positivity)]
    nlinarith [Real.two_le_pi]
  rw [hmax]
  linarith [show 1 / |(h : ℝ)| + (1 / 2 : ℝ) * (1 / |(h : ℝ)|) = (3 / 2 : ℝ) / |(h : ℝ)| by ring]

private lemma norm_vaalerPlusCoeff_le {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    {h : ℤ} (hh_mem : h ∈ Finset.Icc (-(N : ℤ)) N) :
    ‖vaalerPlusCoeff N t h‖ ≤ (3 / 2 : ℝ) / max (1 : ℝ) |(h : ℝ)| := by
  by_cases hh : h = 0
  · subst hh
    simp only [vaalerPlusCoeff, ↓reduceIte, Int.cast_zero, abs_zero,
      max_eq_left (zero_le_one : (0 : ℝ) ≤ 1), div_one, Complex.norm_real, Real.norm_eq_abs]
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hinv : 1 / ((N : ℝ) + 1) ≤ 1 / 2 :=
      one_div_le_one_div_of_le two_pos (by linarith)
    rw [abs_of_nonneg (by positivity)]
    linarith
  · simp only [vaalerPlusCoeff, hh, ↓reduceIte, norm_mul, CircleMethod.norm_stdExp, mul_one]
    exact (norm_sub_le _ _).trans (norm_vaalerPlusMinus_nonzero_le ht₀ hh_mem hh)

private lemma norm_vaalerMinusCoeff_le {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    {h : ℤ} (hh_mem : h ∈ Finset.Icc (-(N : ℤ)) N) :
    ‖vaalerMinusCoeff N t h‖ ≤ (3 / 2 : ℝ) / max (1 : ℝ) |(h : ℝ)| := by
  by_cases hh : h = 0
  · subst hh
    simp only [vaalerMinusCoeff, ↓reduceIte, Int.cast_zero, abs_zero,
      max_eq_left (zero_le_one : (0 : ℝ) ≤ 1), div_one, Complex.norm_real, Real.norm_eq_abs]
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hinv : 1 / ((N : ℝ) + 1) ≤ 1 / 2 :=
      one_div_le_one_div_of_le two_pos (by linarith)
    rw [abs_of_nonneg (add_nonneg (sub_nonneg.mpr ht₁) (by positivity))]
    linarith
  · simp only [vaalerMinusCoeff, hh, ↓reduceIte, norm_mul, CircleMethod.norm_stdExp, mul_one]
    exact (norm_add_le _ _).trans (norm_vaalerPlusMinus_nonzero_le ht₀ hh_mem hh)

private lemma tensor_fourier_upper_bound {d m N : ℕ} (hN : 1 ≤ N)
    (z : Fin m → Fin d → ℝ) (v : Fin d → ℝ → ℝ) (a b : Fin d → ℝ) (c : Fin d → ℤ → ℂ)
    (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1)
    (hab : ∀ i, a i ≤ b i) (hba : ∀ i, b i ≤ a i + 1 / ((N : ℝ) + 1))
    (hc0 : ∀ i, c i 0 = (b i : ℂ))
    (hfour : ∀ i u, (v i u : ℂ) =
      ∑ h ∈ Finset.Icc (-(N : ℤ)) N, c i h * CircleMethod.stdExp ((h : ℝ) * u))
    (hcoeff : ∀ i, ∀ h ∈ Finset.Icc (-(N : ℤ)) N,
      ‖c i h‖ ≤ (3 / 2 : ℝ) / max (1 : ℝ) |(h : ℝ)|) :
    (∑ j : Fin m, ∏ i : Fin d, v i (z j i)) - (m : ℝ) * (∏ i : Fin d, a i) ≤
      (2 : ℝ) ^ d * ((m : ℝ) / (N : ℝ) +
        ∑ h ∈ erdosTuranFreqFinset d N,
          (1 / (erdosTuranWeight h : ℝ)) *
            ‖∑ j : Fin m, CircleMethod.stdExp (∑ i : Fin d, (h i : ℝ) * z j i)‖) := by
  let B : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(N : ℤ)) N
  have h0_mem : (0 : Fin d → ℤ) ∈ B :=
    Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_Icc.mpr ⟨by simp, by simp⟩
  have hB_erase : B.erase 0 = erdosTuranFreqFinset d N := rfl
  let E : ℝ := (∑ j : Fin m, ∏ i : Fin d, v i (z j i)) - (m : ℝ) * (∏ i : Fin d, a i)
  have hprod_j (j : Fin m) :
      ((∏ i : Fin d, v i (z j i) : ℝ) : ℂ) =
        ∑ h ∈ B, (∏ i : Fin d, c i (h i)) *
          CircleMethod.stdExp (∑ i : Fin d, (h i : ℝ) * z j i) := by
    rw [Complex.ofReal_prod]
    simp_rw [hfour]
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [Finset.prod_mul_distrib, stdExp_sum]
  have hE_complex : (E : ℂ) =
      (((m : ℝ) * ((∏ i : Fin d, b i) - (∏ i : Fin d, a i)) : ℝ) : ℂ) +
        ∑ h ∈ erdosTuranFreqFinset d N,
          (∏ i : Fin d, c i (h i)) *
            ∑ j : Fin m, CircleMethod.stdExp (∑ i : Fin d, (h i : ℝ) * z j i) := by
    dsimp only [E]
    rw [Complex.ofReal_sub, Complex.ofReal_sum]
    simp_rw [hprod_j]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.add_sum_erase B _ h0_mem, hB_erase]
    have h0_term :
        (∏ i : Fin d, c i ((0 : Fin d → ℤ) i)) *
          (∑ j : Fin m, CircleMethod.stdExp (∑ i : Fin d, (((0 : Fin d → ℤ) i : ℤ) : ℝ) * z j i)) =
        (m : ℂ) * ∏ i : Fin d, (b i : ℂ) := by
      simp only [Pi.zero_apply, hc0, Int.cast_zero, zero_mul, Finset.sum_const_zero,
        CircleMethod.stdExp_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      ring
    rw [h0_term]
    push_cast
    ring
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have h0_bound :
      ‖(((m : ℝ) * ((∏ i : Fin d, b i) - (∏ i : Fin d, a i)) : ℝ) : ℂ)‖ ≤
        (2 : ℝ) ^ d * ((m : ℝ) / (N : ℝ)) := by
    have hsub_nn : 0 ≤ (∏ i : Fin d, b i) - (∏ i : Fin d, a i) :=
      sub_nonneg.mpr (Finset.prod_le_prod₀ (fun i _ ↦ ha0 i) (fun i _ ↦ hab i))
    rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg m) hsub_nn)]
    have hb_le : ∏ i : Fin d, b i ≤ ∏ i : Fin d, (a i + 1 / ((N : ℝ) + 1)) :=
      Finset.prod_le_prod₀ (fun i _ ↦ (ha0 i).trans (hab i)) (fun i _ ↦ hba i)
    have hε1 : 1 / ((N : ℝ) + 1) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith)
    have hpert := (sub_le_sub_right hb_le _).trans
      (prod_add_const_sub_prod_le d a ha0 ha1 (by positivity) hε1)
    have hpert' : (∏ i : Fin d, b i) - (∏ i : Fin d, a i) ≤ (2 : ℝ) ^ d * (1 / (N : ℝ)) := by
      refine hpert.trans ?_
      have h1 : ((2 : ℝ) ^ d - 1) * (1 / ((N : ℝ) + 1)) ≤ (2 : ℝ) ^ d * (1 / ((N : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h2 : (2 : ℝ) ^ d * (1 / ((N : ℝ) + 1)) ≤ (2 : ℝ) ^ d * (1 / (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hNpos (by linarith)) (by positivity)
      exact h1.trans h2
    exact (mul_le_mul_of_nonneg_left hpert' (Nat.cast_nonneg m)).trans_eq (by ring)
  have hfreq_bound :
      ‖∑ h ∈ erdosTuranFreqFinset d N,
          (∏ i : Fin d, c i (h i)) *
            ∑ j : Fin m, CircleMethod.stdExp (∑ i : Fin d, (h i : ℝ) * z j i)‖ ≤
        (2 : ℝ) ^ d * ∑ h ∈ erdosTuranFreqFinset d N,
          (1 / (erdosTuranWeight h : ℝ)) *
            ‖∑ j : Fin m, CircleMethod.stdExp (∑ i : Fin d, (h i : ℝ) * z j i)‖ := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun h hh ↦ ?_
    have hhB : ∀ i : Fin d, h i ∈ Finset.Icc (-(N : ℤ)) N := fun i ↦
      Finset.mem_Icc.mpr (abs_le.mp ((mem_erdosTuranFreqFinset.mp hh).2 i))
    rw [norm_mul, norm_prod, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc ∏ i : Fin d, ‖c i (h i)‖
        ≤ ∏ i : Fin d, ((2 : ℝ) / max (1 : ℝ) |(h i : ℝ)|) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
          exact (hcoeff i (h i) (hhB i)).trans
            (div_le_div_of_nonneg_right (by norm_num)
              (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).le)
      _ = (2 : ℝ) ^ d * (1 / (erdosTuranWeight h : ℝ)) := by
          rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← cast_erdosTuranWeight_eq_prod_max, div_eq_mul_one_div]
  calc E ≤ |E| := le_abs_self E
    _ = ‖(E : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
    _ ≤ (2 : ℝ) ^ d * ((m : ℝ) / (N : ℝ)) +
          (2 : ℝ) ^ d * ∑ h ∈ erdosTuranFreqFinset d N,
            (1 / (erdosTuranWeight h : ℝ)) *
              ‖∑ j : Fin m, CircleMethod.stdExp (∑ i : Fin d, (h i : ℝ) * z j i)‖ := by
        rw [hE_complex]
        exact (norm_add_le _ _).trans (add_le_add h0_bound hfreq_bound)
    _ = _ := by rw [← mul_add]

/-- **Unnormalized Multidimensional Erdős–Turán–Koksma Inequality (Star Discrepancy)**:
for every $d, m \in \mathbb{N}$, $N \ge 1$, and $z : \mathrm{Fin}\,m \to \mathrm{Fin}\,d \to
\mathbb{R}$, the unnormalized $L_\infty$ star discrepancy of the fractional-part configuration
$P_{j, i} = \{z_{j, i}\}$ satisfies
$D_m^*(P) \le (d + 1) 2^d \bigl(m / N + \sum_{\mathbf{h} \in \Lambda_d(N)} R(\mathbf{h})^{-1}
|\sum_{j} e(\mathbf{h} \cdot \mathbf{z}_j)|\bigr)$. -/
theorem linfStarDiscrepancy_fract_le_erdos_turan_koksma {d m N : ℕ} (hN : 1 ≤ N)
    (z : Fin m → Fin d → ℝ) :
    linfStarDiscrepancy (fun j : Fin m ↦ fun i : Fin d ↦ Int.fract (z j i)) ≤
      erdosTuranConst d * ((m : ℝ) / (N : ℝ) +
        ∑ h ∈ erdosTuranFreqFinset d N,
          (1 / (erdosTuranWeight h : ℝ)) *
            ‖∑ j : Fin m, CircleMethod.stdExp (∑ i : Fin d, (h i : ℝ) * z j i)‖) := by
  let P : Fin m → Fin d → ℝ := fun j i ↦ Int.fract (z j i)
  set R : ℝ := (m : ℝ) / (N : ℝ) +
    ∑ h ∈ erdosTuranFreqFinset d N,
      (1 / (erdosTuranWeight h : ℝ)) *
        ‖∑ j : Fin m, CircleMethod.stdExp (∑ i : Fin d, (h i : ℝ) * z j i)‖
  have hR_nn : 0 ≤ R := add_nonneg (by positivity)
    (Finset.sum_nonneg fun h _ ↦ mul_nonneg (by positivity) (norm_nonneg _))
  rw [linfStarDiscrepancy_def]
  refine csSup_le ⟨|localDiscrepancy P (axisBox 0 0)|, 0, ⟨le_rfl, fun _ ↦ zero_le_one⟩, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  have ht0 (i : Fin d) : 0 ≤ t i := ht.1 i
  have ht1 (i : Fin d) : t i ≤ 1 := ht.2 i
  let w (i : Fin d) (u : ℝ) : ℝ := (Set.Ico (0 : ℝ) (t i)).indicator (1 : ℝ → ℝ) (Int.fract u)
  let f (i : Fin d) (u : ℝ) : ℝ :=
    t i - CircleMethod.vaalerSawtoothDiff N (t i / 2) (u - t i / 2)
  let g (i : Fin d) (u : ℝ) : ℝ := CircleMethod.vaalerErrorSum N (t i / 2) (u - t i / 2)
  let uPlus (i : Fin d) (u : ℝ) : ℝ := f i u + g i u
  let uMinus (i : Fin d) (u : ℝ) : ℝ := 1 - f i u + g i u
  have hw0 (i : Fin d) (u : ℝ) : 0 ≤ w i u := by
    dsimp only [w]; by_cases h : Int.fract u ∈ Set.Ico (0 : ℝ) (t i) <;> simp [h]
  have hw1 (i : Fin d) (u : ℝ) : w i u ≤ 1 := by
    dsimp only [w]; by_cases h : Int.fract u ∈ Set.Ico (0 : ℝ) (t i) <;> simp [h]
  have hvaal (i : Fin d) (u : ℝ) : |w i u - f i u| ≤ g i u :=
    abs_indicator_Ico_fract_sub_vaaler_le N (ht0 i) (ht1 i) u
  have hw_le_plus (i : Fin d) (u : ℝ) : w i u ≤ uPlus i u := by
    have h := (abs_le.mp (hvaal i u)).2; dsimp only [uPlus]; linarith
  have h1sub_le_minus (i : Fin d) (u : ℝ) : 1 - w i u ≤ uMinus i u := by
    have h := (abs_le.mp (hvaal i u)).1; dsimp only [uMinus]; linarith
  have hloc_eq : localDiscrepancy P (axisBox 0 t) =
      (∑ j : Fin m, ∏ i : Fin d, w i (z j i)) - (m : ℝ) * (∏ i : Fin d, t i) := by
    rw [localDiscrepancy_def, cast_pointCount_eq_sum_indicator, volume_real_axisBox_zero ht0]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : P j ∈ axisBox 0 t
    · rw [Set.indicator_of_mem hj, Pi.one_apply]
      refine (Finset.prod_eq_one fun i _ ↦ ?_).symm
      have hji : Int.fract (z j i) ∈ Set.Ico (0 : ℝ) (t i) := by
        simpa [P, Pi.zero_apply] using mem_axisBox.mp hj i
      dsimp only [w]
      rw [Set.indicator_of_mem hji, Pi.one_apply]
    · rw [Set.indicator_of_notMem hj]
      obtain ⟨i₀, hi₀⟩ : ∃ i, Int.fract (z j i) ∉ Set.Ico (0 : ℝ) (t i) := by
        simpa [mem_axisBox, P, Pi.zero_apply] using hj
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀)
        (Set.indicator_of_notMem hi₀ (1 : ℝ → ℝ))).symm
  have hupper : localDiscrepancy P (axisBox 0 t) ≤ erdosTuranConst d * R := by
    have hle1 : localDiscrepancy P (axisBox 0 t) ≤
        (∑ j : Fin m, ∏ i : Fin d, uPlus i (z j i)) - (m : ℝ) * (∏ i : Fin d, t i) := by
      rw [hloc_eq]
      refine sub_le_sub_right (Finset.sum_le_sum fun j _ ↦ ?_) _
      exact Finset.prod_le_prod₀ (fun i _ ↦ hw0 i (z j i)) (fun i _ ↦ hw_le_plus i (z j i))
    have hle2 : (∑ j : Fin m, ∏ i : Fin d, uPlus i (z j i)) - (m : ℝ) * (∏ i : Fin d, t i) ≤
        (2 : ℝ) ^ d * R :=
      tensor_fourier_upper_bound hN z uPlus t (fun i ↦ t i + 1 / ((N : ℝ) + 1))
        (fun i ↦ vaalerPlusCoeff N (t i)) ht0 ht1
        (fun _ ↦ le_add_of_nonneg_right (by positivity)) (fun _ ↦ le_rfl)
        (fun i ↦ by simp [vaalerPlusCoeff])
        (fun i u ↦ vaalerPlus_eq_sum_stdExp N (t i) u)
        (fun i h hh ↦ norm_vaalerPlusCoeff_le hN (ht0 i) (ht1 i) hh)
    refine (hle1.trans hle2).trans ?_
    rw [erdosTuranConst_def]
    have hd1 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos d
    nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ d * R by positivity]
  have hlower : -localDiscrepancy P (axisBox 0 t) ≤ erdosTuranConst d * R := by
    have hneg_eq : -localDiscrepancy P (axisBox 0 t) =
        (∑ j : Fin m, (1 - ∏ i : Fin d, w i (z j i))) -
          (m : ℝ) * (1 - ∏ i : Fin d, t i) := by
      rw [hloc_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      ring
    have hpw (j : Fin m) : 1 - ∏ i : Fin d, w i (z j i) ≤
        ∑ k : Fin d, (∏ i ∈ Finset.univ.filter (· < k), uPlus i (z j i)) * uMinus k (z j k) := by
      rw [one_sub_prod_eq_sum_filter_lt d (fun i ↦ w i (z j i))]
      refine Finset.sum_le_sum fun k _ ↦ mul_le_mul
        (Finset.prod_le_prod₀ (fun i _ ↦ hw0 i (z j i)) (fun i _ ↦ hw_le_plus i (z j i)))
        (h1sub_le_minus k (z j k))
        (sub_nonneg.mpr (hw1 k (z j k)))
        (Finset.prod_nonneg fun i _ ↦ (hw0 i (z j i)).trans (hw_le_plus i (z j i)))
    have hdecomp : -localDiscrepancy P (axisBox 0 t) ≤
        ∑ k : Fin d,
          ((∑ j : Fin m,
              (∏ i ∈ Finset.univ.filter (· < k), uPlus i (z j i)) * uMinus k (z j k)) -
            (m : ℝ) * ((∏ i ∈ Finset.univ.filter (· < k), t i) * (1 - t k))) := by
      rw [hneg_eq]
      refine (sub_le_sub_right (Finset.sum_le_sum fun j _ ↦ hpw j) _).trans_eq ?_
      rw [Finset.sum_comm, one_sub_prod_eq_sum_filter_lt d t, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
    have hk_bound (k : Fin d) :
        (∑ j : Fin m,
            (∏ i ∈ Finset.univ.filter (· < k), uPlus i (z j i)) * uMinus k (z j k)) -
          (m : ℝ) * ((∏ i ∈ Finset.univ.filter (· < k), t i) * (1 - t k)) ≤
        (2 : ℝ) ^ d * R := by
      let vk (i : Fin d) (u : ℝ) : ℝ :=
        if i < k then uPlus i u else if i = k then uMinus k u else 1
      let ak (i : Fin d) : ℝ :=
        if i < k then t i else if i = k then 1 - t k else 1
      let bk (i : Fin d) : ℝ :=
        if i < k then t i + 1 / ((N : ℝ) + 1)
        else if i = k then (1 - t k) + 1 / ((N : ℝ) + 1) else 1
      let ck (i : Fin d) (h : ℤ) : ℂ :=
        if i < k then vaalerPlusCoeff N (t i) h
        else if i = k then vaalerMinusCoeff N (t k) h
        else if h = 0 then 1 else 0
      have hvk_eq (j : Fin m) :
          (∏ i : Fin d, vk i (z j i)) =
            (∏ i ∈ Finset.univ.filter (· < k), uPlus i (z j i)) * uMinus k (z j k) := by
        dsimp only [vk]
        exact prod_ite_lt_eq k (fun i ↦ uPlus i (z j i)) (fun i ↦ uMinus k (z j i))
      have hak_eq :
          (∏ i : Fin d, ak i) =
            (∏ i ∈ Finset.univ.filter (· < k), t i) * (1 - t k) := by
        dsimp only [ak]
        exact prod_ite_lt_eq k t (fun _ ↦ 1 - t k)
      rw [← hak_eq]
      simp_rw [← hvk_eq]
      refine tensor_fourier_upper_bound hN z vk ak bk ck
        (fun i ↦ by
          dsimp only [ak]
          split_ifs with h1 h2
          · exact ht0 i
          · exact sub_nonneg.mpr (ht1 k)
          · exact zero_le_one)
        (fun i ↦ by
          dsimp only [ak]
          split_ifs with h1 h2
          · exact ht1 i
          · linarith [ht0 k]
          · exact le_rfl)
        (fun i ↦ by
          dsimp only [ak, bk]
          split_ifs <;> linarith [show (0 : ℝ) ≤ 1 / ((N : ℝ) + 1) by positivity])
        (fun i ↦ by
          dsimp only [ak, bk]
          split_ifs <;> linarith [show (0 : ℝ) ≤ 1 / ((N : ℝ) + 1) by positivity])
        (fun i ↦ by
          dsimp only [bk, ck]
          by_cases h1 : i < k
          · simp [h1, vaalerPlusCoeff]
          · by_cases h2 : i = k
            · subst h2; simp [vaalerMinusCoeff]
            · simp [h1, h2])
        (fun i u ↦ by
          dsimp only [vk, ck]
          by_cases h1 : i < k
          · simp only [h1, ↓reduceIte]
            exact vaalerPlus_eq_sum_stdExp N (t i) u
          · by_cases h2 : i = k
            · subst h2
              simp only [lt_irrefl, ↓reduceIte]
              exact vaalerMinus_eq_sum_stdExp N (t i) u
            · simp only [h1, h2, ↓reduceIte]
              have h0 : (0 : ℤ) ∈ Finset.Icc (-(N : ℤ)) N :=
                Finset.mem_Icc.mpr ⟨by omega, by omega⟩
              rw [← Finset.add_sum_erase (Finset.Icc (-(N : ℤ)) N) _ h0,
                Finset.sum_eq_zero fun h hh ↦ by
                  simp only [Finset.ne_of_mem_erase hh, ↓reduceIte, zero_mul]]
              simp)
        (fun i h hh ↦ by
          dsimp only [ck]
          by_cases h1 : i < k
          · simp only [h1, ↓reduceIte]
            exact norm_vaalerPlusCoeff_le hN (ht0 i) (ht1 i) hh
          · by_cases h2 : i = k
            · subst h2
              simp only [lt_irrefl, ↓reduceIte]
              exact norm_vaalerMinusCoeff_le hN (ht0 i) (ht1 i) hh
            · by_cases hh0 : h = 0
              · subst hh0
                simp only [h1, h2, ↓reduceIte, norm_one, Int.cast_zero, abs_zero,
                  max_eq_left (zero_le_one : (0 : ℝ) ≤ 1), div_one]
                norm_num
              · simp only [h1, h2, hh0, ↓reduceIte, norm_zero]
                exact div_nonneg (by norm_num)
                  (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).le)
    refine (hdecomp.trans (Finset.sum_le_sum fun k _ ↦ hk_bound k)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, erdosTuranConst_def]
    have hd1 : (d : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ d
    nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ d * R by positivity]
  exact abs_le.mpr ⟨by linarith, hupper⟩

private lemma fract_sub_mem_Ico_iff_fract_mem_periodicIco {x y : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) (hy : y ∈ Set.Ico (0 : ℝ) 1) (u : ℝ) :
    Int.fract (u - x) ∈ Set.Ico (0 : ℝ) (if x < y then y - x else 1 - (x - y)) ↔
      Int.fract u ∈ periodicIco x y := by
  obtain ⟨hx0, hx1⟩ := hx
  obtain ⟨hy0, hy1⟩ := hy
  set p : ℝ := Int.fract u
  have hp0 : 0 ≤ p := Int.fract_nonneg u
  have hp1 : p < 1 := Int.fract_lt_one u
  have hfr : Int.fract (u - x) = Int.fract (p - x) := by
    rw [show u - x = (p - x) + (⌊u⌋ : ℤ) by linarith [Int.fract_add_floor u],
      Int.fract_add_intCast]
  rw [hfr]
  by_cases hxp : x ≤ p
  · have hpx : Int.fract (p - x) = p - x :=
      Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    rw [hpx, periodicIco_def]
    split_ifs with hxy
    · simp only [Set.mem_Ico]
      exact ⟨fun h ↦ ⟨hxp, by linarith [h.2]⟩, fun h ↦ ⟨by linarith, by linarith [h.2]⟩⟩
    · simp only [Set.mem_Ico, Set.mem_union]
      exact ⟨fun _ ↦ Or.inl ⟨hxp, hp1⟩,
        fun _ ↦ ⟨by linarith, by linarith⟩⟩
  · push Not at hxp
    have hpx : Int.fract (p - x) = p - x + 1 := by
      rw [← Int.fract_add_one]
      exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    rw [hpx, periodicIco_def]
    split_ifs with hxy
    · simp only [Set.mem_Ico]
      exact ⟨fun h ↦ False.elim (by linarith [h.2]),
        fun h ↦ False.elim (by linarith [h.1])⟩
    · simp only [Set.mem_Ico, Set.mem_union]
      exact ⟨fun h ↦ Or.inr ⟨hp0, by linarith [h.2]⟩,
        fun h ↦ h.elim (fun h1 ↦ False.elim (by linarith [h1.1]))
          (fun h2 ↦ ⟨by linarith, by linarith [h2.2]⟩)⟩

/-- **Unnormalized Multidimensional Erdős–Turán–Koksma Inequality (Periodic Discrepancy)**:
by torus shift invariance of exponential-sum moduli, the periodic $L_\infty$ discrepancy
$D_m^{\mathrm{per}}(\{\mathcal{Z}\})$ obeys the exact same bound with constant
`erdosTuranConst d`. -/
theorem linfPeriodicDiscrepancy_fract_le_erdos_turan_koksma {d m N : ℕ} (hN : 1 ≤ N)
    (z : Fin m → Fin d → ℝ) :
    linfPeriodicDiscrepancy (fun j : Fin m ↦ fun i : Fin d ↦ Int.fract (z j i)) ≤
      erdosTuranConst d * ((m : ℝ) / (N : ℝ) +
        ∑ h ∈ erdosTuranFreqFinset d N,
          (1 / (erdosTuranWeight h : ℝ)) *
            ‖∑ j : Fin m, CircleMethod.stdExp (∑ i : Fin d, (h i : ℝ) * z j i)‖) := by
  let P : Fin m → Fin d → ℝ := fun j i ↦ Int.fract (z j i)
  rw [linfPeriodicDiscrepancy_def]
  refine csSup_le ⟨|localDiscrepancy P (periodicBox 0 0)|, 0, zero_mem_unitCube d, 0,
    zero_mem_unitCube d, rfl⟩ ?_
  rintro _ ⟨x, hx, y, hy, rfl⟩
  let z' : Fin m → Fin d → ℝ := fun j i ↦ z j i - x i
  let P' : Fin m → Fin d → ℝ := fun j i ↦ Int.fract (z' j i)
  let t : Fin d → ℝ := fun i ↦ if x i < y i then y i - x i else 1 - (x i - y i)
  have ht_mem : t ∈ Set.Icc (0 : Fin d → ℝ) 1 := by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · have hxi := mem_unitCube.mp hx i
      have hyi := mem_unitCube.mp hy i
      simp only [Pi.zero_apply, t]
      split_ifs <;> linarith [hxi.1, hxi.2, hyi.1, hyi.2]
    · have hxi := mem_unitCube.mp hx i
      have hyi := mem_unitCube.mp hy i
      simp only [Pi.one_apply, t]
      split_ifs <;> linarith [hxi.1, hxi.2, hyi.1, hyi.2]
  have hcnt : pointCount P (periodicBox x y) = pointCount P' (axisBox 0 t) := by
    apply Nat.cast_injective (R := ℝ)
    rw [cast_pointCount_eq_sum_indicator, cast_pointCount_eq_sum_indicator]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hiff : P' j ∈ axisBox 0 t ↔ P j ∈ periodicBox x y := by
      simp only [mem_axisBox, mem_periodicBox, Pi.zero_apply, P', P, z', t]
      exact forall_congr' fun i ↦
        fract_sub_mem_Ico_iff_fract_mem_periodicIco
          (mem_unitCube.mp hx i) (mem_unitCube.mp hy i) (z j i)
    by_cases hj : P j ∈ periodicBox x y
    · rw [Set.indicator_of_mem hj, Set.indicator_of_mem (hiff.mpr hj), Pi.one_apply, Pi.one_apply]
    · rw [Set.indicator_of_notMem hj, Set.indicator_of_notMem (hiff.not.mpr hj)]
  have hvol : volume.real (periodicBox x y) = volume.real (axisBox 0 t) := by
    rw [volume_real_periodicBox hx hy, volume_real_axisBox_zero fun i ↦ ht_mem.1 i]
  have hloc : localDiscrepancy P (periodicBox x y) = localDiscrepancy P' (axisBox 0 t) := by
    rw [localDiscrepancy_def, localDiscrepancy_def, hcnt, hvol]
  have hnorm_shift (h : Fin d → ℤ) :
      ‖∑ j : Fin m, CircleMethod.stdExp (∑ i : Fin d, (h i : ℝ) * z' j i)‖ =
        ‖∑ j : Fin m, CircleMethod.stdExp (∑ i : Fin d, (h i : ℝ) * z j i)‖ := by
    have hfac :
        (∑ j : Fin m, CircleMethod.stdExp (∑ i : Fin d, (h i : ℝ) * z' j i)) =
          CircleMethod.stdExp (-∑ i : Fin d, (h i : ℝ) * x i) *
            ∑ j : Fin m, CircleMethod.stdExp (∑ i : Fin d, (h i : ℝ) * z j i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← CircleMethod.stdExp_add]
      congr 1
      dsimp only [z']
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      ring
    rw [hfac, norm_mul, CircleMethod.norm_stdExp, one_mul]
  rw [hloc]
  refine (abs_localDiscrepancy_le_linfStarDiscrepancy P' ht_mem).trans ?_
  simpa only [P', hnorm_shift] using linfStarDiscrepancy_fract_le_erdos_turan_koksma hN z'

/-- **Unnormalized Multidimensional Erdős–Turán–Koksma Inequality (Extreme Discrepancy)**:
for every $d, m \in \mathbb{N}$, $N \ge 1$, and $z : \mathrm{Fin}\,m \to \mathrm{Fin}\,d \to
\mathbb{R}$, the extreme discrepancy $D_m(\{\mathcal{Z}\})$ obeys the Erdős–Turán–Koksma bound
with the same constant `erdosTuranConst d`. -/
theorem linfExtremeDiscrepancy_fract_le_erdos_turan_koksma {d m N : ℕ} (hN : 1 ≤ N)
    (z : Fin m → Fin d → ℝ) :
    linfExtremeDiscrepancy (fun j : Fin m ↦ fun i : Fin d ↦ Int.fract (z j i)) ≤
      erdosTuranConst d * ((m : ℝ) / (N : ℝ) +
        ∑ h ∈ erdosTuranFreqFinset d N,
          (1 / (erdosTuranWeight h : ℝ)) *
            ‖∑ j : Fin m, CircleMethod.stdExp (∑ i : Fin d, (h i : ℝ) * z j i)‖) :=
  (linfExtremeDiscrepancy_le_linfPeriodicDiscrepancy _).trans
    (linfPeriodicDiscrepancy_fract_le_erdos_turan_koksma hN z)

private lemma sum_fin_eq_sum_Icc_succ {M : Type*} [AddCommMonoid M] (m : ℕ) (f : ℕ → M) :
    (∑ k : Fin m, f (k.val + 1)) = ∑ j ∈ Finset.Icc 1 m, f j := by
  refine Finset.sum_bij (fun (k : Fin m) _ ↦ k.val + 1)
    (fun k _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by omega))
    (fun j hj ↦ ?_)
    (fun _ _ ↦ rfl)
  rw [Finset.mem_Icc] at hj
  exact ⟨⟨j - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩

/-- **Normalized Multidimensional Erdős–Turán–Koksma Inequality (Periodic Sequence Discrepancy)**:
for $m \ge 1$, $N \ge 1$, and any sequence $z : \mathbb{N} \to \mathrm{Fin}\,d \to \mathbb{R}$. -/
theorem seqPeriodicDiscrepancy_fract_le_erdos_turan_koksma {d m N : ℕ}
    (hm : 1 ≤ m) (hN : 1 ≤ N) (z : ℕ → Fin d → ℝ) :
    seqPeriodicDiscrepancy (fun j i ↦ Int.fract (z j i)) m ≤
      erdosTuranConst d * (1 / (N : ℝ) +
        ∑ h ∈ erdosTuranFreqFinset d N,
          (1 / (erdosTuranWeight h : ℝ)) *
            ‖(1 / (m : ℝ) : ℂ) *
              ∑ j ∈ Finset.Icc 1 m,
                CircleMethod.stdExp (∑ i : Fin d, (h i : ℝ) * z j i)‖) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rw [seqPeriodicDiscrepancy_def]
  have hunnorm := linfPeriodicDiscrepancy_fract_le_erdos_turan_koksma hN
    (fun k : Fin m ↦ z (k.val + 1))
  have hdiv := div_le_div_of_nonneg_right hunnorm hm_pos.le
  refine hdiv.trans_eq ?_
  rw [mul_div_assoc, add_div, div_right_comm, div_self hm_pos.ne', Finset.sum_div]
  congr 2
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [sum_fin_eq_sum_Icc_succ m (fun n ↦ CircleMethod.stdExp (∑ i : Fin d, (h i : ℝ) * z n i)),
    norm_mul, Complex.norm_div, norm_one, Complex.norm_real,
    Real.norm_of_nonneg hm_pos.le]
  ring

/-- **Normalized Multidimensional Erdős–Turán–Koksma Inequality (Extreme Sequence Discrepancy)**:
for $m \ge 1$, $N \ge 1$, and any sequence $z : \mathbb{N} \to \mathrm{Fin}\,d \to \mathbb{R}$. -/
theorem seqExtremeDiscrepancy_fract_le_erdos_turan_koksma {d m N : ℕ}
    (hm : 1 ≤ m) (hN : 1 ≤ N) (z : ℕ → Fin d → ℝ) :
    seqExtremeDiscrepancy (fun j i ↦ Int.fract (z j i)) m ≤
      erdosTuranConst d * (1 / (N : ℝ) +
        ∑ h ∈ erdosTuranFreqFinset d N,
          (1 / (erdosTuranWeight h : ℝ)) *
            ‖(1 / (m : ℝ) : ℂ) *
              ∑ j ∈ Finset.Icc 1 m,
                CircleMethod.stdExp (∑ i : Fin d, (h i : ℝ) * z j i)‖) :=
  (seqExtremeDiscrepancy_le_periodic _ m).trans
    (seqPeriodicDiscrepancy_fract_le_erdos_turan_koksma hm hN z)

/-- **Normalized Multidimensional Erdős–Turán–Koksma Inequality (Star Sequence Discrepancy)**:
for $m \ge 1$, $N \ge 1$, and any sequence $z : \mathbb{N} \to \mathrm{Fin}\,d \to \mathbb{R}$. -/
theorem seqStarDiscrepancy_fract_le_erdos_turan_koksma {d m N : ℕ}
    (hm : 1 ≤ m) (hN : 1 ≤ N) (z : ℕ → Fin d → ℝ) :
    seqStarDiscrepancy (fun j i ↦ Int.fract (z j i)) m ≤
      erdosTuranConst d * (1 / (N : ℝ) +
        ∑ h ∈ erdosTuranFreqFinset d N,
          (1 / (erdosTuranWeight h : ℝ)) *
            ‖(1 / (m : ℝ) : ℂ) *
              ∑ j ∈ Finset.Icc 1 m,
                CircleMethod.stdExp (∑ i : Fin d, (h i : ℝ) * z j i)‖) :=
  (seqStarDiscrepancy_le_extreme _ m).trans
    (seqExtremeDiscrepancy_fract_le_erdos_turan_koksma hm hN z)

/-! ### 3. Box-Hitting Corollaries, Multidimensional Weyl Sufficiency, and Witnesses -/

/-- Quantitative box-hitting principle for arbitrary sequences: if $m \ge 1$, $x, y \in [0, 1]^d$
satisfy $x_i \le y_i$ for all $i$, and `seqExtremeDiscrepancy ω m` is strictly smaller than the box
volume $\prod_{i=1}^d (y_i - x_i)$, then some term $\omega_j$ ($1 \le j \le m$) lies in
`axisBox x y`. -/
theorem exists_mem_Icc_mem_axisBox_of_seqExtremeDiscrepancy_lt {d m : ℕ} (hm : 1 ≤ m)
    (ω : ℕ → Fin d → ℝ) {x y : Fin d → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hxy : ∀ i, x i ≤ y i) (hy : ∀ i, y i ≤ 1)
    (hlt : seqExtremeDiscrepancy ω m < ∏ i : Fin d, (y i - x i)) :
    ∃ j ∈ Finset.Icc 1 m, ω j ∈ axisBox x y := by
  classical
  by_contra h
  push Not at h
  have hx_mem : x ∈ Set.Icc (0 : Fin d → ℝ) 1 := ⟨hx, fun i ↦ (hxy i).trans (hy i)⟩
  have hy_mem : y ∈ Set.Icc (0 : Fin d → ℝ) 1 := ⟨fun i ↦ (hx i).trans (hxy i), hy⟩
  have hfilt : ((Finset.Icc 1 m).filter fun j ↦ ω j ∈ axisBox x y) = ∅ :=
    Finset.filter_eq_empty_iff.mpr h
  have hle := abs_div_card_filter_axisBox_sub_volume_le_seqExtremeDiscrepancy ω hm hx_mem hy_mem hxy
  rw [hfilt, Finset.card_empty, Nat.cast_zero, zero_div, zero_sub, abs_neg,
    volume_real_axisBox hxy,
    abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (hxy i))] at hle
  exact not_lt_of_ge hle hlt

/-- Quantitative box-hitting principle for fractional-part sequences from
`seqExtremeDiscrepancy`. -/
theorem exists_mem_Icc_fract_mem_axisBox_of_seqExtremeDiscrepancy_lt {d m : ℕ} (hm : 1 ≤ m)
    (z : ℕ → Fin d → ℝ) {x y : Fin d → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hxy : ∀ i, x i ≤ y i) (hy : ∀ i, y i ≤ 1)
    (hlt : seqExtremeDiscrepancy (fun j i ↦ Int.fract (z j i)) m < ∏ i : Fin d, (y i - x i)) :
    ∃ j ∈ Finset.Icc 1 m, (fun i ↦ Int.fract (z j i)) ∈ axisBox x y :=
  exists_mem_Icc_mem_axisBox_of_seqExtremeDiscrepancy_lt hm (fun j i ↦ Int.fract (z j i))
    hx hxy hy hlt

/-- Direct Erdős–Turán–Koksma box-hitting corollary: if the normalized Erdős–Turán–Koksma upper
bound for $m \ge 1$ and $N \ge 1$ is strictly smaller than $\prod_{i=1}^d (y_i - x_i)$, then some
$j \in \{1, \dots, m\}$ satisfies $\{z_j\} \in [x, y)$. -/
theorem exists_mem_Icc_fract_mem_axisBox_of_erdos_turan_koksma_lt {d m N : ℕ}
    (hm : 1 ≤ m) (hN : 1 ≤ N) (z : ℕ → Fin d → ℝ) {x y : Fin d → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hxy : ∀ i, x i ≤ y i) (hy : ∀ i, y i ≤ 1)
    (hlt : erdosTuranConst d * (1 / (N : ℝ) +
        ∑ h ∈ erdosTuranFreqFinset d N,
          (1 / (erdosTuranWeight h : ℝ)) *
            ‖(1 / (m : ℝ) : ℂ) *
              ∑ j ∈ Finset.Icc 1 m,
                CircleMethod.stdExp (∑ i : Fin d, (h i : ℝ) * z j i)‖) <
      ∏ i : Fin d, (y i - x i)) :
    ∃ j ∈ Finset.Icc 1 m, (fun i ↦ Int.fract (z j i)) ∈ axisBox x y :=
  exists_mem_Icc_fract_mem_axisBox_of_seqExtremeDiscrepancy_lt hm z hx hxy hy
    ((seqExtremeDiscrepancy_fract_le_erdos_turan_koksma hm hN z).trans_lt hlt)

/-- Quantitative periodic-box hitting principle for fractional-part sequences from
`seqPeriodicDiscrepancy`. -/
theorem exists_mem_Icc_fract_mem_periodicBox_of_seqPeriodicDiscrepancy_lt {d m : ℕ} (hm : 1 ≤ m)
    (z : ℕ → Fin d → ℝ) {x y : Fin d → ℝ} (hx : x ∈ unitCube d) (hy : y ∈ unitCube d)
    (hlt : seqPeriodicDiscrepancy (fun j i ↦ Int.fract (z j i)) m <
      volume.real (periodicBox x y)) :
    ∃ j ∈ Finset.Icc 1 m, (fun i ↦ Int.fract (z j i)) ∈ periodicBox x y := by
  classical
  by_contra h
  push Not at h
  let ω : ℕ → Fin d → ℝ := fun j i ↦ Int.fract (z j i)
  have hfilt : ((Finset.Icc 1 m).filter fun j ↦ ω j ∈ periodicBox x y) = ∅ :=
    Finset.filter_eq_empty_iff.mpr h
  have hle := abs_div_card_filter_periodicBox_sub_volume_le_seqPeriodicDiscrepancy ω hm hx hy
  rw [hfilt, Finset.card_empty, Nat.cast_zero, zero_div, zero_sub, abs_neg,
    abs_of_nonneg measureReal_nonneg] at hle
  exact not_lt_of_ge hle hlt

/-- **Multidimensional Weyl Sufficiency Criterion**: if for every nonzero integer frequency vector
$\mathbf{h} \in \mathbb{Z}^d \setminus \{0\}$, the normalized Weyl exponential sums
$m^{-1} \sum_{j=1}^m e(\mathbf{h} \cdot \mathbf{z}_j)$ converge to $0$ as $m \to \infty$, then the
fractional-part sequence $j \mapsto \{z_j\}$ is uniformly distributed in $[0, 1]^d$. -/
theorem isUniformlyDistributedCube_fract_of_tendsto_stdExp {d : ℕ} (z : ℕ → Fin d → ℝ)
    (hw : ∀ h : Fin d → ℤ, h ≠ 0 →
      Filter.Tendsto
        (fun m : ℕ ↦ (1 / (m : ℝ) : ℂ) *
          ∑ j ∈ Finset.Icc 1 m, CircleMethod.stdExp (∑ i : Fin d, (h i : ℝ) * z j i))
        Filter.atTop (nhds 0)) :
    IsUniformlyDistributedCube (fun j i ↦ Int.fract (z j i)) := by
  let ω : ℕ → Fin d → ℝ := fun j i ↦ Int.fract (z j i)
  rw [isUniformlyDistributedCube_iff_tendsto_seqExtremeDiscrepancy, Metric.tendsto_atTop]
  intro ε hε
  have hC : 0 < erdosTuranConst d := erdosTuranConst_pos d
  let δ : ℝ := ε / (2 * erdosTuranConst d)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (1 / δ)
  have hN1 : 1 ≤ N := by
    by_contra h0
    obtain rfl : N = 0 := by omega
    linarith [show (0 : ℝ) < 1 / δ by positivity]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hinvN : 1 / (N : ℝ) < δ :=
    (div_lt_iff₀ hNpos).mpr ((div_lt_iff₀ hδ).mp hN_gt |>.trans_eq (mul_comm _ _))
  have hsum_tendsto :
      Filter.Tendsto
        (fun m : ℕ ↦ ∑ h ∈ erdosTuranFreqFinset d N,
          (1 / (erdosTuranWeight h : ℝ)) *
            ‖(1 / (m : ℝ) : ℂ) *
              ∑ j ∈ Finset.Icc 1 m, CircleMethod.stdExp (∑ i : Fin d, (h i : ℝ) * z j i)‖)
        Filter.atTop (nhds 0) := by
    rw [show (0 : ℝ) = ∑ _h ∈ erdosTuranFreqFinset d N, (0 : ℝ) by simp]
    refine tendsto_finsetSum (erdosTuranFreqFinset d N) fun h hh ↦ ?_
    have hne : h ≠ 0 := (mem_erdosTuranFreqFinset.mp hh).1
    simpa using ((hw h hne).norm).const_mul (1 / (erdosTuranWeight h : ℝ))
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hsum_tendsto δ hδ
  refine ⟨max M₀ 1, fun m hm ↦ ?_⟩
  have hm1 : 1 ≤ m := (le_max_right M₀ 1).trans hm
  have hm_sum := hM₀ m ((le_max_left M₀ 1).trans hm)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (norm_nonneg _))] at hm_sum
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (seqExtremeDiscrepancy_nonneg ω m)]
  calc seqExtremeDiscrepancy ω m
      ≤ erdosTuranConst d * (1 / (N : ℝ) +
          ∑ h ∈ erdosTuranFreqFinset d N,
            (1 / (erdosTuranWeight h : ℝ)) *
              ‖(1 / (m : ℝ) : ℂ) *
                ∑ j ∈ Finset.Icc 1 m, CircleMethod.stdExp (∑ i : Fin d, (h i : ℝ) * z j i)‖) :=
        seqExtremeDiscrepancy_fract_le_erdos_turan_koksma hm1 hN1 z
    _ < erdosTuranConst d * (δ + δ) :=
        mul_lt_mul_of_pos_left (add_lt_add hinvN hm_sum) hC
    _ = ε := by
        dsimp only [δ]
        field_simp [hC.ne']
        ring

/-- Sharpness witness: for the constant zero sequence in dimension $d = 1$ and every prefix length
$m \ge 1$, the normalized star discrepancy equals $1$. -/
theorem seqStarDiscrepancy_const_zero_finOne {m : ℕ} (hm : 1 ≤ m) :
    seqStarDiscrepancy (fun _ (_ : Fin 1) ↦ (0 : ℝ)) m = 1 := by
  classical
  let ω : ℕ → Fin 1 → ℝ := fun _ _ ↦ 0
  refine le_antisymm (seqStarDiscrepancy_le_one ω m) ?_
  by_contra hlt
  push Not at hlt
  let ε : ℝ := (1 - seqStarDiscrepancy ω m) / 2
  have hε0 : 0 < ε := by dsimp [ε]; linarith
  have hε1 : ε ≤ 1 := by
    have hnn := seqStarDiscrepancy_nonneg ω m
    dsimp [ε]; linarith
  let t : Fin 1 → ℝ := fun _ ↦ ε
  have ht : t ∈ Set.Icc (0 : Fin 1 → ℝ) 1 := ⟨fun _ ↦ hε0.le, fun _ ↦ hε1⟩
  have hle := abs_div_card_filter_axisBox_zero_sub_volume_le_seqStarDiscrepancy ω hm ht
  have hmem (j : ℕ) : ω j ∈ axisBox 0 t :=
    mem_axisBox.mpr fun _ ↦ ⟨le_rfl, hε0⟩
  have hcard : ((Finset.Icc 1 m).filter fun j ↦ ω j ∈ axisBox 0 t).card = m := by
    rw [Finset.filter_true_of_mem fun j _ ↦ hmem j, Nat.card_Icc]; omega
  have hvol : volume.real (axisBox 0 t) = ε := by
    rw [volume_real_axisBox_zero fun _ ↦ hε0.le]; simp
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  rw [hcard, div_self hm_ne, hvol, abs_of_nonneg (by linarith)] at hle
  dsimp [ε] at hle
  linarith

/-- Sharpness witness: for the constant zero sequence in dimension $d = 1$ and every $m \ge 1$,
`seqExtremeDiscrepancy` equals $1$. -/
theorem seqExtremeDiscrepancy_const_zero_finOne {m : ℕ} (hm : 1 ≤ m) :
    seqExtremeDiscrepancy (fun _ (_ : Fin 1) ↦ (0 : ℝ)) m = 1 :=
  le_antisymm (seqExtremeDiscrepancy_le_one _ m)
    ((seqStarDiscrepancy_const_zero_finOne hm).symm.trans_le (seqStarDiscrepancy_le_extreme _ m))

/-- Sharpness witness: for the constant zero sequence in dimension $d = 1$ and every $m \ge 1$,
`seqPeriodicDiscrepancy` equals $1$. -/
theorem seqPeriodicDiscrepancy_const_zero_finOne {m : ℕ} (hm : 1 ≤ m) :
    seqPeriodicDiscrepancy (fun _ (_ : Fin 1) ↦ (0 : ℝ)) m = 1 :=
  le_antisymm (seqPeriodicDiscrepancy_le_one _ m)
    ((seqExtremeDiscrepancy_const_zero_finOne hm).symm.trans_le
      (seqExtremeDiscrepancy_le_periodic _ m))

/-- Necessity of the exponential-sum term in Erdős–Turán–Koksma: at $d = 1, m = 1$, for every
cutoff $N \ge 5$, dropping the exponential-sum contribution strictly violates the discrepancy
inequality for $z \equiv 0$ since `erdosTuranConst 1 * (1 / N) = 4 / N < 1`. -/
theorem not_seqExtremeDiscrepancy_const_zero_le_const_div {N : ℕ} (hN : 5 ≤ N) :
    ¬ (seqExtremeDiscrepancy (fun _ (_ : Fin 1) ↦ Int.fract (0 : ℝ)) 1 ≤
        erdosTuranConst 1 * (1 / (N : ℝ))) := by
  rw [Int.fract_zero, seqExtremeDiscrepancy_const_zero_finOne le_rfl, erdosTuranConst_one]
  have hN5 : (5 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlt : (4 : ℝ) * (1 / (N : ℝ)) < 1 := by
    rw [mul_one_div, div_lt_one (by positivity)]
    linarith
  exact not_le_of_gt hlt

private lemma not_dvd_of_mem_erdosTuranFreqFinset_one_pred {p : ℕ} {h : Fin 1 → ℤ}
    (hh : h ∈ erdosTuranFreqFinset 1 (p - 1)) : ¬ ((p : ℤ) ∣ h 0) := by
  obtain ⟨hne, habs⟩ := mem_erdosTuranFreqFinset.mp hh
  have ha_ne : h 0 ≠ 0 :=
    fun h0 ↦ hne (funext fun i ↦ by rw [Subsingleton.elim i 0, h0, Pi.zero_apply])
  have ha_abs : (h 0).natAbs ≤ p - 1 := by
    have h1 : ((h 0).natAbs : ℤ) ≤ ((p - 1 : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs]; exact habs 0
    exact_mod_cast h1
  exact fun hdvd ↦ by
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr ha_ne) (Int.natAbs_dvd_natAbs.mpr hdvd)
    omega

/-- Positive 1D benchmark: for every $p \ge 2$, the uniform $p$-grid sequence $z_j = (j / p)$ has
vanishing exponential sums for $1 \le |h| \le p - 1$, so Erdős–Turán–Koksma at $N = p - 1$ bounds
its normalized periodic discrepancy by `erdosTuranConst 1 / (p - 1) = 4 / (p - 1)`. -/
theorem seqPeriodicDiscrepancy_fract_div_natCast_le {p : ℕ} (hp : 2 ≤ p) :
    seqPeriodicDiscrepancy (fun j (_ : Fin 1) ↦ Int.fract ((j : ℝ) / (p : ℝ))) p ≤
      erdosTuranConst 1 / ((p - 1 : ℕ) : ℝ) := by
  have hp1 : 1 ≤ p := by omega
  have hetk := seqPeriodicDiscrepancy_fract_le_erdos_turan_koksma hp1 (by omega : 1 ≤ p - 1)
    (fun j (_ : Fin 1) ↦ (j : ℝ) / (p : ℝ))
  have hsum_zero :
      ∑ h ∈ erdosTuranFreqFinset 1 (p - 1),
        (1 / (erdosTuranWeight h : ℝ)) *
          ‖(1 / (p : ℝ) : ℂ) *
            ∑ j ∈ Finset.Icc 1 p,
              CircleMethod.stdExp (∑ i : Fin 1, (h i : ℝ) * ((j : ℝ) / (p : ℝ)))‖ = 0 := by
    refine Finset.sum_eq_zero fun h hh ↦ ?_
    have hexp :
        (∑ j ∈ Finset.Icc 1 p,
            CircleMethod.stdExp (∑ i : Fin 1, (h i : ℝ) * ((j : ℝ) / (p : ℝ)))) = 0 := by
      rw [show (∑ j ∈ Finset.Icc 1 p,
            CircleMethod.stdExp (∑ i : Fin 1, (h i : ℝ) * ((j : ℝ) / (p : ℝ)))) =
          ∑ j ∈ Finset.Icc 1 p, CircleMethod.stdExp (((j : ℝ) * (h 0 : ℝ)) / (p : ℝ)) from
        Finset.sum_congr rfl fun j _ ↦ congrArg CircleMethod.stdExp (by simp; ring)]
      simp only [CircleMethod.sum_Icc_stdExp_int_mul_div,
        not_dvd_of_mem_erdosTuranFreqFinset_one_pred hh, ↓reduceIte]
    rw [hexp, mul_zero, norm_zero, mul_zero]
  rw [hsum_zero, add_zero, mul_one_div] at hetk
  exact hetk

/-- Positive 1D benchmark for extreme discrepancy of the uniform $p$-grid ($p \ge 2$). -/
theorem seqExtremeDiscrepancy_fract_div_natCast_le {p : ℕ} (hp : 2 ≤ p) :
    seqExtremeDiscrepancy (fun j (_ : Fin 1) ↦ Int.fract ((j : ℝ) / (p : ℝ))) p ≤
      erdosTuranConst 1 / ((p - 1 : ℕ) : ℝ) :=
  (seqExtremeDiscrepancy_le_periodic _ p).trans (seqPeriodicDiscrepancy_fract_div_natCast_le hp)

/-- Positive 1D `Fin p` configuration benchmark: for $p \ge 2$, the $p$-point grid
$z_j = (j / p)_{j \in \mathrm{Fin}\,p}$ has normalized periodic $L_\infty$ discrepancy at most
`erdosTuranConst 1 / (p - 1)`. -/
theorem linfPeriodicDiscrepancy_fin_div_natCast_le {p : ℕ} (hp : 2 ≤ p) :
    linfPeriodicDiscrepancy
        (fun (j : Fin p) (_ : Fin 1) ↦ Int.fract ((j.val : ℝ) / (p : ℝ))) / (p : ℝ) ≤
      erdosTuranConst 1 / ((p - 1 : ℕ) : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hetk := linfPeriodicDiscrepancy_fract_le_erdos_turan_koksma (N := p - 1) (by omega)
    (fun (j : Fin p) (_ : Fin 1) ↦ (j.val : ℝ) / (p : ℝ))
  have hsum_zero :
      ∑ h ∈ erdosTuranFreqFinset 1 (p - 1),
        (1 / (erdosTuranWeight h : ℝ)) *
          ‖∑ j : Fin p,
            CircleMethod.stdExp (∑ i : Fin 1, (h i : ℝ) * ((j.val : ℝ) / (p : ℝ)))‖ = 0 := by
    refine Finset.sum_eq_zero fun h hh ↦ ?_
    have hexp :
        (∑ j : Fin p,
            CircleMethod.stdExp (∑ i : Fin 1, (h i : ℝ) * ((j.val : ℝ) / (p : ℝ)))) = 0 := by
      rw [Fin.sum_univ_eq_sum_range
        (fun j : ℕ ↦ CircleMethod.stdExp (∑ i : Fin 1, (h i : ℝ) * ((j : ℝ) / (p : ℝ)))),
        show (∑ j ∈ Finset.range p,
            CircleMethod.stdExp (∑ i : Fin 1, (h i : ℝ) * ((j : ℝ) / (p : ℝ)))) =
          ∑ j ∈ Finset.range p, CircleMethod.stdExp (((j : ℝ) * (h 0 : ℝ)) / (p : ℝ)) from
        Finset.sum_congr rfl fun j _ ↦ congrArg CircleMethod.stdExp (by simp; ring)]
      simp only [CircleMethod.sum_range_stdExp_int_mul_div,
        not_dvd_of_mem_erdosTuranFreqFinset_one_pred hh, ↓reduceIte]
    rw [hexp, norm_zero, mul_zero]
  rw [hsum_zero, add_zero] at hetk
  exact (div_le_div_of_nonneg_right hetk hp_pos.le).trans_eq
    (by field_simp [hp_pos.ne'])

private lemma two_mul_abs_korobov_dot_le :
    ∀ (d N : ℕ) (h : Fin d → ℤ),
      (∀ i : Fin d, |h i| ≤ (N : ℤ)) →
      2 * |∑ i : Fin d, h i * ((2 * N + 1 : ℕ) : ℤ) ^ i.val| ≤
        ((2 * N + 1 : ℕ) : ℤ) ^ d - 1
  | 0, _, _, _ => by simp
  | d + 1, N, h, hh => by
    let B : ℤ := ((2 * N + 1 : ℕ) : ℤ)
    have hB_pos : 0 ≤ B := by dsimp [B]; positivity
    have hsplit : (∑ i : Fin (d + 1), h i * B ^ i.val) =
        h 0 + B * ∑ i : Fin d, h i.succ * B ^ i.val := by
      rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.val_succ, pow_succ']; ring
    have hih := two_mul_abs_korobov_dot_le d N (fun i ↦ h i.succ) (fun i ↦ hh i.succ)
    have htri : |h 0 + B * ∑ i : Fin d, h i.succ * B ^ i.val| ≤
        |h 0| + B * |∑ i : Fin d, h i.succ * B ^ i.val| :=
      (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_nonneg hB_pos])
    have hh0 : 2 * |h 0| ≤ B - 1 := by
      have := hh 0
      dsimp [B]; omega
    change 2 * |∑ i : Fin (d + 1), h i * B ^ i.val| ≤ B ^ (d + 1) - 1
    rw [hsplit, pow_succ']
    change 2 * |∑ i : Fin d, h i.succ * B ^ i.val| ≤ B ^ d - 1 at hih
    nlinarith

private lemma korobov_dot_ne_zero :
    ∀ (d N : ℕ) (h : Fin d → ℤ),
      h ≠ 0 → (∀ i : Fin d, |h i| ≤ (N : ℤ)) →
      ∑ i : Fin d, h i * ((2 * N + 1 : ℕ) : ℤ) ^ i.val ≠ 0
  | 0, _, h, hne, _ => (hne (Subsingleton.elim h 0)).elim
  | d + 1, N, h, hne, hh => by
    let B : ℤ := ((2 * N + 1 : ℕ) : ℤ)
    let A' : ℤ := ∑ i : Fin d, h i.succ * B ^ i.val
    have hsplit : (∑ i : Fin (d + 1), h i * B ^ i.val) = h 0 + B * A' := by
      rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.val_succ, pow_succ']; ring
    change ∑ i : Fin (d + 1), h i * B ^ i.val ≠ 0
    rw [hsplit]
    by_cases htail : (fun i : Fin d ↦ h i.succ) = 0
    · have hA'0 : A' = 0 := Finset.sum_eq_zero fun i _ ↦ by
        have hi : h i.succ = 0 := congrFun htail i
        rw [hi, zero_mul]
      rw [hA'0, mul_zero, add_zero]
      intro hh0
      apply hne
      ext i
      refine Fin.cases hh0 (fun j ↦ congrFun htail j) i
    · have hA'_ne : A' ≠ 0 := korobov_dot_ne_zero d N (fun i ↦ h i.succ) htail (fun i ↦ hh i.succ)
      have hA'_abs : 1 ≤ |A'| := Int.one_le_abs hA'_ne
      have hB_pos : 0 < B := by dsimp [B]; positivity
      have hBA' : B ≤ |B * A'| := by
        rw [abs_mul, abs_of_pos hB_pos]
        exact le_mul_of_one_le_right hB_pos.le hA'_abs
      have hh0 : |h 0| < B := by
        have := hh 0
        dsimp [B]; omega
      intro hsum0
      have heq : B * A' = -h 0 := by linarith
      rw [heq, abs_neg] at hBA'
      linarith

/-- Multidimensional benchmark in arbitrary dimension $d \in \mathbb{N}$: for every $N \ge 1$, the
rank-$1$ Korobov lattice $z_{j, i} = j (2N + 1)^i / (2N + 1)^d$ of size $m = (2N + 1)^d$ has
identically vanishing exponential sums on `erdosTuranFreqFinset d N`, achieving normalized periodic
discrepancy at most `erdosTuranConst d / N`. -/
theorem seqPeriodicDiscrepancy_korobovLattice_le (d : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    let B : ℕ := 2 * N + 1
    seqPeriodicDiscrepancy
      (fun j (i : Fin d) ↦ Int.fract (((j : ℝ) * ((B ^ i.val : ℕ) : ℝ)) / ((B ^ d : ℕ) : ℝ)))
      (B ^ d) ≤ erdosTuranConst d / (N : ℝ) := by
  intro B
  have hm1 : 1 ≤ B ^ d := Nat.one_le_pow d B (by dsimp [B]; omega)
  let z : ℕ → Fin d → ℝ :=
    fun j i ↦ ((j : ℝ) * ((B ^ i.val : ℕ) : ℝ)) / ((B ^ d : ℕ) : ℝ)
  have hetk := seqPeriodicDiscrepancy_fract_le_erdos_turan_koksma hm1 hN z
  have hsum_zero :
      ∑ h ∈ erdosTuranFreqFinset d N,
        (1 / (erdosTuranWeight h : ℝ)) *
          ‖(1 / ((B ^ d : ℕ) : ℝ) : ℂ) *
            ∑ j ∈ Finset.Icc 1 (B ^ d),
              CircleMethod.stdExp (∑ i : Fin d, (h i : ℝ) * z j i)‖ = 0 := by
    refine Finset.sum_eq_zero fun h hh ↦ ?_
    obtain ⟨hne, habs⟩ := mem_erdosTuranFreqFinset.mp hh
    let A : ℤ := ∑ i : Fin d, h i * (B : ℤ) ^ i.val
    have hA_ne : A ≠ 0 := korobov_dot_ne_zero d N h hne habs
    have hA_ub : 2 * |A| ≤ (B : ℤ) ^ d - 1 := two_mul_abs_korobov_dot_le d N h habs
    have hA_lt : A.natAbs < B ^ d := by
      have h1 : (A.natAbs : ℤ) < ((B ^ d : ℕ) : ℤ) := by
        rw [Int.natCast_natAbs, Nat.cast_pow]
        have := abs_nonneg A
        linarith
      exact_mod_cast h1
    have hndvd : ¬ (((B ^ d : ℕ) : ℤ) ∣ A) := fun hdvd ↦ by
      have hle : B ^ d ≤ A.natAbs :=
        Nat.le_of_dvd (Int.natAbs_pos.mpr hA_ne) (Int.natAbs_dvd_natAbs.mpr hdvd)
      omega
    have hexp :
        (∑ j ∈ Finset.Icc 1 (B ^ d),
            CircleMethod.stdExp (∑ i : Fin d, (h i : ℝ) * z j i)) = 0 := by
      have hrew :
          (∑ j ∈ Finset.Icc 1 (B ^ d),
              CircleMethod.stdExp (∑ i : Fin d, (h i : ℝ) * z j i)) =
            ∑ j ∈ Finset.Icc 1 (B ^ d),
              CircleMethod.stdExp (((j : ℝ) * (A : ℝ)) / ((B ^ d : ℕ) : ℝ)) := by
        refine Finset.sum_congr rfl fun j _ ↦ congrArg CircleMethod.stdExp ?_
        dsimp only [z, A]
        rw [show (∑ i : Fin d,
              (h i : ℝ) * (((j : ℝ) * ((B ^ i.val : ℕ) : ℝ)) / ((B ^ d : ℕ) : ℝ))) =
            ∑ i : Fin d, (((h i : ℝ) * ((j : ℝ) * ((B ^ i.val : ℕ) : ℝ))) / ((B ^ d : ℕ) : ℝ)) from
          Finset.sum_congr rfl fun _ _ ↦ (mul_div_assoc _ _ _).symm, ← Finset.sum_div]
        congr 1
        push_cast
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hrew]
      simp only [CircleMethod.sum_Icc_stdExp_int_mul_div, hndvd, ↓reduceIte]
    rw [hexp, mul_zero, norm_zero, mul_zero]
  rw [hsum_zero, add_zero, mul_one_div] at hetk
  exact hetk

/-- Multidimensional benchmark in arbitrary dimension $d \in \mathbb{N}$ for normalized extreme
discrepancy of the rank-$1$ Korobov lattice of size $(2N + 1)^d$ ($N \ge 1$). -/
theorem seqExtremeDiscrepancy_korobovLattice_le (d : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    let B : ℕ := 2 * N + 1
    seqExtremeDiscrepancy
      (fun j (i : Fin d) ↦ Int.fract (((j : ℝ) * ((B ^ i.val : ℕ) : ℝ)) / ((B ^ d : ℕ) : ℝ)))
      (B ^ d) ≤ erdosTuranConst d / (N : ℝ) := by
  intro B
  exact (seqExtremeDiscrepancy_le_periodic _ (B ^ d)).trans
    (seqPeriodicDiscrepancy_korobovLattice_le d hN)

end NumberTheory.Discrepancy
