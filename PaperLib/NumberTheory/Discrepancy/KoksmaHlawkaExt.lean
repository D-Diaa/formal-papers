module

public import PaperLib.NumberTheory.BracketingCover.Discrepancy
public import PaperLib.NumberTheory.Discrepancy.Sequence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation

import Mathlib.Analysis.BoundedVariation
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.EMetricSpace.VariationOnFromTo

/-!
# One-Dimensional Star Discrepancy, Subsequence Bounds, and Koksma--Hlawka Inequality

Exact one-dimensional closed-form star discrepancy formula for monotone point configurations,
subsequence star discrepancy stability, integration-by-parts quadrature identity, Hölder
$L^p$--$L^q$ and $L^1$--$L^\infty$ quadrature bounds for differentiable integrands, the full
one-dimensional Koksma--Hlawka inequality for functions of bounded variation on $[0, 1]$, and
sharpness results.

## Main declarations

* `NumberTheory.Discrepancy.starDiscrepancy_finOne_eq`,
  `NumberTheory.Discrepancy.linfStarDiscrepancy_finOne_eq`: exact one-dimensional closed-form star
  discrepancy formula for ordered points $0 \le x_0 \le \dots \le x_{N-1} \le 1$.
* `NumberTheory.Discrepancy.starDiscrepancy_finOne_subseq_le`,
  `NumberTheory.Discrepancy.starDiscrepancy_finOne_subseq_le_sharp`,
  `NumberTheory.Discrepancy.starDiscrepancy_subseq_le`: subsequence star discrepancy
  stability bounds in dimension one and general dimension $d$.
* `NumberTheory.Discrepancy.integral_sub_avg_eq_integral_localDiscrepancy`: exact quadrature error
  identity via integration by parts.
* `NumberTheory.Discrepancy.abs_integral_sub_avg_le_eLpNorm_mul`,
  `NumberTheory.Discrepancy.abs_integral_sub_avg_le_rpow_mul`,
  `NumberTheory.Discrepancy.abs_integral_sub_avg_le_integral_abs_deriv_mul_starDiscrepancy`:
  Hölder $L^p$--$L^q$ and $L^1$--$L^\infty$ quadrature error bounds.
* `NumberTheory.Discrepancy.abs_integral_sub_avg_le_eVariationOn_mul_starDiscrepancy`:
  one-dimensional Koksma--Hlawka inequality for any function of bounded variation on $[0, 1]$,
  together with `NumberTheory.Discrepancy.boundedVariationOn_of_hasDerivAt` and
  `NumberTheory.Discrepancy.eVariationOn_le_integral_abs_deriv`.
* `NumberTheory.Discrepancy.starDiscrepancy_finOne_midpointGrid`,
  `NumberTheory.Discrepancy.abs_integral_sub_avg_id_singleton_zero`,
  `NumberTheory.Discrepancy.koksmaHlawka_equality_witness`: sharpness examples and the exact
  discrepancy of the midpoint grid.
-/

public section

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology Interval

namespace NumberTheory.Discrepancy

/-! ### 1. Exact One-Dimensional Star Discrepancy Formula -/

private lemma card_filter_eq_of_iff {N : ℕ} {p q : Fin N → Prop} [DecidablePred p]
    [DecidablePred q] (h : ∀ i, p i ↔ q i) :
    (Finset.univ.filter p).card = (Finset.univ.filter q).card :=
  congr_arg Finset.card (Finset.ext fun i ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, h i])

private lemma card_filter_le_of_imp {N : ℕ} {p q : Fin N → Prop} [DecidablePred p]
    [DecidablePred q] (h : ∀ i, p i → q i) :
    (Finset.univ.filter p).card ≤ (Finset.univ.filter q).card :=
  Finset.card_le_card fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact h i hi

private lemma pointCount_axisBox_finOne {N : ℕ} {P : Fin N → Fin 1 → ℝ}
    (hP0 : ∀ j, 0 ≤ P j 0) (u : ℝ) [DecidablePred fun j : Fin N ↦ P j 0 < u] :
    pointCount P (axisBox 0 fun _ ↦ u) =
      (Finset.univ.filter fun j : Fin N ↦ P j 0 < u).card := by
  classical
  rw [pointCount_eq_card_filter]
  exact card_filter_eq_of_iff fun j ↦ by
    simp only [mem_axisBox, Set.mem_Ico, Pi.zero_apply]
    exact ⟨fun hj ↦ (hj 0).2, fun hj i ↦ by fin_cases i; exact ⟨hP0 j, hj⟩⟩

private lemma abs_localDiscrepancy1D_le_starDiscrepancy {N : ℕ} (hN : 0 < N)
    {P : Fin N → Fin 1 → ℝ} {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |localDiscrepancy P (axisBox 0 fun _ ↦ y) / (N : ℝ)| ≤ BracketingCover.starDiscrepancy P := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [BracketingCover.starDiscrepancy_eq_linfStarDiscrepancy_div, abs_div, abs_of_pos hNpos]
  exact div_le_div_of_nonneg_right
    (abs_localDiscrepancy_le_linfStarDiscrepancy P ⟨fun _ ↦ hy.1, fun _ ↦ hy.2⟩) hNpos.le

private lemma abs_pointCount_div_sub_le_starDiscrepancy {N : ℕ} (hN : 0 < N)
    {P : Fin N → Fin 1 → ℝ} {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    |(pointCount P (axisBox 0 fun _ ↦ u) : ℝ) / (N : ℝ) - u| ≤
      BracketingCover.starDiscrepancy P := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h := abs_localDiscrepancy1D_le_starDiscrepancy hN (P := P) hu
  rwa [localDiscrepancy_def, volume_real_axisBox_zero (fun _ ↦ hu.1), Fin.prod_univ_one, sub_div,
    mul_div_cancel_left₀ _ hNpos.ne'] at h

private lemma card_filter_lt_of_monotone {N : ℕ} {x : Fin N → ℝ} (hxMono : Monotone x) (u : ℝ) :
    let k := (Finset.univ.filter fun j : Fin N ↦ x j < u).card
    (∀ j : Fin N, x j < u ↔ j.val < k) ∧ k ≤ N := by
  classical
  set S : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ x j < u
  set k : ℕ := S.card
  have hk_le : k ≤ N := by
    simpa [k, S] using Finset.card_filter_le (Finset.univ : Finset (Fin N)) (fun j ↦ x j < u)
  have hmem_Iio : S = Finset.univ.filter fun j : Fin N ↦ j.val < k := by
    by_contra hne
    have hlt_or : ∃ j : Fin N, j ∈ S ∧ k ≤ j.val := by
      by_contra h1; push Not at h1
      have hsub : S ⊆ Finset.univ.filter fun j : Fin N ↦ j.val < k := fun j hj ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1 j hj⟩
      have hcard_eq : (Finset.univ.filter fun j : Fin N ↦ j.val < k).card = k := by
        rw [show (Finset.univ.filter fun j : Fin N ↦ j.val < k) =
            (Finset.range k).attach.image fun j ↦ ⟨j.1, lt_of_lt_of_le
              (Finset.mem_range.mp j.2) hk_le⟩ by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          exact ⟨fun h ↦ ⟨j.val, h, rfl⟩, fun ⟨a, ha, hfa⟩ ↦ by cases hfa; exact ha⟩]
        rw [Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (Fin.ext_iff.mp h)),
          Finset.card_attach, Finset.card_range]
      exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [hcard_eq]))
    rcases hlt_or with ⟨j₁, hj₁S, hj₁k⟩
    have hj₁_lt : x j₁ < u := (Finset.mem_filter.mp hj₁S).2
    have hsub_all : Finset.Iic j₁ ⊆ S := fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, (hxMono (Finset.mem_Iic.mp hj)).trans_lt hj₁_lt⟩
    have hcard_ge := Finset.card_le_card hsub_all
    rw [Fin.card_Iic] at hcard_ge; omega
  exact ⟨fun j ↦ by
    have hj : j ∈ S ↔ j ∈ Finset.univ.filter fun i : Fin N ↦ i.val < k := by rw [hmem_Iio]
    simpa [S] using hj, hk_le⟩

private lemma starDiscrepancy_finOne_eq_sSup {N : ℕ} (hN : 0 < N) {P : Fin N → Fin 1 → ℝ}
    (hP0 : ∀ j, 0 ≤ P j 0) :
    BracketingCover.starDiscrepancy P =
      sSup ((fun u : ℝ ↦
        |((Finset.univ.filter fun j : Fin N ↦ P j 0 < u).card : ℝ) / (N : ℝ) - u|) ''
          Set.Icc (0 : ℝ) 1) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let T : Set ℝ := (fun u : ℝ ↦
    |((Finset.univ.filter fun j : Fin N ↦ P j 0 < u).card : ℝ) / (N : ℝ) - u|) ''
      Set.Icc (0 : ℝ) 1
  have hne : T.Nonempty := ⟨_, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hbdd : BddAbove T := ⟨2, by
    rintro _ ⟨u, hu, rfl⟩
    have hc1 : ((Finset.univ.filter fun j : Fin N ↦ P j 0 < u).card : ℝ) / (N : ℝ) ≤ 1 :=
      (div_le_one hNpos).mpr (by exact_mod_cast
        (Finset.card_filter_le Finset.univ _).trans_eq (Fintype.card_fin N))
    have hc0 : 0 ≤ ((Finset.univ.filter fun j : Fin N ↦ P j 0 < u).card : ℝ) / (N : ℝ) :=
      div_nonneg (Nat.cast_nonneg _) hNpos.le
    rw [abs_le]; constructor <;> linarith [hu.1, hu.2]⟩
  refine le_antisymm ?_ (csSup_le hne fun _ ⟨u, hu, h⟩ ↦ h ▸ by
    simpa only [pointCount_axisBox_finOne hP0] using
      abs_pointCount_div_sub_le_starDiscrepancy hN (P := P) hu)
  rw [BracketingCover.starDiscrepancy_eq_linfStarDiscrepancy_div, div_le_iff₀ hNpos,
    linfStarDiscrepancy_def]
  refine csSup_le ⟨|localDiscrepancy P (axisBox 0 0)|, 0, ⟨le_rfl, fun _ ↦ zero_le_one⟩, rfl⟩
    fun _ ⟨t, ht, h⟩ ↦ h ▸ ?_
  have ht01 : t 0 ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1 0, ht.2 0⟩
  have hpt : axisBox (0 : Fin 1 → ℝ) t = axisBox 0 fun _ ↦ t 0 := by
    ext z; simp only [mem_axisBox, Pi.zero_apply]
    exact ⟨fun h i ↦ by fin_cases i; exact h 0, fun h i ↦ by fin_cases i; exact h 0⟩
  change |localDiscrepancy P (axisBox 0 t)| ≤ sSup T * (N : ℝ)
  rw [hpt, localDiscrepancy_def, pointCount_axisBox_finOne hP0,
    volume_real_axisBox_zero (fun _ ↦ ht01.1), Fin.prod_univ_one]
  have heq : ((Finset.univ.filter fun j : Fin N ↦ P j 0 < t 0).card : ℝ) - (N : ℝ) * t 0 =
      (N : ℝ) * (((Finset.univ.filter fun j : Fin N ↦ P j 0 < t 0).card : ℝ) / (N : ℝ) - t 0) :=
    by field_simp [hNpos.ne']
  rw [heq, abs_mul, abs_of_pos hNpos, mul_comm (sSup T)]
  exact mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨t 0, ht01, rfl⟩) hNpos.le

private lemma abs_sub_card_div_le_of_monotone {N : ℕ} (hN : 0 < N) {x : Fin N → ℝ}
    (hxMono : Monotone x) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    |((Finset.univ.filter fun j : Fin N ↦ x j < u).card : ℝ) / (N : ℝ) - u| ≤
      1 / (2 * (N : ℝ)) + Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩
        (fun j : Fin N ↦ |x j - (2 * (j.val : ℝ) + 1) / (2 * (N : ℝ))|) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set f : Fin N → ℝ := fun j ↦ |x j - (2 * (j.val : ℝ) + 1) / (2 * (N : ℝ))|
  set k : ℕ := (Finset.univ.filter fun j : Fin N ↦ x j < u).card
  set M : ℝ := Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ f
  obtain ⟨hiff, hk_le⟩ := card_filter_lt_of_monotone hxMono u
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (Finset.le_sup' f (Finset.mem_univ ⟨0, hN⟩))
  rw [abs_le]; constructor
  · by_cases hlt : k < N
    · let j : Fin N := ⟨k, hlt⟩
      have hxu : u ≤ x j := not_lt.mp ((not_congr (hiff j)).mpr (by change ¬(k < k); omega))
      have hj1 := (abs_le.mp (Finset.le_sup' f (Finset.mem_univ j) : f j ≤ M)).2
      have halg : (2 * (k : ℝ) + 1) / (2 * (N : ℝ)) - (k : ℝ) / (N : ℝ) =
          1 / (2 * (N : ℝ)) := by field_simp [hNpos.ne']; ring
      have hj_val : (j.val : ℝ) = (k : ℝ) := rfl
      rw [hj_val] at hj1
      change -(1 / (2 * (N : ℝ)) + M) ≤ (k : ℝ) / (N : ℝ) - u; linarith
    · have hkN : k = N := Nat.le_antisymm hk_le (not_lt.mp hlt)
      change -(1 / (2 * (N : ℝ)) + M) ≤ (k : ℝ) / (N : ℝ) - u
      rw [hkN, div_self hNpos.ne']; have : 0 ≤ 1 / (2 * (N : ℝ)) := by positivity
      linarith [hu.2, hM0]
  · by_cases hk0 : 0 < k
    · let j : Fin N := ⟨k - 1, by omega⟩
      have hxu : x j < u := (hiff j).mpr (by change k - 1 < k; omega)
      have hj1 := (abs_le.mp (Finset.le_sup' f (Finset.mem_univ j) : f j ≤ M)).1
      have hj_val : (j.val : ℝ) = (k : ℝ) - 1 := by
        change ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1; rw [Nat.cast_sub hk0, Nat.cast_one]
      rw [hj_val] at hj1
      have halg : (k : ℝ) / (N : ℝ) - (2 * ((k : ℝ) - 1) + 1) / (2 * (N : ℝ)) =
          1 / (2 * (N : ℝ)) := by field_simp [hNpos.ne']; ring
      linarith
    · have hk_eq : k = 0 := by omega
      change (k : ℝ) / (N : ℝ) - u ≤ 1 / (2 * (N : ℝ)) + M
      rw [hk_eq, Nat.cast_zero, zero_div, zero_sub]
      have : 0 ≤ 1 / (2 * (N : ℝ)) := by positivity
      linarith [hu.1, hM0]

/-- Exact one-dimensional closed-form star discrepancy formula: for $N \ge 1$ ordered points
$0 \le x_0 \le x_1 \le \dots \le x_{N-1} \le 1$,
$$d^*_\infty(P) = \frac{1}{2N} + \max_{0 \le j < N} \left|x_j - \frac{2j + 1}{2N}\right|.$$ -/
theorem starDiscrepancy_finOne_eq {N : ℕ} (hN : 0 < N) {x : Fin N → ℝ} (hx0 : ∀ j, 0 ≤ x j)
    (hx1 : ∀ j, x j ≤ 1) (hxMono : Monotone x) :
    BracketingCover.starDiscrepancy (fun j (_ : Fin 1) ↦ x j) =
      1 / (2 * (N : ℝ)) + Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩
        (fun j : Fin N ↦ |x j - (2 * (j.val : ℝ) + 1) / (2 * (N : ℝ))|) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [starDiscrepancy_finOne_eq_sSup hN hx0]
  set f : Fin N → ℝ := fun j ↦ |x j - (2 * (j.val : ℝ) + 1) / (2 * (N : ℝ))|
  set T : Set ℝ := (fun u : ℝ ↦
    |((Finset.univ.filter fun j : Fin N ↦ x j < u).card : ℝ) / (N : ℝ) - u|) ''
      Set.Icc (0 : ℝ) 1
  set M : ℝ := Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ f
  have hbdd : BddAbove T := ⟨1 / (2 * (N : ℝ)) + M, by
    rintro _ ⟨u, hu, rfl⟩; exact abs_sub_card_div_le_of_monotone hN hxMono hu⟩
  refine le_antisymm (csSup_le ⟨_, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ fun _ ⟨u, hu, h⟩ ↦
      h ▸ abs_sub_card_div_le_of_monotone hN hxMono hu) (add_le_of_le_sub_left ?_)
  refine Finset.sup'_le _ _ fun j _ ↦ ?_
  let c : ℝ := (2 * (j.val : ℝ) + 1) / (2 * (N : ℝ))
  have hc_lt1 : c < 1 := by
    dsimp only [c]; rw [div_lt_one (by positivity)]
    have hjN : (j.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast j.isLt
    linarith
  rcases le_or_gt (x j) c with hjle | hjgt
  · have hx_lt1 : x j < 1 := hjle.trans_lt hc_lt1
    have hle_right (u : ℝ) (hu : x j < u) (hu1 : u ≤ 1) :
        (j.val + 1 : ℝ) / (N : ℝ) - u ≤ sSup T := by
      have hle_sup := le_csSup hbdd ⟨u, ⟨(hx0 j).trans hu.le, hu1⟩, rfl⟩
      have hsub : Finset.Iic j ⊆ Finset.univ.filter fun i : Fin N ↦ x i < u := fun i hi ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, (hxMono (Finset.mem_Iic.mp hi)).trans_lt hu⟩
      have hcard : j.val + 1 ≤ (Finset.univ.filter fun i : Fin N ↦ x i < u).card := by
        simpa [Fin.card_Iic] using Finset.card_le_card hsub
      have hcast : (j.val + 1 : ℝ) / (N : ℝ) ≤
          ((Finset.univ.filter fun i : Fin N ↦ x i < u).card : ℝ) / (N : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hcard) hNpos.le
      exact (by linarith : (j.val + 1 : ℝ) / (N : ℝ) - u ≤ _).trans
        ((le_abs_self _).trans hle_sup)
    have hbound : (j.val + 1 : ℝ) / (N : ℝ) - x j ≤ sSup T := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let δ : ℝ := min (1 - x j) ε
      have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hx_lt1) hε
      have h1 := hle_right (x j + δ) (by linarith) (by linarith [min_le_left (1 - x j) ε])
      linarith [min_le_right (1 - x j) ε]
    have halg : c - x j = ((j.val + 1 : ℝ) / (N : ℝ) - x j) - 1 / (2 * (N : ℝ)) := by
      dsimp only [c]; field_simp [hNpos.ne']; ring
    change f j ≤ sSup T - 1 / (2 * (N : ℝ))
    dsimp only [f]; rw [abs_of_nonpos (sub_nonpos.mpr hjle)]; linarith
  · have hle_sup := le_csSup hbdd ⟨x j, ⟨hx0 j, hx1 j⟩, rfl⟩
    have hsub : (Finset.univ.filter fun i : Fin N ↦ x i < x j) ⊆ Finset.Iio j := fun i hi ↦ by
      rw [Finset.mem_filter] at hi; rw [Finset.mem_Iio]
      by_contra hle; exact hi.2.not_ge (hxMono (not_lt.mp hle))
    have hcard : (Finset.univ.filter fun i : Fin N ↦ x i < x j).card ≤ j.val := by
      simpa [Fin.card_Iio] using Finset.card_le_card hsub
    have hcast : ((Finset.univ.filter fun i : Fin N ↦ x i < x j).card : ℝ) / (N : ℝ) ≤
        (j.val : ℝ) / (N : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast hcard) hNpos.le
    have halg : x j - c = (x j - (j.val : ℝ) / (N : ℝ)) - 1 / (2 * (N : ℝ)) := by
      dsimp only [c]; field_simp [hNpos.ne']; ring
    change f j ≤ sSup T - 1 / (2 * (N : ℝ))
    dsimp only [f]; rw [abs_of_pos (sub_pos.mpr hjgt)]; linarith [(neg_le_abs _).trans hle_sup]

/-- Unnormalized one-dimensional closed-form star discrepancy formula:
$$D_N^*(P) = \frac{1}{2} + N \max_{0 \le j < N} \left|x_j - \frac{2j + 1}{2N}\right|.$$ -/
theorem linfStarDiscrepancy_finOne_eq {N : ℕ} (hN : 0 < N) {x : Fin N → ℝ} (hx0 : ∀ j, 0 ≤ x j)
    (hx1 : ∀ j, x j ≤ 1) (hxMono : Monotone x) :
    linfStarDiscrepancy (fun j (_ : Fin 1) ↦ x j) =
      1 / 2 + (N : ℝ) * Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩
        (fun j : Fin N ↦ |x j - (2 * (j.val : ℝ) + 1) / (2 * (N : ℝ))|) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hstar := starDiscrepancy_finOne_eq hN hx0 hx1 hxMono
  rw [BracketingCover.starDiscrepancy_eq_linfStarDiscrepancy_div, div_eq_iff hNpos.ne'] at hstar
  rw [hstar]; field_simp [hNpos.ne']

/-! ### 2. Subsequence Star Discrepancy Stability -/

private lemma le_apply_of_strictMono_fin {N M : ℕ} {idx : Fin N → Fin M} (hidx : StrictMono idx) :
    ∀ j : Fin N, j.val ≤ (idx j).val ∧ (idx j).val + (N - j.val) ≤ M := by
  have h1 : ∀ j : Fin N, j.val ≤ (idx j).val := by
    rintro ⟨k, hk⟩
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hk' : k < N := Nat.lt_of_succ_lt hk
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hk') (hidx (by simp [Fin.lt_def])))
  have h2 : ∀ k : ℕ, (hk : k < N) → (idx ⟨k, hk⟩).val + (N - k) ≤ M := by
    intro k hk
    have hstep : ∀ d : ℕ, (hd : k + d < N) → (idx ⟨k, hk⟩).val + d ≤ (idx ⟨k + d, hd⟩).val := by
      intro d hd; induction d with
      | zero => simp
      | succ d ih =>
        have h1d : k + d < N := by omega
        exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih h1d) (hidx (by simp [Fin.lt_def])))
    have hlast := hstep (N - 1 - k) (by omega)
    have hM := (idx ⟨k + (N - 1 - k), by omega⟩).isLt
    omega
  exact fun j ↦ ⟨h1 j, h2 j.val j.isLt⟩

/-- Sharp discrete subsequence star discrepancy bound in dimension one: if an ordered $M$-point
configuration $x$ deviates from the ideal midpoint grid by at most $\delta$ and $N \le M$ points
are selected via a strictly increasing index map, then the normalized star discrepancy of the
selected $N$-point subset is at most
$$\frac{1}{2N} + \frac{(2N - 1)(M - N)}{2 N M} + \delta.$$ -/
theorem starDiscrepancy_finOne_subseq_le_sharp {N M : ℕ} (hN : 0 < N) (hNM : N ≤ M)
    {x : Fin M → ℝ} (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) (hxMono : Monotone x)
    {δ : ℝ} (hδ : ∀ i : Fin M, |x i - (2 * (i.val : ℝ) + 1) / (2 * (M : ℝ))| ≤ δ)
    {idx : Fin N → Fin M} (hidx : StrictMono idx) :
    BracketingCover.starDiscrepancy (fun j (_ : Fin 1) ↦ x (idx j)) ≤
      1 / (2 * (N : ℝ)) +
        (2 * (N : ℝ) - 1) * ((M : ℝ) - (N : ℝ)) / (2 * (N : ℝ) * (M : ℝ)) + δ := by
  have hM : 0 < M := lt_of_lt_of_le hN hNM
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNM' : (N : ℝ) ≤ (M : ℝ) := by exact_mod_cast hNM
  rw [starDiscrepancy_finOne_eq hN (fun j ↦ hx0 (idx j)) (fun j ↦ hx1 (idx j))
    (hxMono.comp hidx.monotone), add_assoc]
  gcongr
  refine Finset.sup'_le _ _ fun j _ ↦ ?_
  obtain ⟨hlo, hhi⟩ := le_apply_of_strictMono_fin hidx j
  have hj_le_N : (j.val : ℝ) ≤ (N : ℝ) - 1 := by
    have : (j.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast j.isLt
    linarith
  have hlo' : (j.val : ℝ) ≤ ((idx j).val : ℝ) := by exact_mod_cast hlo
  have hhi' : ((idx j).val : ℝ) ≤ (M : ℝ) - (N : ℝ) + (j.val : ℝ) := by
    have : ((idx j).val : ℝ) + (N : ℝ) ≤ (M : ℝ) + (j.val : ℝ) := by
      exact_mod_cast (by omega : (idx j).val + N ≤ M + j.val)
    linarith
  have hshift :
      |(2 * ((idx j).val : ℝ) + 1) / (2 * (M : ℝ)) -
          (2 * (j.val : ℝ) + 1) / (2 * (N : ℝ))| ≤
        (2 * (N : ℝ) - 1) * ((M : ℝ) - (N : ℝ)) / (2 * (N : ℝ) * (M : ℝ)) := by
    rw [abs_le]; constructor
    · rw [neg_le_sub_iff_le_add']
      have hnum : (2 * (j.val : ℝ) + 1) * (M : ℝ) - (2 * (N : ℝ) - 1) * ((M : ℝ) - (N : ℝ)) ≤
          (2 * ((idx j).val : ℝ) + 1) * (N : ℝ) := by
        have hj0 : 0 ≤ (j.val : ℝ) := Nat.cast_nonneg _
        nlinarith
      calc (2 * (j.val : ℝ) + 1) / (2 * (N : ℝ))
          = ((2 * (j.val : ℝ) + 1) * (M : ℝ)) / (2 * (N : ℝ) * (M : ℝ)) := by
              field_simp [hNpos.ne', hMpos.ne']
        _ ≤ ((2 * ((idx j).val : ℝ) + 1) * (N : ℝ) +
              (2 * (N : ℝ) - 1) * ((M : ℝ) - (N : ℝ))) / (2 * (N : ℝ) * (M : ℝ)) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ = (2 * (N : ℝ) - 1) * ((M : ℝ) - (N : ℝ)) / (2 * (N : ℝ) * (M : ℝ)) +
              (2 * ((idx j).val : ℝ) + 1) / (2 * (M : ℝ)) := by
            field_simp [hNpos.ne', hMpos.ne']; ring
    · have hnum : (2 * ((idx j).val : ℝ) + 1) * (N : ℝ) - (2 * (j.val : ℝ) + 1) * (M : ℝ) ≤
          (2 * (N : ℝ) - 1) * ((M : ℝ) - (N : ℝ)) := by
        have h1 : (2 * ((idx j).val : ℝ) + 1) * (N : ℝ) ≤
            (2 * ((M : ℝ) - (N : ℝ) + (j.val : ℝ)) + 1) * (N : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) hNpos.le
        have h2 : 0 ≤ (j.val : ℝ) * ((M : ℝ) - (N : ℝ)) :=
          mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hNM')
        nlinarith
      calc (2 * ((idx j).val : ℝ) + 1) / (2 * (M : ℝ)) -
            (2 * (j.val : ℝ) + 1) / (2 * (N : ℝ))
          = ((2 * ((idx j).val : ℝ) + 1) * (N : ℝ) - (2 * (j.val : ℝ) + 1) * (M : ℝ)) /
              (2 * (N : ℝ) * (M : ℝ)) := by field_simp [hNpos.ne', hMpos.ne']
        _ ≤ (2 * (N : ℝ) - 1) * ((M : ℝ) - (N : ℝ)) / (2 * (N : ℝ) * (M : ℝ)) :=
            div_le_div_of_nonneg_right hnum (by positivity)
  calc |x (idx j) - (2 * (j.val : ℝ) + 1) / (2 * (N : ℝ))|
      = |(x (idx j) - (2 * ((idx j).val : ℝ) + 1) / (2 * (M : ℝ))) +
          ((2 * ((idx j).val : ℝ) + 1) / (2 * (M : ℝ)) -
            (2 * (j.val : ℝ) + 1) / (2 * (N : ℝ)))| := by ring_nf
    _ ≤ |x (idx j) - (2 * ((idx j).val : ℝ) + 1) / (2 * (M : ℝ))| +
          |(2 * ((idx j).val : ℝ) + 1) / (2 * (M : ℝ)) -
            (2 * (j.val : ℝ) + 1) / (2 * (N : ℝ))| := abs_add_le _ _
    _ ≤ δ + (2 * (N : ℝ) - 1) * ((M : ℝ) - (N : ℝ)) / (2 * (N : ℝ) * (M : ℝ)) :=
        add_le_add (hδ (idx j)) hshift
    _ = _ := add_comm _ _

/-- Simplified subsequence star discrepancy stability bound:
$$d^*_\infty(P_{\mathrm{sub}}) \le \frac{1}{2N} + \left(1 - \frac{N}{M}\right) + \delta.$$ -/
theorem starDiscrepancy_finOne_subseq_le {N M : ℕ} (hN : 0 < N) (hNM : N ≤ M)
    {x : Fin M → ℝ} (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) (hxMono : Monotone x)
    {δ : ℝ} (hδ : ∀ i : Fin M, |x i - (2 * (i.val : ℝ) + 1) / (2 * (M : ℝ))| ≤ δ)
    {idx : Fin N → Fin M} (hidx : StrictMono idx) :
    BracketingCover.starDiscrepancy (fun j (_ : Fin 1) ↦ x (idx j)) ≤
      1 / (2 * (N : ℝ)) + (1 - (N : ℝ) / (M : ℝ)) + δ := by
  have hM : 0 < M := lt_of_lt_of_le hN hNM
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hNM' : (N : ℝ) ≤ (M : ℝ) := by exact_mod_cast hNM
  refine (starDiscrepancy_finOne_subseq_le_sharp hN hNM hx0 hx1 hxMono hδ hidx).trans ?_
  have hbound : (2 * (N : ℝ) - 1) * ((M : ℝ) - (N : ℝ)) / (2 * (N : ℝ) * (M : ℝ)) ≤
      1 - (N : ℝ) / (M : ℝ) := by
    have hrew : 1 - (N : ℝ) / (M : ℝ) =
        (2 * (N : ℝ)) * ((M : ℝ) - (N : ℝ)) / (2 * (N : ℝ) * (M : ℝ)) := by
      field_simp [hNpos.ne', hMpos.ne']
    rw [hrew]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hNM')) (by positivity)
  linarith

/-- General $d$-dimensional subsequence star discrepancy stability: for any $1 \le N \le M$,
any point configuration $P : \mathrm{Fin}\,M \to \mathrm{Fin}\,d \to \mathbb{R}$, and any
injective subsampling map $\iota : \mathrm{Fin}\,N \to \mathrm{Fin}\,M$,
$$d^*_\infty(P \circ \iota) \le \left(1 - \frac{N}{M}\right) + d^*_\infty(P).$$ -/
theorem starDiscrepancy_subseq_le {d N M : ℕ} (hN : 0 < N) (hNM : N ≤ M)
    (P : Fin M → Fin d → ℝ) {ι : Fin N → Fin M} (hι : Function.Injective ι) :
    BracketingCover.starDiscrepancy (P ∘ ι) ≤
      (1 - (N : ℝ) / (M : ℝ)) + BracketingCover.starDiscrepancy P := by
  classical
  have hM : 0 < M := lt_of_lt_of_le hN hNM
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hNM' : (N : ℝ) ≤ (M : ℝ) := by exact_mod_cast hNM
  have hrhs_nonneg : 0 ≤ (1 - (N : ℝ) / (M : ℝ)) + BracketingCover.starDiscrepancy P := by
    have h1 : (N : ℝ) / (M : ℝ) ≤ 1 := (div_le_one hMpos).mpr hNM'
    linarith [BracketingCover.starDiscrepancy_nonneg P]
  refine BracketingCover.discrepancy_le_of_forall (P ∘ ι) hrhs_nonneg fun B hB ↦ ?_
  let S_sub : Finset (Fin N) := Finset.univ.filter fun j ↦ P (ι j) ∈ B
  let S_pool : Finset (Fin M) := Finset.univ.filter fun k ↦ P k ∈ B
  have hsub_le : S_sub.card ≤ S_pool.card := by
    have h1 : (S_sub.image ι).card ≤ S_pool.card := Finset.card_le_card fun k hk ↦ by
      rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
    rwa [Finset.card_image_of_injective S_sub hι] at h1
  have hcomp_le : (Finset.univ \ S_sub).card ≤ (Finset.univ \ S_pool).card := by
    have h1 : ((Finset.univ \ S_sub).image ι).card ≤ (Finset.univ \ S_pool).card :=
      Finset.card_le_card fun k hk ↦ by
        rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
        have hj' : P (ι j) ∉ B := by simpa [S_sub] using (Finset.mem_sdiff.mp hj).2
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simpa [S_pool]⟩
    rwa [Finset.card_image_of_injective _ hι] at h1
  have hcomp_sub : (Finset.univ \ S_sub).card = N - S_sub.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have hcomp_pool : (Finset.univ \ S_pool).card = M - S_pool.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  rw [hcomp_sub, hcomp_pool] at hcomp_le
  let a : ℝ := (pointCount (P ∘ ι) B : ℝ)
  let b : ℝ := (pointCount P B : ℝ)
  have ha_eq : a = (S_sub.card : ℝ) := by
    dsimp only [a]; rw [pointCount_eq_card_filter]; rfl
  have hb_eq : b = (S_pool.card : ℝ) := by
    dsimp only [b]; rw [pointCount_eq_card_filter]
  have ha0 : 0 ≤ a := Nat.cast_nonneg _
  have haN : a ≤ (N : ℝ) := by
    dsimp only [a]; exact_mod_cast pointCount_le (P ∘ ι) B
  have hsubN : S_sub.card ≤ N := (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin N)
  have hpoolM : S_pool.card ≤ M := (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin M)
  have hab : a ≤ b := by rw [ha_eq, hb_eq]; exact_mod_cast hsub_le
  have hba : b - a ≤ (M : ℝ) - (N : ℝ) := by
    rw [ha_eq, hb_eq]
    have hle_nat : S_pool.card ≤ S_sub.card + (M - N) := by omega
    have hcast : (S_pool.card : ℝ) ≤ (S_sub.card : ℝ) + ((M : ℝ) - (N : ℝ)) := by
      have h' : (S_pool.card : ℝ) ≤ ((S_sub.card + (M - N) : ℕ) : ℝ) := Nat.cast_le.mpr hle_nat
      push_cast [Nat.cast_sub hNM] at h'
      exact h'
    linarith
  have hdiff : |a / (N : ℝ) - b / (M : ℝ)| ≤ 1 - (N : ℝ) / (M : ℝ) := by
    rw [abs_le]; constructor
    · have hnum : -((N : ℝ) * ((M : ℝ) - (N : ℝ))) ≤ (M : ℝ) * a - (N : ℝ) * b := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hNM') ha0]
      calc -(1 - (N : ℝ) / (M : ℝ))
          = -((N : ℝ) * ((M : ℝ) - (N : ℝ))) / ((N : ℝ) * (M : ℝ)) := by
              field_simp [hNpos.ne', hMpos.ne']
        _ ≤ ((M : ℝ) * a - (N : ℝ) * b) / ((N : ℝ) * (M : ℝ)) :=
              div_le_div_of_nonneg_right hnum (by positivity)
        _ = a / (N : ℝ) - b / (M : ℝ) := by field_simp [hNpos.ne', hMpos.ne']
    · have hnum : (M : ℝ) * a - (N : ℝ) * b ≤ (N : ℝ) * ((M : ℝ) - (N : ℝ)) := by
        nlinarith [mul_le_mul_of_nonneg_left haN (sub_nonneg.mpr hNM')]
      calc a / (N : ℝ) - b / (M : ℝ)
          = ((M : ℝ) * a - (N : ℝ) * b) / ((N : ℝ) * (M : ℝ)) := by
              field_simp [hNpos.ne', hMpos.ne']
        _ ≤ (N : ℝ) * ((M : ℝ) - (N : ℝ)) / ((N : ℝ) * (M : ℝ)) :=
              div_le_div_of_nonneg_right hnum (by positivity)
        _ = 1 - (N : ℝ) / (M : ℝ) := by field_simp [hNpos.ne', hMpos.ne']
  have hpoolB : |BracketingCover.normLocalDiscrepancy P B| ≤ BracketingCover.starDiscrepancy P :=
    BracketingCover.abs_normLocalDiscrepancy_le_discrepancy P hB
      (BracketingCover.bddAbove_image_anchoredBoxes P)
  rw [BracketingCover.normLocalDiscrepancy_eq_sub (P ∘ ι) B hN.ne']
  rw [BracketingCover.normLocalDiscrepancy_eq_sub P B hM.ne'] at hpoolB
  have htri : volume.real B - a / (N : ℝ) =
      (volume.real B - b / (M : ℝ)) + (b / (M : ℝ) - a / (N : ℝ)) := by ring
  change |volume.real B - a / (N : ℝ)| ≤ (1 - (N : ℝ) / (M : ℝ)) + BracketingCover.starDiscrepancy P
  rw [htri]
  calc |(volume.real B - b / (M : ℝ)) + (b / (M : ℝ) - a / (N : ℝ))|
      ≤ |volume.real B - b / (M : ℝ)| + |b / (M : ℝ) - a / (N : ℝ)| := abs_add_le _ _
    _ = |volume.real B - b / (M : ℝ)| + |a / (N : ℝ) - b / (M : ℝ)| := by
          rw [abs_sub_comm (b / (M : ℝ)) (a / (N : ℝ))]
    _ ≤ BracketingCover.starDiscrepancy P + (1 - (N : ℝ) / (M : ℝ)) := add_le_add hpoolB hdiff
    _ = (1 - (N : ℝ) / (M : ℝ)) + BracketingCover.starDiscrepancy P := add_comm _ _

/-! ### 3. Integration-by-Parts Identity and Quadrature Bounds -/

private lemma measurable_localDiscrepancy1D {N : ℕ} (P : Fin N → Fin 1 → ℝ) :
    Measurable (fun y : ℝ ↦ localDiscrepancy P (axisBox 0 fun _ ↦ y) / (N : ℝ)) := by
  have hrew : (fun y : ℝ ↦ localDiscrepancy P (axisBox 0 fun _ ↦ y) / (N : ℝ)) =
      fun y ↦ ((∑ k : Fin N, (Set.Ico (0 : ℝ) y).indicator (fun _ ↦ (1 : ℝ)) (P k 0)) -
        (N : ℝ) * max y 0) / (N : ℝ) := by
    ext y
    rw [localDiscrepancy_def, cast_pointCount_eq_sum_indicator, axisBox_def, measureReal_def,
      Real.volume_pi_Ico]
    simp only [Fin.prod_univ_one, Pi.zero_apply, sub_zero, ENNReal.toReal_ofReal']
    congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : P k 0 ∈ Set.Ico (0 : ℝ) y
    · have hk' : P k ∈ Set.pi Set.univ fun _ : Fin 1 ↦ Set.Ico (0 : ℝ) y := fun i _ ↦ by
        fin_cases i; exact hk
      rw [Set.indicator_of_mem hk', Set.indicator_of_mem hk]; rfl
    · have hk' : P k ∉ Set.pi Set.univ fun _ : Fin 1 ↦ Set.Ico (0 : ℝ) y := fun h ↦
        hk (h 0 (Set.mem_univ 0))
      rw [Set.indicator_of_notMem hk', Set.indicator_of_notMem hk]
  rw [hrew]
  refine ((Finset.measurable_sum Finset.univ fun k _ ↦ ?_).sub
    (measurable_const.mul (measurable_id.max measurable_const))).div_const _
  by_cases h0 : 0 ≤ P k 0
  · have hfn : (fun y : ℝ ↦ (Set.Ico (0 : ℝ) y).indicator (fun _ ↦ (1 : ℝ)) (P k 0)) =
        fun y ↦ if P k 0 < y then (1 : ℝ) else 0 := funext fun y ↦ by
      simp [Set.indicator_apply, h0]
    rw [hfn]
    exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
      measurable_const measurable_const
  · have hfn : (fun y : ℝ ↦ (Set.Ico (0 : ℝ) y).indicator (fun _ ↦ (1 : ℝ)) (P k 0)) =
        fun _ ↦ (0 : ℝ) := funext fun y ↦ by simp [h0]
    rw [hfn]; exact measurable_const

/-- Exact quadrature error identity for functions with an interval-integrable derivative on
$[0, 1]$: for any $N \ge 1$ points $P_0, \dots, P_{N-1} \in [0, 1]^1$,
$$\int_0^1 f(x)\,dx - \frac{1}{N}\sum_{i=0}^{N-1} f(P_i(0))
  = \int_0^1 \frac{\Delta(P, [0, y))}{N}\, f'(y)\,dy.$$ -/
theorem integral_sub_avg_eq_integral_localDiscrepancy {N : ℕ} (hN : 0 < N)
    {P : Fin N → Fin 1 → ℝ} (hP : ∀ i, P i 0 ∈ Set.Icc (0 : ℝ) 1)
    {f f' : ℝ → ℝ} (hderiv : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' x) x)
    (hint : IntervalIntegrable f' volume 0 1) :
    (∫ x in (0 : ℝ)..1, f x) - (∑ i : Fin N, f (P i 0)) / (N : ℝ) =
      ∫ y in (0 : ℝ)..1,
        (localDiscrepancy P (axisBox 0 fun _ ↦ y) / (N : ℝ)) * f' y := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hint_main : ∫ x in (0 : ℝ)..1, f x = f 0 + ∫ y in (0 : ℝ)..1, (1 - y) * f' y := by
    have hid : ∀ y ∈ [[(0 : ℝ), 1]], HasDerivAt (fun t : ℝ ↦ t - 1) 1 y := fun y _ ↦
      (hasDerivAt_id' y).sub_const 1
    have hf_u : ∀ y ∈ [[(0 : ℝ), 1]], HasDerivAt f (f' y) y := by
      simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hderiv
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hid hf_u
      intervalIntegrable_const hint
    simp only [one_mul, sub_self, zero_sub, neg_one_mul, zero_mul, neg_neg] at hibp
    have hneg : ∫ y in (0 : ℝ)..1, (1 - y) * f' y = -∫ y in (0 : ℝ)..1, (y - 1) * f' y := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun y _ ↦ by ring
    linarith
  let ind (i : Fin N) (y : ℝ) : ℝ := (Set.Ioc (0 : ℝ) (P i 0)).indicator (fun _ ↦ 1) y
  have h_mul (i : Fin N) :
      (fun y ↦ ind i y * f' y) = (Set.Ioc (0 : ℝ) (P i 0)).indicator f' := by
    ext y; by_cases hy : y ∈ Set.Ioc (0 : ℝ) (P i 0) <;> simp [ind, hy]
  have hpt_ind (i : Fin N) : f (P i 0) - f 0 = ∫ y in (0 : ℝ)..1, ind i y * f' y := by
    have hsub : Set.uIcc 0 (P i 0) ⊆ Set.Icc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le (hP i).1]; exact Set.Icc_subset_Icc_right (hP i).2
    have hftc := (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx ↦ hderiv x (hsub hx))
      (hint.mono_set (by simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hsub))).symm
    rw [hftc, intervalIntegral.integral_of_le (hP i).1,
      intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1), h_mul i,
      setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_right (hP i).2)]
  have hint_ind (i : Fin N) : IntervalIntegrable (fun y ↦ ind i y * f' y) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one, h_mul i]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint).indicator
      measurableSet_Ioc
  have hfn_sum : (fun y ↦ ((∑ i : Fin N, ind i y) / (N : ℝ)) * f' y) =
      fun y ↦ (∑ i : Fin N, (fun y ↦ ind i y * f' y)) y / (N : ℝ) := by
    ext y; rw [Finset.sum_apply, ← Finset.sum_mul, div_mul_eq_mul_div]
  have hint_sum : IntervalIntegrable
      (fun y ↦ ((∑ i : Fin N, ind i y) / (N : ℝ)) * f' y) volume 0 1 := by
    rw [hfn_sum]
    exact (IntervalIntegrable.sum Finset.univ fun i _ ↦ hint_ind i).div_const (N : ℝ)
  have hsum_eq : (∑ i : Fin N, f (P i 0)) / (N : ℝ) - f 0 =
      ∫ y in (0 : ℝ)..1, ((∑ i : Fin N, ind i y) / (N : ℝ)) * f' y := by
    have h1 : (∑ i : Fin N, f (P i 0)) / (N : ℝ) - f 0 =
        (∑ i : Fin N, (f (P i 0) - f 0)) / (N : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hNpos.ne']
    rw [h1]; simp_rw [hpt_ind]
    rw [← intervalIntegral.integral_finsetSum (fun i _ ↦ hint_ind i),
      ← intervalIntegral.integral_div]
    exact intervalIntegral.integral_congr fun y _ ↦ by
      rw [← Finset.sum_mul, div_mul_eq_mul_div, mul_div_right_comm]
  have hdiff : (∫ x in (0 : ℝ)..1, f x) - (∑ i : Fin N, f (P i 0)) / (N : ℝ) =
      ∫ y in (0 : ℝ)..1, ((1 - y) - (∑ i : Fin N, ind i y) / (N : ℝ)) * f' y := by
    have h1my : IntervalIntegrable (fun y : ℝ ↦ (1 - y) * f' y) volume 0 1 :=
      hint.continuousOn_mul (continuousOn_const.sub continuousOn_id)
    have hsub := intervalIntegral.integral_sub h1my hint_sum
    have hcongr : ∫ y in (0 : ℝ)..1, ((1 - y) * f' y -
          ((∑ i : Fin N, ind i y) / (N : ℝ)) * f' y) =
        ∫ y in (0 : ℝ)..1, ((1 - y) - (∑ i : Fin N, ind i y) / (N : ℝ)) * f' y :=
      intervalIntegral.integral_congr fun y _ ↦ by ring
    linarith
  rw [hdiff, intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
    intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  refine setIntegral_congr_ae measurableSet_Ioc ?_
  filter_upwards [Filter.eventually_all.mpr fun i : Fin N ↦ volume.ae_ne (P i 0)] with y hy_ne hy
  have hvol : volume.real (axisBox 0 (fun _ : Fin 1 ↦ y)) = y := by
    rw [volume_real_axisBox_zero (fun _ ↦ hy.1.le), Fin.prod_univ_one]
  have hcnt : (pointCount P (axisBox 0 (fun _ : Fin 1 ↦ y)) : ℝ) =
      (N : ℝ) - ∑ i : Fin N, ind i y := by
    rw [cast_pointCount_eq_sum_indicator,
      show (N : ℝ) = ∑ _ : Fin N, (1 : ℝ) by simp [Finset.sum_const, nsmul_eq_mul],
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hlt : P i 0 < y
    · have hmemB : P i ∈ axisBox 0 (fun _ : Fin 1 ↦ y) := mem_axisBox.mpr fun j ↦ by
        fin_cases j; exact ⟨(hP i).1, hlt⟩
      have hnot : y ∉ Set.Ioc (0 : ℝ) (P i 0) := fun h ↦ hlt.not_ge h.2
      simp [ind, hmemB, hnot]
    · have hnotB : P i ∉ axisBox 0 (fun _ : Fin 1 ↦ y) := fun h ↦ hlt (mem_axisBox.mp h 0).2
      have hmemIoc : y ∈ Set.Ioc (0 : ℝ) (P i 0) :=
        ⟨hy.1, (lt_of_le_of_ne (not_lt.mp hlt) (hy_ne i)).le⟩
      simp [ind, hnotB, hmemIoc]
  rw [localDiscrepancy_def, hcnt, hvol]; field_simp [hNpos.ne']; ring

private lemma eLpNorm_toReal_eq_rpow {f : ℝ → ℝ} {p : ℝ} (hp : 0 < p) {μ : Measure ℝ}
    (hf : AEStronglyMeasurable f μ) :
    (eLpNorm f (ENNReal.ofReal p) μ).toReal = (∫ y, |f y| ^ p ∂μ) ^ (1 / p) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact hp
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hp.le, ← ENNReal.toReal_rpow]
  congr 1
  have hint_eq : ∫ y, |f y| ^ p ∂μ =
      ENNReal.toReal (∫⁻ y, ENNReal.ofReal (|f y| ^ p) ∂μ) :=
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ by positivity)
      (hf.norm.aemeasurable.pow aemeasurable_const).aestronglyMeasurable
  rw [hint_eq]; congr 1; refine lintegral_congr fun y ↦ ?_
  rw [← Real.norm_eq_abs, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]

/-- General Hölder $L^p$--$L^q$ quadrature error bound in terms of `eLpNorm`:
for conjugate exponents $p, q \in (1, \infty)$ with $\frac{1}{p} + \frac{1}{q} = 1$,
$$\left|\int_0^1 f(x)\,dx - \frac{1}{N}\sum_{i=0}^{N-1} f(P_i(0))\right|
  \le \left\|\frac{\Delta(P, [0, \cdot))}{N}\right\|_{L^p(0, 1]} \|f'\|_{L^q(0, 1]}.$$ -/
theorem abs_integral_sub_avg_le_eLpNorm_mul {N : ℕ} (hN : 0 < N)
    {P : Fin N → Fin 1 → ℝ} (hP : ∀ i, P i 0 ∈ Set.Icc (0 : ℝ) 1)
    {f f' : ℝ → ℝ} (hderiv : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' x) x)
    {p q : ℝ} (hpq : p.HolderConjugate q)
    (hf' : MemLp f' (ENNReal.ofReal q) (volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    |(∫ x in (0 : ℝ)..1, f x) - (∑ i : Fin N, f (P i 0)) / (N : ℝ)| ≤
      (eLpNorm (fun y ↦ localDiscrepancy P (axisBox 0 fun _ ↦ y) / (N : ℝ))
        (ENNReal.ofReal p) (volume.restrict (Set.Ioc (0 : ℝ) 1))).toReal *
      (eLpNorm f' (ENNReal.ofReal q) (volume.restrict (Set.Ioc (0 : ℝ) 1))).toReal := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  let Δ : ℝ → ℝ := fun y ↦ localDiscrepancy P (axisBox 0 fun _ ↦ y) / (N : ℝ)
  have hμ_fin : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; simp⟩
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    simpa [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hpq.symm.lt.le
  have hint_f' : IntervalIntegrable f' volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr (hf'.integrable hq1)
  have hΔ_meas : AEStronglyMeasurable Δ μ :=
    (measurable_localDiscrepancy1D P).aestronglyMeasurable
  have hΔ_memLp : MemLp Δ (ENNReal.ofReal p) μ := by
    refine MemLp.of_bound hΔ_meas 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [Real.norm_eq_abs]
    exact (abs_localDiscrepancy1D_le_starDiscrepancy hN ⟨hy.1.le, hy.2⟩).trans
      (BracketingCover.starDiscrepancy_le_one P)
  have hholder := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq hpq hΔ_memLp hf'
  have hLHS : |(∫ x in (0 : ℝ)..1, f x) - (∑ i : Fin N, f (P i 0)) / (N : ℝ)| ≤
      ∫ y, ‖Δ y‖ * ‖f' y‖ ∂μ := by
    rw [integral_sub_avg_eq_integral_localDiscrepancy hN hP hderiv hint_f',
      intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    refine (norm_integral_le_integral_norm _ :
        ‖∫ y, Δ y * f' y ∂μ‖ ≤ ∫ y, ‖Δ y * f' y‖ ∂μ).trans_eq (integral_congr_ae ?_)
    exact Filter.Eventually.of_forall fun y ↦ norm_mul (Δ y) (f' y)
  rw [eLpNorm_toReal_eq_rpow hpq.pos hΔ_meas,
    eLpNorm_toReal_eq_rpow hpq.symm.pos hf'.aestronglyMeasurable]
  simp_rw [← Real.norm_eq_abs]
  exact hLHS.trans hholder

/-- Power-integral Hölder $L^p$--$L^q$ quadrature error bound for conjugate exponents
$p, q \in (1, \infty)$:
$$\left|\int_0^1 f(x)\,dx - \frac{1}{N}\sum_{i=0}^{N-1} f(P_i(0))\right|
  \le \left(\int_0^1 \left|\frac{\Delta(P, [0, y))}{N}\right|^p dy\right)^{1/p}
      \left(\int_0^1 |f'(y)|^q dy\right)^{1/q}.$$ -/
theorem abs_integral_sub_avg_le_rpow_mul {N : ℕ} (hN : 0 < N)
    {P : Fin N → Fin 1 → ℝ} (hP : ∀ i, P i 0 ∈ Set.Icc (0 : ℝ) 1)
    {f f' : ℝ → ℝ} (hderiv : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' x) x)
    {p q : ℝ} (hpq : p.HolderConjugate q)
    (hf' : MemLp f' (ENNReal.ofReal q) (volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    |(∫ x in (0 : ℝ)..1, f x) - (∑ i : Fin N, f (P i 0)) / (N : ℝ)| ≤
      (∫ y in (0 : ℝ)..1, |localDiscrepancy P (axisBox 0 fun _ ↦ y) / (N : ℝ)| ^ p) ^ (1 / p) *
        (∫ y in (0 : ℝ)..1, |f' y| ^ q) ^ (1 / q) := by
  have h1 := abs_integral_sub_avg_le_eLpNorm_mul hN hP hderiv hpq hf'
  rwa [eLpNorm_toReal_eq_rpow hpq.pos (measurable_localDiscrepancy1D P).aestronglyMeasurable,
    eLpNorm_toReal_eq_rpow hpq.symm.pos hf'.aestronglyMeasurable,
    ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
    ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at h1

/-- The $p = \infty, q = 1$ Koksma--Hlawka quadrature inequality for functions with an
interval-integrable derivative on $[0, 1]$:
$$\left|\int_0^1 f(x)\,dx - \frac{1}{N}\sum_{i=0}^{N-1} f(P_i(0))\right|
  \le \left(\int_0^1 |f'(y)|\,dy\right) d^*_\infty(P).$$ -/
theorem abs_integral_sub_avg_le_integral_abs_deriv_mul_starDiscrepancy {N : ℕ} (hN : 0 < N)
    {P : Fin N → Fin 1 → ℝ} (hP : ∀ i, P i 0 ∈ Set.Icc (0 : ℝ) 1)
    {f f' : ℝ → ℝ} (hderiv : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' x) x)
    (hint : IntervalIntegrable f' volume 0 1) :
    |(∫ x in (0 : ℝ)..1, f x) - (∑ i : Fin N, f (P i 0)) / (N : ℝ)| ≤
      (∫ y in (0 : ℝ)..1, |f' y|) * BracketingCover.starDiscrepancy P := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  let Δ : ℝ → ℝ := fun y ↦ localDiscrepancy P (axisBox 0 fun _ ↦ y) / (N : ℝ)
  have hi_Ioc : IntegrableOn f' (Set.Ioc (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint
  have hbound : Integrable (fun y ↦ BracketingCover.starDiscrepancy P * |f' y|) μ := by
    simpa only [Real.norm_eq_abs] using hi_Ioc.norm.const_mul (BracketingCover.starDiscrepancy P)
  have hae : ∀ᵐ y ∂μ, ‖Δ y * f' y‖ ≤ BracketingCover.starDiscrepancy P * |f' y| := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right
      (abs_localDiscrepancy1D_le_starDiscrepancy hN ⟨hy.1.le, hy.2⟩) (abs_nonneg _)
  have hprod : Integrable (fun y ↦ Δ y * f' y) μ :=
    hbound.mono' ((measurable_localDiscrepancy1D P).aestronglyMeasurable.mul
      hi_Ioc.aestronglyMeasurable) hae
  have hRHS : (∫ y in (0 : ℝ)..1, |f' y|) * BracketingCover.starDiscrepancy P =
      ∫ y in Set.Ioc (0 : ℝ) 1, BracketingCover.starDiscrepancy P * |f' y| := by
    rw [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1), mul_comm, integral_const_mul]
  rw [integral_sub_avg_eq_integral_localDiscrepancy hN hP hderiv hint,
    intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1), hRHS]
  exact (norm_integral_le_integral_norm _ :
      ‖∫ y in Set.Ioc (0 : ℝ) 1, Δ y * f' y‖ ≤
        ∫ y in Set.Ioc (0 : ℝ) 1, ‖Δ y * f' y‖).trans
    (setIntegral_mono_ae_restrict hprod.norm hbound hae)

/-! ### 4. Full One-Dimensional Koksma--Hlawka Inequality for Bounded Variation Functions -/

private lemma sublevel_eq_Icc_or_Ico {g : ℝ → ℝ} (hg : MonotoneOn g (Set.Icc 0 1)) {y : ℝ}
    (hy : y ∈ Set.Ioc (g 0) (g 1)) :
    let S := {x ∈ Set.Icc (0 : ℝ) 1 | g x < y}
    let t : ℝ := sSup S
    (t ∈ S → S = Set.Icc (0 : ℝ) t ∧ t < 1) ∧
      (t ∉ S → S = Set.Ico (0 : ℝ) t) ∧ t ∈ Set.Icc (0 : ℝ) 1 := by
  intro S t
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_le_one⟩, hy.1⟩
  have h1S : (1 : ℝ) ∉ S := fun h ↦ hy.2.not_gt h.2
  have hS_bdd : BddAbove S := ⟨1, fun x hx ↦ hx.1.2⟩
  have ht0 : 0 ≤ t := le_csSup hS_bdd h0S
  have ht1 : t ≤ 1 := csSup_le ⟨0, h0S⟩ fun x hx ↦ hx.1.2
  have hIco_sub : Set.Ico (0 : ℝ) t ⊆ S := fun x hx ↦ by
    obtain ⟨z, hzS, hxz⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ hx.2
    exact ⟨⟨hx.1, hx.2.le.trans ht1⟩, (hg ⟨hx.1, hx.2.le.trans ht1⟩ hzS.1 hxz.le).trans_lt hzS.2⟩
  have hS_sub_Icc : S ⊆ Set.Icc (0 : ℝ) t := fun x hx ↦ ⟨hx.1.1, le_csSup hS_bdd hx⟩
  refine ⟨fun htS ↦ ⟨Set.Subset.antisymm hS_sub_Icc fun x hx ↦
    ⟨⟨hx.1, hx.2.trans ht1⟩, (hg ⟨hx.1, hx.2.trans ht1⟩ htS.1 hx.2).trans_lt htS.2⟩,
    lt_of_le_of_ne ht1 fun h ↦ h1S (h ▸ htS)⟩, fun htS ↦
    Set.Subset.antisymm (fun x hx ↦
      ⟨hx.1.1, lt_of_le_of_ne (le_csSup hS_bdd hx) fun h ↦ htS (h ▸ hx)⟩) hIco_sub, ⟨ht0, ht1⟩⟩

private lemma abs_sub_card_mem_set_div_le_starDiscrepancy {N : ℕ} (hN : 0 < N)
    {P : Fin N → Fin 1 → ℝ} (hP : ∀ i, P i 0 ∈ Set.Icc (0 : ℝ) 1)
    {g : ℝ → ℝ} (hg : MonotoneOn g (Set.Icc 0 1)) {y : ℝ}
    (hy : y ∈ Set.Ioc (g 0) (g 1)) :
    let S := {x ∈ Set.Icc (0 : ℝ) 1 | g x < y}
    |((Finset.univ.filter fun i : Fin N ↦ P i 0 ∈ S).card : ℝ) / (N : ℝ) - volume.real S| ≤
      BracketingCover.starDiscrepancy P := by
  classical
  intro S
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hP0 : ∀ i, 0 ≤ P i 0 := fun i ↦ (hP i).1
  obtain ⟨hcase1, hcase2, ht0, ht1⟩ := sublevel_eq_Icc_or_Ico hg hy
  set t : ℝ := sSup S
  have hvol_eq : volume.real S = t := by
    by_cases htS : t ∈ S
    · have hs := (hcase1 htS).1; change S = Set.Icc 0 t at hs
      rw [hs, Real.volume_real_Icc_of_le ht0, sub_zero]
    · have hs := hcase2 htS; change S = Set.Ico 0 t at hs
      rw [hs, measureReal_def, Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr ht0),
        sub_zero]
  by_cases htS : t ∈ S
  · obtain ⟨hS_eq, ht_lt1⟩ := hcase1 htS
    change S = Set.Icc 0 t at hS_eq
    have hcnt_t_le : pointCount P (axisBox 0 fun _ ↦ t) ≤
        (Finset.univ.filter fun i : Fin N ↦ P i 0 ∈ S).card := by
      rw [pointCount_axisBox_finOne hP0]
      exact card_filter_le_of_imp fun i hi ↦ hS_eq ▸ ⟨hP0 i, hi.le⟩
    have hlo : -BracketingCover.starDiscrepancy P ≤
        ((Finset.univ.filter fun i : Fin N ↦ P i 0 ∈ S).card : ℝ) / (N : ℝ) - t := by
      have h1 := (abs_le.mp (abs_pointCount_div_sub_le_starDiscrepancy hN (P := P) ⟨ht0, ht1⟩)).1
      have hcast : (pointCount P (axisBox 0 fun _ ↦ t) : ℝ) / (N : ℝ) ≤
          ((Finset.univ.filter fun i : Fin N ↦ P i 0 ∈ S).card : ℝ) / (N : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hcnt_t_le) hNpos.le
      linarith
    let above : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ t < P i 0
    have hhi : ((Finset.univ.filter fun i : Fin N ↦ P i 0 ∈ S).card : ℝ) / (N : ℝ) - t ≤
        BracketingCover.starDiscrepancy P := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let u : ℝ := if h : above.Nonempty then
        min 1 (min (t + ε) ((t + above.inf' h fun i ↦ P i 0) / 2)) else min 1 (t + ε)
      have ht_lt_u : t < u := by
        dsimp only [u]; split_ifs with h
        · have hmin : t < above.inf' h fun i ↦ P i 0 :=
            (Finset.lt_inf'_iff h).mpr fun i hi ↦ (Finset.mem_filter.mp hi).2
          exact lt_min ht_lt1 (lt_min (by linarith) (by linarith))
        · exact lt_min ht_lt1 (by linarith)
      have hu_le : u ≤ t + ε := by
        dsimp only [u]; split_ifs with h
        · exact (min_le_right _ _).trans (min_le_left _ _)
        · exact min_le_right _ _
      have hu_mem : u ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨ht0.trans ht_lt_u.le, ?_⟩
        dsimp only [u]; split_ifs with h <;> exact min_le_left _ _
      have hcnt_u : pointCount P (axisBox 0 fun _ ↦ u) =
          (Finset.univ.filter fun i : Fin N ↦ P i 0 ∈ S).card := by
        rw [pointCount_axisBox_finOne hP0]
        refine card_filter_eq_of_iff fun i ↦ ?_
        have hmem_iff : P i 0 ∈ S ↔ P i 0 ∈ Set.Icc (0 : ℝ) t := by rw [hS_eq]
        rw [hmem_iff]
        refine ⟨fun hi ↦ ⟨hP0 i, ?_⟩, fun hi ↦ hi.2.trans_lt ht_lt_u⟩
        by_contra hnot; push Not at hnot
        have hi_ab : i ∈ above := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnot⟩
        have hne : above.Nonempty := ⟨i, hi_ab⟩
        have hinf : above.inf' hne (fun k ↦ P k 0) ≤ P i 0 := Finset.inf'_le _ hi_ab
        have hu_bound : u ≤ (t + above.inf' hne fun k ↦ P k 0) / 2 := by
          dsimp only [u]; rw [dite_eq_left_of_eq_true (eq_true hne)]
          exact (min_le_right _ _).trans (min_le_right _ _)
        have hmin : t < above.inf' hne fun k ↦ P k 0 :=
          (Finset.lt_inf'_iff hne).mpr fun k hk ↦ (Finset.mem_filter.mp hk).2
        linarith
      have h2 := (abs_le.mp (abs_pointCount_div_sub_le_starDiscrepancy hN (P := P) hu_mem)).2
      rw [hcnt_u] at h2; linarith
    rw [hvol_eq, abs_le]; exact ⟨hlo, hhi⟩
  · have hS_eq := hcase2 htS; change S = Set.Ico 0 t at hS_eq
    have hcnt_eq : (Finset.univ.filter fun i : Fin N ↦ P i 0 ∈ S).card =
        pointCount P (axisBox 0 fun _ ↦ t) := by
      rw [pointCount_axisBox_finOne hP0]
      exact card_filter_eq_of_iff fun i ↦ by
        have hmem_iff : P i 0 ∈ S ↔ P i 0 ∈ Set.Ico (0 : ℝ) t := by rw [hS_eq]
        rw [hmem_iff]
        exact ⟨fun hi ↦ hi.2, fun hi ↦ ⟨hP0 i, hi⟩⟩
    rw [hcnt_eq, hvol_eq]
    exact abs_pointCount_div_sub_le_starDiscrepancy hN (P := P) ⟨ht0, ht1⟩

private lemma monotoneOn_sub_avg_eq_layerCake {N : ℕ} (hN : 0 < N)
    {P : Fin N → Fin 1 → ℝ} (hP : ∀ i, P i 0 ∈ Set.Icc (0 : ℝ) 1)
    {g : ℝ → ℝ} (hg : MonotoneOn g (Set.Icc 0 1)) :
    ((∫ x in (0 : ℝ)..1, g x) - (∑ i : Fin N, g (P i 0)) / (N : ℝ) =
      ∫ y in Set.Ioc (g 0) (g 1),
        (((Finset.univ.filter fun i : Fin N ↦ P i 0 ∈ {x ∈ Set.Icc (0 : ℝ) 1 | g x < y}).card :
            ℝ) / (N : ℝ) -
          volume.real {x ∈ Set.Icc (0 : ℝ) 1 | g x < y})) ∧
      IntegrableOn (fun y ↦
        (((Finset.univ.filter fun i : Fin N ↦ P i 0 ∈ {x ∈ Set.Icc (0 : ℝ) 1 | g x < y}).card :
            ℝ) / (N : ℝ) -
          volume.real {x ∈ Set.Icc (0 : ℝ) 1 | g x < y}))
        (Set.Ioc (g 0) (g 1)) volume := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hg01 : g 0 ≤ g 1 := hg ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  let μx : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let μy : Measure ℝ := volume.restrict (Set.Ioc (g 0) (g 1))
  let F : ℝ × ℝ → ℝ := fun z ↦ if g z.1 < z.2 then 1 else 0
  obtain ⟨g₀, hg₀_meas, hg₀_ae⟩ := aemeasurable_restrict_of_monotoneOn measurableSet_Icc hg
  have hF_ae : F =ᵐ[μx.prod μy] fun z ↦ if g₀ z.1 < z.2 then (1 : ℝ) else 0 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp hg₀_ae] with z hz
    dsimp only [F]; rw [show g z.1 = g₀ z.1 from hz]
  have hF_aestr : AEStronglyMeasurable F (μx.prod μy) :=
    (Measurable.ite (measurableSet_lt (hg₀_meas.comp measurable_fst) measurable_snd)
      measurable_const measurable_const).aestronglyMeasurable.congr hF_ae.symm
  have hμ_fin : IsFiniteMeasure (μx.prod μy) := by
    have : IsFiniteMeasure μx := ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; simp⟩
    have : IsFiniteMeasure μy := ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; simp⟩
    infer_instance
  have hF_int : Integrable F (μx.prod μy) := Integrable.of_bound hF_aestr 1
    (Filter.Eventually.of_forall fun z ↦ by dsimp only [F]; split_ifs <;> norm_num)
  have hF_fubini : ∫ x in Set.Icc (0 : ℝ) 1, ∫ y in Set.Ioc (g 0) (g 1), F (x, y) =
      ∫ y in Set.Ioc (g 0) (g 1), ∫ x in Set.Icc (0 : ℝ) 1, F (x, y) := by
    rw [← integral_prod F hF_int, integral_prod_symm F hF_int]
  have hint_slice_x (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
      ∫ y in Set.Ioc (g 0) (g 1), F (x, y) = g 1 - g x := by
    have hgx0 : g 0 ≤ g x := hg ⟨le_rfl, zero_le_one⟩ hx hx.1
    have hgx1 : g x ≤ g 1 := hg hx ⟨zero_le_one, le_rfl⟩ hx.2
    have hcongr : Set.EqOn (fun y ↦ F (x, y))
        ((Set.Ioc (g x) (g 1)).indicator fun _ ↦ (1 : ℝ)) (Set.Ioc (g 0) (g 1)) := fun y hy ↦ by
      by_cases hlt : g x < y
      · simp [F, hlt, hy.2]
      · simp [F, hlt]
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr,
      setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_left hgx0),
      setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le hgx1]
  have hLHS : ∫ x in Set.Icc (0 : ℝ) 1, ∫ y in Set.Ioc (g 0) (g 1), F (x, y) =
      (g 1 - g 0) - ((∫ x in (0 : ℝ)..1, g x) - g 0) := by
    rw [setIntegral_congr_fun measurableSet_Icc hint_slice_x,
      integral_sub (integrableOn_const (hs := by rw [Real.volume_Icc]; simp))
        (hg.integrableOn_isCompact isCompact_Icc),
      setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (zero_le_one : (0 : ℝ) ≤ 1),
      sub_zero, one_mul, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    ring
  have hS_meas (y : ℝ) (hy : y ∈ Set.Ioc (g 0) (g 1)) :
      MeasurableSet {x ∈ Set.Icc (0 : ℝ) 1 | g x < y} := by
    obtain ⟨hc1, hc2, _⟩ := sublevel_eq_Icc_or_Ico hg hy
    by_cases htS : sSup {x ∈ Set.Icc (0 : ℝ) 1 | g x < y} ∈
        {x ∈ Set.Icc (0 : ℝ) 1 | g x < y}
    · rw [(hc1 htS).1]; exact measurableSet_Icc
    · rw [hc2 htS]; exact measurableSet_Ico
  have hslice_y (y : ℝ) (hy : y ∈ Set.Ioc (g 0) (g 1)) :
      ∫ x in Set.Icc (0 : ℝ) 1, F (x, y) =
        volume.real {x ∈ Set.Icc (0 : ℝ) 1 | g x < y} := by
    have hcongr : Set.EqOn (fun x ↦ F (x, y))
        ({x ∈ Set.Icc (0 : ℝ) 1 | g x < y}.indicator fun _ ↦ (1 : ℝ)) (Set.Icc (0 : ℝ) 1) :=
      fun x hx ↦ by
        by_cases hlt : g x < y
        · rw [Set.indicator_of_mem (⟨hx, hlt⟩ : x ∈ {w ∈ Set.Icc (0 : ℝ) 1 | g w < y})]
          simp [F, hlt]
        · rw [Set.indicator_of_notMem
            (fun (h : x ∈ {w ∈ Set.Icc (0 : ℝ) 1 | g w < y}) ↦ hlt h.2)]
          simp [F, hlt]
    rw [setIntegral_congr_fun measurableSet_Icc hcongr,
      setIntegral_indicator (hS_meas y hy),
      Set.inter_eq_right.mpr (fun _ (hx : _ ∈ {w ∈ Set.Icc (0 : ℝ) 1 | g w < y}) ↦ hx.1),
      setIntegral_const, smul_eq_mul, mul_one]
  have hRHS : ∫ y in Set.Ioc (g 0) (g 1), ∫ x in Set.Icc (0 : ℝ) 1, F (x, y) =
      ∫ y in Set.Ioc (g 0) (g 1), volume.real {x ∈ Set.Icc (0 : ℝ) 1 | g x < y} :=
    setIntegral_congr_fun measurableSet_Ioc hslice_y
  have hpt_congr (i : Fin N) : Set.EqOn
      (fun y ↦ ({x ∈ Set.Icc (0 : ℝ) 1 | g x < y}.indicator fun _ ↦ (1 : ℝ)) (P i 0))
      ((Set.Ioc (g (P i 0)) (g 1)).indicator fun _ ↦ (1 : ℝ)) (Set.Ioc (g 0) (g 1)) :=
    fun y hy ↦ by
      dsimp only
      by_cases hlt : g (P i 0) < y
      · rw [Set.indicator_of_mem (s := {x ∈ Set.Icc (0 : ℝ) 1 | g x < y}) ⟨hP i, hlt⟩,
          Set.indicator_of_mem (s := Set.Ioc (g (P i 0)) (g 1)) ⟨hlt, hy.2⟩]
      · rw [Set.indicator_of_notMem (s := {x ∈ Set.Icc (0 : ℝ) 1 | g x < y})
            (fun h ↦ hlt h.2),
          Set.indicator_of_notMem (s := Set.Ioc (g (P i 0)) (g 1)) (fun h ↦ hlt h.1)]
  have hint_pt (i : Fin N) : IntegrableOn
      (fun y ↦ ({x ∈ Set.Icc (0 : ℝ) 1 | g x < y}.indicator fun _ ↦ (1 : ℝ)) (P i 0))
      (Set.Ioc (g 0) (g 1)) volume :=
    ((integrableOn_const (hs := by rw [Real.volume_Ioc]; simp)).indicator
      measurableSet_Ioc).congr_fun (hpt_congr i).symm measurableSet_Ioc
  have hpt_layer (i : Fin N) :
      g 1 - g (P i 0) = ∫ y in Set.Ioc (g 0) (g 1),
        ({x ∈ Set.Icc (0 : ℝ) 1 | g x < y}.indicator fun _ ↦ (1 : ℝ)) (P i 0) := by
    have hgx0 : g 0 ≤ g (P i 0) := hg ⟨le_rfl, zero_le_one⟩ (hP i) (hP i).1
    have hgx1 : g (P i 0) ≤ g 1 := hg (hP i) ⟨zero_le_one, le_rfl⟩ (hP i).2
    rw [setIntegral_congr_fun measurableSet_Ioc (hpt_congr i),
      setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_left hgx0),
      setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le hgx1]
  have hcnt_sum (y : ℝ) :
      ((Finset.univ.filter fun i : Fin N ↦
        P i 0 ∈ {x ∈ Set.Icc (0 : ℝ) 1 | g x < y}).card : ℝ) =
      ∑ i : Fin N, ({x ∈ Set.Icc (0 : ℝ) 1 | g x < y}.indicator fun _ ↦ (1 : ℝ)) (P i 0) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : P i 0 ∈ {x ∈ Set.Icc (0 : ℝ) 1 | g x < y}
    · rw [Set.indicator_of_mem hi]; simp [hi.1.1, hi.1.2, hi.2]
    · rw [Set.indicator_of_notMem hi]
      have : ¬((0 ≤ P i 0 ∧ P i 0 ≤ 1) ∧ g (P i 0) < y) := fun h ↦ hi ⟨⟨h.1.1, h.1.2⟩, h.2⟩
      simp [this]
  have havg_layer : (g 1 - g 0) - ((∑ i : Fin N, g (P i 0)) / (N : ℝ) - g 0) =
      ∫ y in Set.Ioc (g 0) (g 1),
        ((Finset.univ.filter fun i : Fin N ↦ P i 0 ∈ {x ∈ Set.Icc (0 : ℝ) 1 | g x < y}).card :
          ℝ) / (N : ℝ) := by
    have hsum_id : (g 1 - g 0) - ((∑ i : Fin N, g (P i 0)) / (N : ℝ) - g 0) =
        (∑ i : Fin N, (g 1 - g (P i 0))) / (N : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hNpos.ne']; ring
    rw [hsum_id]; simp_rw [hpt_layer]
    rw [← integral_finsetSum _ (fun i _ ↦ hint_pt i), ← integral_div]
    exact setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ by rw [hcnt_sum y]
  have hint_vol : IntegrableOn (fun y ↦ volume.real {x ∈ Set.Icc (0 : ℝ) 1 | g x < y})
      (Set.Ioc (g 0) (g 1)) volume := by
    have h_fub : IntegrableOn (fun y ↦ ∫ x in Set.Icc (0 : ℝ) 1, F (x, y))
        (Set.Ioc (g 0) (g 1)) volume := hF_int.swap.integral_prod_left
    exact h_fub.congr_fun (fun y hy ↦ hslice_y y hy) measurableSet_Ioc
  have hint_cnt : IntegrableOn
      (fun y ↦ ((Finset.univ.filter fun i : Fin N ↦ P i 0 ∈
        {x ∈ Set.Icc (0 : ℝ) 1 | g x < y}).card : ℝ) / (N : ℝ))
      (Set.Ioc (g 0) (g 1)) volume := by
    have h_eq : (fun y ↦ ((Finset.univ.filter fun i : Fin N ↦ P i 0 ∈
        {x ∈ Set.Icc (0 : ℝ) 1 | g x < y}).card : ℝ) / (N : ℝ)) =
        fun y ↦ (∑ i : Fin N,
          ({x ∈ Set.Icc (0 : ℝ) 1 | g x < y}.indicator fun _ ↦ (1 : ℝ)) (P i 0)) / (N : ℝ) :=
      funext fun y ↦ by rw [hcnt_sum y]
    rw [h_eq]
    exact (integrable_finsetSum Finset.univ (fun i _ ↦ hint_pt i)).div_const _
  refine ⟨?_, hint_cnt.sub hint_vol⟩
  calc (∫ x in (0 : ℝ)..1, g x) - (∑ i : Fin N, g (P i 0)) / (N : ℝ)
      = ((g 1 - g 0) - ((∑ i : Fin N, g (P i 0)) / (N : ℝ) - g 0)) -
          ((g 1 - g 0) - ((∫ x in (0 : ℝ)..1, g x) - g 0)) := by ring
    _ = (∫ y in Set.Ioc (g 0) (g 1),
          ((Finset.univ.filter fun i : Fin N ↦ P i 0 ∈
            {x ∈ Set.Icc (0 : ℝ) 1 | g x < y}).card : ℝ) / (N : ℝ)) -
          ∫ y in Set.Ioc (g 0) (g 1), volume.real {x ∈ Set.Icc (0 : ℝ) 1 | g x < y} := by
        rw [havg_layer, ← hLHS, hF_fubini, hRHS]
    _ = _ := (integral_sub hint_cnt hint_vol).symm

private lemma abs_integral_sub_avg_le_of_monotoneOn {N : ℕ} (hN : 0 < N)
    {P : Fin N → Fin 1 → ℝ} (hP : ∀ i, P i 0 ∈ Set.Icc (0 : ℝ) 1)
    {g : ℝ → ℝ} (hg : MonotoneOn g (Set.Icc 0 1)) :
    |(∫ x in (0 : ℝ)..1, g x) - (∑ i : Fin N, g (P i 0)) / (N : ℝ)| ≤
      (g 1 - g 0) * BracketingCover.starDiscrepancy P := by
  have hg01 : g 0 ≤ g 1 := hg ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hRHS : (g 1 - g 0) * BracketingCover.starDiscrepancy P =
      ∫ _ in Set.Ioc (g 0) (g 1), BracketingCover.starDiscrepancy P := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hg01]
  obtain ⟨h_eq, hint⟩ := monotoneOn_sub_avg_eq_layerCake hN hP hg
  rw [h_eq, hRHS]
  refine (norm_integral_le_integral_norm _ :
      ‖∫ y in Set.Ioc (g 0) (g 1),
          (((Finset.univ.filter fun i : Fin N ↦ P i 0 ∈
              {x ∈ Set.Icc (0 : ℝ) 1 | g x < y}).card : ℝ) / (N : ℝ) -
            volume.real {x ∈ Set.Icc (0 : ℝ) 1 | g x < y})‖ ≤
        ∫ y in Set.Ioc (g 0) (g 1),
          ‖(((Finset.univ.filter fun i : Fin N ↦ P i 0 ∈
              {x ∈ Set.Icc (0 : ℝ) 1 | g x < y}).card : ℝ) / (N : ℝ) -
            volume.real {x ∈ Set.Icc (0 : ℝ) 1 | g x < y})‖).trans ?_
  refine setIntegral_mono_on_ae hint.norm (integrableOn_const (hs := by
    rw [Real.volume_Ioc]; simp)) measurableSet_Ioc ?_
  filter_upwards with y hy
  rw [Real.norm_eq_abs]
  exact abs_sub_card_mem_set_div_le_starDiscrepancy hN hP hg hy

/-- **One-dimensional Koksma--Hlawka inequality** for arbitrary functions of bounded variation on
$[0, 1]$: if $f : \mathbb{R} \to \mathbb{R}$ has bounded variation on $[0, 1]$ and
$P_0, \dots, P_{N-1} \in [0, 1]^1$ ($N \ge 1$), then
$$\left|\int_0^1 f(x)\,dx - \frac{1}{N}\sum_{i=0}^{N-1} f(P_i(0))\right|
  \le V_0^1(f)\, d^*_\infty(P).$$ -/
theorem abs_integral_sub_avg_le_eVariationOn_mul_starDiscrepancy {N : ℕ} (hN : 0 < N)
    {P : Fin N → Fin 1 → ℝ} (hP : ∀ i, P i 0 ∈ Set.Icc (0 : ℝ) 1)
    {f : ℝ → ℝ} (hf : BoundedVariationOn f (Set.Icc 0 1)) :
    |(∫ x in (0 : ℝ)..1, f x) - (∑ i : Fin N, f (P i 0)) / (N : ℝ)| ≤
      (eVariationOn f (Set.Icc 0 1)).toReal * BracketingCover.starDiscrepancy P := by
  obtain ⟨p, q, hp, hq, hfpq, hvar⟩ :=
    hf.locallyBoundedVariationOn.exists_monotoneOn_sub_monotoneOn'
  have hp_int : IntervalIntegrable p volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
      (hp.integrableOn_isCompact isCompact_Icc)
  have hq_int : IntervalIntegrable q volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
      (hq.integrableOn_isCompact isCompact_Icc)
  have hsplit : (∫ x in (0 : ℝ)..1, f x) - (∑ i : Fin N, f (P i 0)) / (N : ℝ) =
      ((∫ x in (0 : ℝ)..1, p x) - (∑ i : Fin N, p (P i 0)) / (N : ℝ)) -
        ((∫ x in (0 : ℝ)..1, q x) - (∑ i : Fin N, q (P i 0)) / (N : ℝ)) := by
    rw [show f = fun x ↦ p x - q x from hfpq, intervalIntegral.integral_sub hp_int hq_int,
      Finset.sum_sub_distrib, sub_div]
    ring
  have hvar01 : (p 1 - p 0) + (q 1 - q 0) = (eVariationOn f (Set.Icc 0 1)).toReal := by
    have h1 := hvar 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩
    rwa [variationOnFromTo.eq_of_le f (Set.Icc 0 1) zero_le_one, Set.inter_self] at h1
  calc |(∫ x in (0 : ℝ)..1, f x) - (∑ i : Fin N, f (P i 0)) / (N : ℝ)|
      = |((∫ x in (0 : ℝ)..1, p x) - (∑ i : Fin N, p (P i 0)) / (N : ℝ)) -
          ((∫ x in (0 : ℝ)..1, q x) - (∑ i : Fin N, q (P i 0)) / (N : ℝ))| := by rw [hsplit]
    _ ≤ |(∫ x in (0 : ℝ)..1, p x) - (∑ i : Fin N, p (P i 0)) / (N : ℝ)| +
          |(∫ x in (0 : ℝ)..1, q x) - (∑ i : Fin N, q (P i 0)) / (N : ℝ)| := abs_sub _ _
    _ ≤ (p 1 - p 0) * BracketingCover.starDiscrepancy P +
          (q 1 - q 0) * BracketingCover.starDiscrepancy P :=
        add_le_add (abs_integral_sub_avg_le_of_monotoneOn hN hP hp)
          (abs_integral_sub_avg_le_of_monotoneOn hN hP hq)
    _ = ((p 1 - p 0) + (q 1 - q 0)) * BracketingCover.starDiscrepancy P := by ring
    _ = (eVariationOn f (Set.Icc 0 1)).toReal * BracketingCover.starDiscrepancy P := by
        rw [hvar01]

/-- Any function `f : ℝ → ℝ` with an interval-integrable derivative `f'` on `[0, 1]` has bounded
variation on `[0, 1]`, with `(eVariationOn f (Icc 0 1)).toReal ≤ ∫ y in (0 : ℝ)..1, |f' y|`. -/
theorem boundedVariationOn_of_hasDerivAt {f f' : ℝ → ℝ}
    (hderiv : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' x) x)
    (hint : IntervalIntegrable f' volume 0 1) :
    BoundedVariationOn f (Set.Icc 0 1) ∧
      (eVariationOn f (Set.Icc 0 1)).toReal ≤ ∫ y in (0 : ℝ)..1, |f' y| := by
  have hint_norm : IntervalIntegrable (fun y ↦ |f' y|) volume 0 1 := hint.norm
  have hseg {s u : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) 1) (hsu : s ≤ u) :
      edist (f u) (f s) ≤ ENNReal.ofReal (∫ y in s..u, |f' y|) := by
    have hsub : Set.uIcc s u ⊆ Set.Icc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le hsu]; exact Set.Icc_subset_Icc hs.1 hu.2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx ↦ hderiv x (hsub hx))
      (hint.mono_set (by simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hsub))
    rw [eDist_eq_eNorm_sub, ← hftc, Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (by
      rw [← Real.norm_eq_abs]; exact intervalIntegral.norm_integral_le_integral_norm hsu)
  have hle_ofReal :
      eVariationOn f (Set.Icc 0 1) ≤ ENNReal.ofReal (∫ y in (0 : ℝ)..1, |f' y|) := by
    rw [eVariationOn.eVariationOn_eq_strictMonoOn]
    refine iSup_le fun ⟨n, u, hu_smono, hu_mem⟩ ↦ ?_
    have hu_mono : MonotoneOn u (Set.Iic n) := hu_smono.monotoneOn
    have hsum_le : ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) ≤
        ENNReal.ofReal (∑ i ∈ Finset.range n, ∫ y in u i..u (i + 1), |f' y|) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun i hi ↦ intervalIntegral.integral_nonneg (hu_mono
          (Set.mem_Iic.mpr (by have := Finset.mem_range.mp hi; omega))
          (Set.mem_Iic.mpr (by have := Finset.mem_range.mp hi; omega)) (Nat.le_succ i))
        fun _ _ ↦ abs_nonneg _]
      exact Finset.sum_le_sum fun i hi ↦
        hseg (hu_mem i (Set.mem_Iic.mpr (by have := Finset.mem_range.mp hi; omega)))
          (hu_mem (i + 1) (Set.mem_Iic.mpr (by have := Finset.mem_range.mp hi; omega)))
          (hu_mono (Set.mem_Iic.mpr (by have := Finset.mem_range.mp hi; omega))
            (Set.mem_Iic.mpr (by have := Finset.mem_range.mp hi; omega)) (Nat.le_succ i))
    refine hsum_le.trans (ENNReal.ofReal_le_ofReal ?_)
    have hsub_u (k : ℕ) (hk : k ≤ n) :
        ∑ i ∈ Finset.range k, ∫ y in u i..u (i + 1), |f' y| = ∫ y in u 0..u k, |f' y| := by
      induction k with
      | zero => simp
      | succ k ih =>
        have hsub0k : Set.uIcc (u 0) (u k) ⊆ Set.Icc (0 : ℝ) 1 := by
          rw [Set.uIcc_of_le (hu_mono (Set.mem_Iic.mpr (Nat.zero_le n))
            (Set.mem_Iic.mpr (by omega)) (Nat.zero_le k))]
          exact Set.Icc_subset_Icc (hu_mem 0 (Set.mem_Iic.mpr (Nat.zero_le n))).1
            (hu_mem k (Set.mem_Iic.mpr (by omega))).2
        have hsubkk1 : Set.uIcc (u k) (u (k + 1)) ⊆ Set.Icc (0 : ℝ) 1 := by
          rw [Set.uIcc_of_le (hu_mono (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr hk)
            (Nat.le_succ k))]
          exact Set.Icc_subset_Icc (hu_mem k (Set.mem_Iic.mpr (by omega))).1
            (hu_mem (k + 1) (Set.mem_Iic.mpr hk)).2
        rw [Finset.sum_range_succ, ih (by omega), intervalIntegral.integral_add_adjacent_intervals
          (hint_norm.mono_set (by
            simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hsub0k))
          (hint_norm.mono_set (by
            simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hsubkk1))]
    rw [hsub_u n le_rfl, intervalIntegral.integral_of_le (hu_mono
        (Set.mem_Iic.mpr (Nat.zero_le n)) (Set.mem_Iic.mpr le_rfl) (Nat.zero_le n)),
      intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    have h0n : Set.Ioc (u 0) (u n) ⊆ Set.Ioc (0 : ℝ) 1 :=
      Set.Ioc_subset_Ioc (hu_mem 0 (Set.mem_Iic.mpr (Nat.zero_le n))).1
        (hu_mem n (Set.mem_Iic.mpr le_rfl)).2
    have hi_Ioc : IntegrableOn (fun y ↦ |f' y|) (Set.Ioc (0 : ℝ) 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint_norm
    exact setIntegral_mono_set hi_Ioc (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Filter.EventuallySubset.of_subset h0n)
  exact ⟨ne_of_lt (hle_ofReal.trans_lt ENNReal.ofReal_lt_top),
    ENNReal.toReal_le_of_le_ofReal
      (intervalIntegral.integral_nonneg (zero_le_one : (0 : ℝ) ≤ 1) fun _ _ ↦ abs_nonneg _)
      hle_ofReal⟩

/-- Comparison corollary: when `f` has an interval-integrable derivative `f'` on `[0, 1]`,
`abs_integral_sub_avg_le_eVariationOn_mul_starDiscrepancy` implies the derivative bound
`abs_integral_sub_avg_le_integral_abs_deriv_mul_starDiscrepancy` via total variation. -/
theorem eVariationOn_le_integral_abs_deriv {f f' : ℝ → ℝ}
    (hderiv : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' x) x)
    (hint : IntervalIntegrable f' volume 0 1) :
    (eVariationOn f (Set.Icc 0 1)).toReal ≤ ∫ y in (0 : ℝ)..1, |f' y| :=
  (boundedVariationOn_of_hasDerivAt hderiv hint).2

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

/-- Exact star discrepancy witness: the ideal one-dimensional midpoint grid
$x_j = \frac{2j + 1}{2N}$ ($N \ge 1$) achieves star discrepancy $d^*_\infty(P) = \frac{1}{2N}$. -/
theorem starDiscrepancy_finOne_midpointGrid {N : ℕ} (hN : 0 < N) :
    BracketingCover.starDiscrepancy
      (fun (j : Fin N) (_ : Fin 1) ↦ (2 * (j.val : ℝ) + 1) / (2 * (N : ℝ))) =
      1 / (2 * (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let x : Fin N → ℝ := fun j ↦ (2 * (j.val : ℝ) + 1) / (2 * (N : ℝ))
  have hx0 : ∀ j, 0 ≤ x j := fun j ↦ by dsimp only [x]; positivity
  have hx1 : ∀ j, x j ≤ 1 := fun j ↦ by
    dsimp only [x]; rw [div_le_one (by positivity)]
    have hjN : (j.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast j.isLt
    linarith
  have hxMono : Monotone x := fun i j hij ↦ by
    dsimp only [x]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hij' : (i.val : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast hij
    linarith
  rw [starDiscrepancy_finOne_eq hN hx0 hx1 hxMono]
  have h0 : Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩
      (fun j : Fin N ↦ |x j - (2 * (j.val : ℝ) + 1) / (2 * (N : ℝ))|) = 0 := by
    have hzero : ∀ j ∈ (Finset.univ : Finset (Fin N)),
        |x j - (2 * (j.val : ℝ) + 1) / (2 * (N : ℝ))| = (0 : ℝ) := fun j _ ↦ by simp [x]
    rw [Finset.sup'_congr (s := (Finset.univ : Finset (Fin N))) (t := Finset.univ)
      ⟨⟨0, hN⟩, Finset.mem_univ _⟩ rfl hzero, Finset.sup'_const]
  rw [h0, add_zero]

/-- Sharpness witness for the one-dimensional Koksma--Hlawka inequality: for $f(x) = x$ on
$[0, 1]$ ($V_0^1(f) = 1$) and the $1$-point configuration $P = (0)$ ($d^*_\infty(P) = 1$), the
quadrature error equals $1/2$ and the Koksma--Hlawka upper bound equals $1$. -/
theorem abs_integral_sub_avg_id_singleton_zero :
    |(∫ x in (0 : ℝ)..1, (x : ℝ)) -
        (∑ i : Fin 1, (fun (_ : Fin 1) (_ : Fin 1) ↦ (0 : ℝ)) i 0) / (1 : ℝ)| = 1 / 2 ∧
      (eVariationOn (fun x : ℝ ↦ x) (Set.Icc 0 1)).toReal *
        BracketingCover.starDiscrepancy (fun (_ : Fin 1) (_ : Fin 1) ↦ (0 : ℝ)) = 1 := by
  constructor
  · have hid : ∫ x in (0 : ℝ)..1, (x : ℝ) = 1 / 2 := by simp
    rw [hid]; norm_num
  · have hvar : (eVariationOn (fun x : ℝ ↦ x) (Set.Icc 0 1)).toReal = 1 := by
      rw [show (fun x : ℝ ↦ x) = id from rfl, eVariationOn_id_Icc, sub_zero]
      simp
    have hdisc : BracketingCover.starDiscrepancy (fun (_ : Fin 1) (_ : Fin 1) ↦ (0 : ℝ)) = 1 := by
      rw [starDiscrepancy_finOne_eq one_pos (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)
        (fun _ _ _ ↦ le_rfl)]
      norm_num
    rw [hvar, hdisc, mul_one]

/-- Exact equality witness for the one-dimensional Koksma--Hlawka inequality: for the monotone
step function $f = \mathbf{1}_{[1/2, 1]}$ ($V_0^1(f) = 1$) and the $1$-point configuration
$P = (1/2)$ ($d^*_\infty(P) = 1/2$), both sides equal $1/2$. -/
theorem koksmaHlawka_equality_witness :
    let f : ℝ → ℝ := (Set.Ici (1 / 2 : ℝ)).indicator (1 : ℝ → ℝ)
    let P : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1 / 2
    |(∫ x in (0 : ℝ)..1, f x) - (∑ i : Fin 1, f (P i 0)) / (1 : ℝ)| =
      (eVariationOn f (Set.Icc 0 1)).toReal * BracketingCover.starDiscrepancy P := by
  intro f P
  have hf_eq : f = (Set.Ici (1 / 2 : ℝ)).indicator fun _ ↦ (1 : ℝ) := rfl
  have hf_mono : MonotoneOn f (Set.Icc 0 1) := fun a _ b _ hab ↦ by
    rw [hf_eq]
    by_cases ha : (1 / 2 : ℝ) ≤ a
    · rw [Set.indicator_of_mem ha, Set.indicator_of_mem (ha.trans hab)]
    · by_cases hb : (1 / 2 : ℝ) ≤ b
      · rw [Set.indicator_of_notMem ha, Set.indicator_of_mem hb]; norm_num
      · rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem hb]
  have hf_int : (∫ x in (0 : ℝ)..1, f x) = 1 / 2 := by
    rw [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1), hf_eq,
      setIntegral_indicator measurableSet_Ici]
    have hsub : Set.Ioc (0 : ℝ) 1 ∩ Set.Ici (1 / 2 : ℝ) = Set.Icc (1 / 2 : ℝ) 1 := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_Icc]
      exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨by linarith [h.1], h.2⟩, h.1⟩⟩
    rw [hsub, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc_of_le (by norm_num)]
    norm_num
  have hvar : (eVariationOn f (Set.Icc 0 1)).toReal = 1 := by
    have heq := hf_mono.eVariationOn_eq (a := (0 : ℝ)) (b := (1 : ℝ))
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    rw [Set.inter_self] at heq
    have hf0 : f 0 = 0 := by simp [f]
    have hf1 : f 1 = 1 := by simp [f]; norm_num
    rw [heq, hf1, hf0, sub_zero]; simp
  have hfP : f (P 0 0) = 1 := by simp [f, P]
  have hdisc : BracketingCover.starDiscrepancy P = 1 / 2 :=
    BracketingCover.starDiscrepancy_singleton_half
  rw [hf_int, Finset.univ_unique, Finset.sum_singleton, hfP, hvar, hdisc]
  norm_num

end NumberTheory.Discrepancy
