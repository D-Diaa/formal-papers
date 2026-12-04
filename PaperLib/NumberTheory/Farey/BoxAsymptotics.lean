module

public import PaperLib.NumberTheory.Farey.NeighborMeasure

import PaperLib.Algebra.BigOperators.ByParts
import PaperLib.NumberTheory.Farey.ModularHyperbola
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Quantitative Box Discrepancy and Subinterval Asymptotics for Farey Neighbors

This module establishes the Boca--Cobeli--Zaharescu (2000) quantitative box-counting discrepancy
and subinterval counting asymptotics for normalized consecutive Farey denominator pairs
$\varpi_Q(r) = (q(r) / Q, q(\sigma_Q(r)) / Q)$ over arbitrary subintervals
$[\alpha, \beta], [\alpha, \beta) \subseteq [0, 1]$:

- **Box-counting finsets and cardinalities**: `Rat.fareyNeighborBoxFinset` and
  `Rat.fareyNeighborBoxCard` counting fractions $r \in \mathcal{F}_{[0, 1)}(Q; I)$ with
  $\varpi_Q(r) \in R$, with membership, monotonicity, unit-square, and measure-bridge APIs;
- **Tonelli evaluation on half-open rectangles**:
  `MeasureTheory.fareyTriangleMeasure_real_Ioc_prod_Ioc` and
  `MeasureTheory.fareyTriangleMeasure_Ioc_prod_Ioc` identifying
  $m((u_1, v_1] \times (u_2, v_2])$ with
  $2 \int_{u_1}^{v_1} \max(0, \min(1, v_2) - \max(1 - t, u_2))\,dt$;
- **Quantitative BCZ box discrepancy**: $q$-fiber bijection to `Int.hyperbolaBoxFinset`, combined
  with the sharp logarithmic modular hyperbola discrepancy
  (`Int.abs_hyperbolaBoxCard_neg_one_sub_le_log`) and summed divisor-moment bound
  (`Nat.sum_Icc_card_divisors_sq_mul_sqrt_mul_log_add_one_sq_le_mul_sqrt`),
  giving `Rat.abs_fareyNeighborBoxCard_sub_le` with error $O(Q^{3/2} (\log Q + 1)^6)$;
- **Sub-box and subinterval counting limits**: `Rat.tendsto_fareyNeighborBoxCard_div_sq`,
  `Rat.tendsto_fareySubintervalCount_Icc_div_sq`,
  `Rat.tendsto_fareyClosedSubintervalCount_Icc_div_sq`,
  `Rat.tendsto_fareySubintervalCount_Ico_div_sq`, and
  `Rat.tendsto_fareyClosedSubintervalCount_Ico_div_sq`.

## Main declarations

- `Rat.fareyNeighborBoxFinset`, `Rat.fareyNeighborBoxCard`
- `MeasureTheory.fareyNeighborMeasure_real_eq_fareyNeighborBoxCard_div`,
  `MeasureTheory.fareyTriangleMeasure_real_Ioc_prod_Ioc`,
  `MeasureTheory.fareyTriangleMeasure_Ioc_prod_Ioc`
- `Rat.abs_fareyNeighborBoxCard_sub_le`, `Rat.tendsto_fareyNeighborBoxCard_div_sq`
- `Rat.tendsto_fareySubintervalCount_Icc_div_sq`,
  `Rat.tendsto_fareyClosedSubintervalCount_Icc_div_sq`,
  `Rat.tendsto_fareySubintervalCount_Ico_div_sq`,
  `Rat.tendsto_fareyClosedSubintervalCount_Ico_div_sq`
-/

@[expose] public section

open scoped ENNReal NNReal BoundedContinuousFunction Topology

namespace Rat

/-! ### Box-Counting Finsets and Cardinalities -/

/-- Half-open subinterval Farey box finset
$\{r \in \mathcal{F}_{[0, 1)}(Q; I) : \varpi_Q(r) \in R\}$. -/
noncomputable def fareyNeighborBoxFinset (Q : ℕ) (I : Set ℝ) (R : Set (ℝ × ℝ)) : Finset ℚ := by
  classical
  exact (fareyHalfOpenSlice Q I).filter fun (r : ℚ) ↦ fareyDenPair Q r ∈ R

/-- Definitional unfolding of `Rat.fareyNeighborBoxFinset`. -/
lemma fareyNeighborBoxFinset_def (Q : ℕ) (I : Set ℝ) (R : Set (ℝ × ℝ)) :
    fareyNeighborBoxFinset Q I R =
      (by classical exact (fareyHalfOpenSlice Q I).filter fun (r : ℚ) ↦ fareyDenPair Q r ∈ R) :=
  rfl

/-- Membership characterization for `Rat.fareyNeighborBoxFinset`. -/
@[simp, grind =]
lemma mem_fareyNeighborBoxFinset {Q : ℕ} {I : Set ℝ} {R : Set (ℝ × ℝ)} {r : ℚ} :
    r ∈ fareyNeighborBoxFinset Q I R ↔
      r ∈ fareyHalfOpenSlice Q I ∧ fareyDenPair Q r ∈ R := by
  classical
  change r ∈ (fareyHalfOpenSlice Q I).filter (fun (s : ℚ) ↦ fareyDenPair Q s ∈ R) ↔ _
  exact Finset.mem_filter

/-- At order $Q = 0$, `Rat.fareyNeighborBoxFinset` is empty. -/
@[simp, grind =]
lemma fareyNeighborBoxFinset_zero_left (I : Set ℝ) (R : Set (ℝ × ℝ)) :
    fareyNeighborBoxFinset 0 I R = ∅ := by ext; simp

/-- Over $\emptyset \subseteq \mathbb{R}$, `Rat.fareyNeighborBoxFinset` is empty. -/
@[simp, grind =]
lemma fareyNeighborBoxFinset_empty_mid (Q : ℕ) (R : Set (ℝ × ℝ)) :
    fareyNeighborBoxFinset Q ∅ R = ∅ := by ext; simp

/-- Over $\emptyset \subseteq \mathbb{R}^2$, `Rat.fareyNeighborBoxFinset` is empty. -/
@[simp, grind =]
lemma fareyNeighborBoxFinset_empty_right (Q : ℕ) (I : Set ℝ) :
    fareyNeighborBoxFinset Q I ∅ = ∅ := by ext; simp

/-- Over $\mathbb{R}^2$, `Rat.fareyNeighborBoxFinset` equals `Rat.fareyHalfOpenSlice Q I`. -/
@[simp, grind =]
lemma fareyNeighborBoxFinset_univ_right (Q : ℕ) (I : Set ℝ) :
    fareyNeighborBoxFinset Q I Set.univ = fareyHalfOpenSlice Q I := by ext; simp

/-- Every element of `Rat.fareyNeighborBoxFinset Q I R` belongs to `Rat.fareyHalfOpenSlice Q I`. -/
lemma fareyNeighborBoxFinset_subset_fareyHalfOpenSlice (Q : ℕ) (I : Set ℝ) (R : Set (ℝ × ℝ)) :
    fareyNeighborBoxFinset Q I R ⊆ fareyHalfOpenSlice Q I := fun _ hr ↦
  (mem_fareyNeighborBoxFinset.mp hr).1

/-- Monotonicity of `Rat.fareyNeighborBoxFinset Q · R` in the interval $I \subseteq \mathbb{R}$. -/
lemma fareyNeighborBoxFinset_mono_set {Q : ℕ} {I J : Set ℝ} (hIJ : I ⊆ J) (R : Set (ℝ × ℝ)) :
    fareyNeighborBoxFinset Q I R ⊆ fareyNeighborBoxFinset Q J R := fun _ hr ↦
  mem_fareyNeighborBoxFinset.mpr ⟨fareyHalfOpenSlice_mono Q hIJ
    (mem_fareyNeighborBoxFinset.mp hr).1, (mem_fareyNeighborBoxFinset.mp hr).2⟩

/-- Monotonicity of `Rat.fareyNeighborBoxFinset Q I ·` in the target box
$R \subseteq \mathbb{R}^2$. -/
lemma fareyNeighborBoxFinset_mono_box {Q : ℕ} {I : Set ℝ} {R S : Set (ℝ × ℝ)} (hRS : R ⊆ S) :
    fareyNeighborBoxFinset Q I R ⊆ fareyNeighborBoxFinset Q I S := fun _ hr ↦
  mem_fareyNeighborBoxFinset.mpr ⟨(mem_fareyNeighborBoxFinset.mp hr).1,
    hRS (mem_fareyNeighborBoxFinset.mp hr).2⟩

/-- Targeting `MeasureTheory.fareyTriangle` captures the full half-open slice
`Rat.fareyHalfOpenSlice Q I`. -/
lemma fareyNeighborBoxFinset_fareyTriangle (Q : ℕ) (I : Set ℝ) :
    fareyNeighborBoxFinset Q I MeasureTheory.fareyTriangle = fareyHalfOpenSlice Q I := by
  ext r; rw [mem_fareyNeighborBoxFinset]
  refine ⟨And.left, fun hr ↦ ⟨hr, ?_⟩⟩
  rcases Nat.eq_zero_or_pos Q with rfl | hQ
  · simp at hr
  · exact fareyDenPair_mem_fareyTriangle hQ
      (fareyHalfOpenFinset_subset_fareyFinset Q (mem_fareyHalfOpenSlice.mp hr).1)

/-- Targeting $(0, 1] \times (0, 1]$ captures the full half-open slice
`Rat.fareyHalfOpenSlice Q I`. -/
lemma fareyNeighborBoxFinset_Ioc_prod_Ioc_unit (Q : ℕ) (I : Set ℝ) :
    fareyNeighborBoxFinset Q I (Set.Ioc 0 1 ×ˢ Set.Ioc 0 1) = fareyHalfOpenSlice Q I := by
  ext r; rw [mem_fareyNeighborBoxFinset]
  refine ⟨fun h ↦ h.1, fun hr ↦ ⟨hr, ?_⟩⟩
  rcases Nat.eq_zero_or_pos Q with rfl | hQ
  · simp at hr
  · exact fareyDenPair_mem_Ioc_prod_Ioc hQ
      (fareyHalfOpenFinset_subset_fareyFinset Q (mem_fareyHalfOpenSlice.mp hr).1)

/-- Cardinality $\#\{r \in \mathcal{F}_{[0, 1)}(Q; I) : \varpi_Q(r) \in R\}$ of
`Rat.fareyNeighborBoxFinset`. -/
noncomputable def fareyNeighborBoxCard (Q : ℕ) (I : Set ℝ) (R : Set (ℝ × ℝ)) : ℕ :=
  (fareyNeighborBoxFinset Q I R).card

/-- Definitional unfolding of `Rat.fareyNeighborBoxCard`. -/
lemma fareyNeighborBoxCard_def (Q : ℕ) (I : Set ℝ) (R : Set (ℝ × ℝ)) :
    fareyNeighborBoxCard Q I R = (fareyNeighborBoxFinset Q I R).card := rfl

/-- At order $Q = 0$, `Rat.fareyNeighborBoxCard` vanishes. -/
@[simp, grind =]
lemma fareyNeighborBoxCard_zero_left (I : Set ℝ) (R : Set (ℝ × ℝ)) :
    fareyNeighborBoxCard 0 I R = 0 := by simp [fareyNeighborBoxCard_def]

/-- Over $\emptyset \subseteq \mathbb{R}$, `Rat.fareyNeighborBoxCard` vanishes. -/
@[simp, grind =]
lemma fareyNeighborBoxCard_empty_mid (Q : ℕ) (R : Set (ℝ × ℝ)) :
    fareyNeighborBoxCard Q ∅ R = 0 := by simp [fareyNeighborBoxCard_def]

/-- Over $\emptyset \subseteq \mathbb{R}^2$, `Rat.fareyNeighborBoxCard` vanishes. -/
@[simp, grind =]
lemma fareyNeighborBoxCard_empty_right (Q : ℕ) (I : Set ℝ) :
    fareyNeighborBoxCard Q I ∅ = 0 := by simp [fareyNeighborBoxCard_def]

/-- Over $\mathbb{R}^2$, `Rat.fareyNeighborBoxCard` equals `Rat.fareySubintervalCount I Q`. -/
@[simp, grind =]
lemma fareyNeighborBoxCard_univ_right (Q : ℕ) (I : Set ℝ) :
    fareyNeighborBoxCard Q I Set.univ = fareySubintervalCount I Q := by
  rw [fareyNeighborBoxCard_def, fareyNeighborBoxFinset_univ_right, fareySubintervalCount_def]

/-- Over `MeasureTheory.fareyTriangle`, `Rat.fareyNeighborBoxCard` equals
`Rat.fareySubintervalCount I Q`. -/
lemma fareyNeighborBoxCard_fareyTriangle (Q : ℕ) (I : Set ℝ) :
    fareyNeighborBoxCard Q I MeasureTheory.fareyTriangle = fareySubintervalCount I Q := by
  rw [fareyNeighborBoxCard_def, fareyNeighborBoxFinset_fareyTriangle, fareySubintervalCount_def]

/-- Over $(0, 1] \times (0, 1]$, `Rat.fareyNeighborBoxCard` equals
`Rat.fareySubintervalCount I Q`. -/
lemma fareyNeighborBoxCard_Ioc_prod_Ioc_unit (Q : ℕ) (I : Set ℝ) :
    fareyNeighborBoxCard Q I (Set.Ioc 0 1 ×ˢ Set.Ioc 0 1) = fareySubintervalCount I Q := by
  rw [fareyNeighborBoxCard_def, fareyNeighborBoxFinset_Ioc_prod_Ioc_unit, fareySubintervalCount_def]

/-- Trivial upper bound `Rat.fareyNeighborBoxCard Q I R ≤ Rat.fareySubintervalCount I Q`. -/
lemma fareyNeighborBoxCard_le_fareySubintervalCount (Q : ℕ) (I : Set ℝ) (R : Set (ℝ × ℝ)) :
    fareyNeighborBoxCard Q I R ≤ fareySubintervalCount I Q :=
  Finset.card_le_card (fareyNeighborBoxFinset_subset_fareyHalfOpenSlice Q I R)

/-- Non-vacuity witness: $0 \in \mathrm{fareyNeighborBoxFinset}\ 2\ [0, 1]\
((0, 1] \times (0, 1])$. -/
theorem exists_mem_fareyNeighborBoxFinset :
    ∃ (Q : ℕ) (I : Set ℝ) (R : Set (ℝ × ℝ)) (r : ℚ), r ∈ fareyNeighborBoxFinset Q I R := by
  refine ⟨2, Set.Icc 0 1, Set.Ioc 0 1 ×ˢ Set.Ioc 0 1, 0, ?_⟩
  rw [fareyNeighborBoxFinset_Ioc_prod_Ioc_unit, mem_fareyHalfOpenSlice]
  exact ⟨zero_mem_fareyHalfOpenFinset (by decide), by norm_num⟩

/-- Non-tautology witness: $0 \notin \mathrm{fareyNeighborBoxFinset}\ 2\ [0, 1]\ ((0, 1/4] \times
(0, 1])$. -/
theorem exists_notMem_fareyNeighborBoxFinset :
    ∃ (Q : ℕ) (I : Set ℝ) (R : Set (ℝ × ℝ)) (r : ℚ),
      r ∈ fareyHalfOpenSlice Q I ∧ r ∉ fareyNeighborBoxFinset Q I R := by
  refine ⟨2, Set.Icc 0 1, Set.Ioc 0 (1 / 4) ×ˢ Set.Ioc 0 1, 0, ?_, ?_⟩
  · exact mem_fareyHalfOpenSlice.mpr ⟨zero_mem_fareyHalfOpenFinset (by decide), by norm_num⟩
  · rw [mem_fareyNeighborBoxFinset]
    rintro ⟨_, hpair⟩
    have h1 := hpair.1.2
    rw [fareyDenPair_zero_right (by decide)] at h1
    norm_num at h1

/-- Positive count witness for `Rat.fareyNeighborBoxCard`. -/
theorem fareyNeighborBoxCard_pos_witness :
    0 < fareyNeighborBoxCard 2 (Set.Icc 0 1) (Set.Ioc 0 1 ×ˢ Set.Ioc 0 1) := by
  rw [fareyNeighborBoxCard_def, fareyNeighborBoxFinset_Ioc_prod_Ioc_unit, Finset.card_pos]
  exact ⟨0, mem_fareyHalfOpenSlice.mpr ⟨zero_mem_fareyHalfOpenFinset (by decide), by norm_num⟩⟩

end Rat

namespace MeasureTheory

/-! ### Measure Bridge and Tonelli Formula for Half-Open Rectangles -/

/-- Whenever $N_I(Q) > 0$, `(fareyNeighborMeasure Q I).real R` equals
`Rat.fareyNeighborBoxCard Q I R / Rat.fareySubintervalCount I Q`. -/
theorem fareyNeighborMeasure_real_eq_fareyNeighborBoxCard_div {Q : ℕ} {I : Set ℝ}
    (hpos : 0 < Rat.fareySubintervalCount I Q) (R : Set (ℝ × ℝ)) :
    (fareyNeighborMeasure Q I).real R =
      (Rat.fareyNeighborBoxCard Q I R : ℝ) / (Rat.fareySubintervalCount I Q : ℝ) := by
  classical
  rw [fareyNeighborMeasure_real_apply_filter hpos R, Rat.fareyNeighborBoxCard_def,
    Rat.fareyNeighborBoxFinset_def]

/-- On $(0, 1] \times (0, 1]$, `MeasureTheory.fareyTriangleMeasure` equals $1$. -/
theorem fareyTriangleMeasure_Ioc_prod_Ioc_unit :
    fareyTriangleMeasure (Set.Ioc 0 1 ×ˢ Set.Ioc 0 1) = 1 := by
  rw [fareyTriangleMeasure_apply,
    Set.inter_eq_self_of_subset_right fareyTriangle_subset_Ioc_prod_Ioc,
    volume_fareyTriangle_eq, one_div]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

/-- Real-valued version of `MeasureTheory.fareyTriangleMeasure_Ioc_prod_Ioc_unit`. -/
lemma fareyTriangleMeasure_real_Ioc_prod_Ioc_unit :
    fareyTriangleMeasure.real (Set.Ioc 0 1 ×ˢ Set.Ioc 0 1) = 1 := by
  rw [Measure.real, fareyTriangleMeasure_Ioc_prod_Ioc_unit, ENNReal.toReal_one]

/-- When $v_1 \le u_1$, the rectangle $(u_1, v_1] \times (u_2, v_2]$ has zero
`MeasureTheory.fareyTriangleMeasure`. -/
lemma fareyTriangleMeasure_Ioc_prod_Ioc_eq_zero_of_le_left {u₁ v₁ : ℝ} (h : v₁ ≤ u₁)
    (u₂ v₂ : ℝ) : fareyTriangleMeasure (Set.Ioc u₁ v₁ ×ˢ Set.Ioc u₂ v₂) = 0 := by
  rw [Set.Ioc_eq_empty (not_lt.mpr h), Set.empty_prod, measure_empty]

/-- When $v_2 \le u_2$, the rectangle $(u_1, v_1] \times (u_2, v_2]$ has zero
`MeasureTheory.fareyTriangleMeasure`. -/
lemma fareyTriangleMeasure_Ioc_prod_Ioc_eq_zero_of_le_right (u₁ v₁ : ℝ) {u₂ v₂ : ℝ}
    (h : v₂ ≤ u₂) : fareyTriangleMeasure (Set.Ioc u₁ v₁ ×ˢ Set.Ioc u₂ v₂) = 0 := by
  rw [Set.Ioc_eq_empty (not_lt.mpr h), Set.prod_empty, measure_empty]

private lemma mem_Ioc_iff_mem_Ioc_clamp {x a b : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    x ∈ Set.Ioc a b ↔ x ∈ Set.Ioc (max 0 (min 1 a)) (max 0 (min 1 b)) := by
  simp only [Set.mem_Ioc]
  refine ⟨fun ⟨hax, hxb⟩ ↦
    ⟨max_lt hx0 (lt_of_le_of_lt (min_le_right 1 a) hax), le_max_of_le_right (le_min hx1 hxb)⟩,
    fun ⟨hax, hxb⟩ ↦ ?_⟩
  have h1 : min 1 a < x := lt_of_le_of_lt (le_max_right 0 (min 1 a)) hax
  have ha_lt : a < x := by
    rcases lt_or_ge a 1 with ha1 | ha1
    · rwa [min_eq_right ha1.le] at h1
    · rw [min_eq_left ha1] at h1; linarith
  have h2 : x ≤ min 1 b := (le_max_iff.mp hxb).resolve_left (not_le_of_gt hx0)
  exact ⟨ha_lt, h2.trans (min_le_right 1 b)⟩

/-- Clamping endpoints via $x \mapsto \max(0, \min(1, x))$ preserves
`MeasureTheory.fareyTriangleMeasure` of half-open rectangles. -/
lemma fareyTriangleMeasure_Ioc_prod_Ioc_clamp (a₁ b₁ a₂ b₂ : ℝ) :
    fareyTriangleMeasure (Set.Ioc a₁ b₁ ×ˢ Set.Ioc a₂ b₂) =
      fareyTriangleMeasure
        (Set.Ioc (max 0 (min 1 a₁)) (max 0 (min 1 b₁)) ×ˢ
          Set.Ioc (max 0 (min 1 a₂)) (max 0 (min 1 b₂))) := by
  rw [fareyTriangleMeasure_apply, fareyTriangleMeasure_apply]
  congr 2; ext ⟨x, y⟩
  simp only [Set.mem_inter_iff, Set.mem_prod, mem_fareyTriangle]
  exact ⟨fun ⟨⟨hx, hy⟩, htri⟩ ↦
    ⟨⟨(mem_Ioc_iff_mem_Ioc_clamp htri.1.1 htri.1.2).mp hx,
      (mem_Ioc_iff_mem_Ioc_clamp htri.2.1.1 htri.2.1.2).mp hy⟩, htri⟩,
    fun ⟨⟨hx, hy⟩, htri⟩ ↦
    ⟨⟨(mem_Ioc_iff_mem_Ioc_clamp htri.1.1 htri.1.2).mpr hx,
      (mem_Ioc_iff_mem_Ioc_clamp htri.2.1.1 htri.2.1.2).mpr hy⟩, htri⟩⟩

/-- Real-valued Tonelli formula for `MeasureTheory.fareyTriangleMeasure` on $(u_1, v_1] \times
(u_2, v_2]$ with $0 \le u_1 \le v_1 \le 1$ and $0 \le u_2$. -/
theorem fareyTriangleMeasure_real_Ioc_prod_Ioc {u₁ v₁ u₂ v₂ : ℝ}
    (hu₁ : 0 ≤ u₁) (huv₁ : u₁ ≤ v₁) (hv₁ : v₁ ≤ 1) (hu₂ : 0 ≤ u₂) :
    fareyTriangleMeasure.real (Set.Ioc u₁ v₁ ×ˢ Set.Ioc u₂ v₂) =
      2 * ∫ t in u₁..v₁, max 0 (min 1 v₂ - max (1 - t) u₂) := by
  let R : Set (ℝ × ℝ) := Set.Ioc u₁ v₁ ×ˢ Set.Ioc u₂ v₂
  let g : ℝ → ℝ := fun t ↦ max 0 (min 1 v₂ - max (1 - t) u₂)
  have hg_nn : ∀ t, 0 ≤ g t := fun t ↦ le_max_left 0 _
  have hg_cont : Continuous g := by fun_prop
  have hmeasR : MeasurableSet (R ∩ fareyTriangle) :=
    (measurableSet_Ioc.prod measurableSet_Ioc).inter measurableSet_fareyTriangle
  have hvol : volume (R ∩ fareyTriangle) = ENNReal.ofReal (∫ t in u₁..v₁, g t) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hmeasR]
    have hfun : (fun t : ℝ ↦ volume (Prod.mk t ⁻¹' (R ∩ fareyTriangle))) =
        (Set.Ioc u₁ v₁).indicator (fun t ↦ ENNReal.ofReal (g t)) := by
      ext t; rw [Set.indicator_apply]; split_ifs with ht
      · have hpre : Prod.mk t ⁻¹' (R ∩ fareyTriangle) = Set.Ioc (max (1 - t) u₂) (min 1 v₂) := by
          ext b; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod, R, Set.mem_Ioc,
            mem_fareyTriangle]
          refine ⟨fun ⟨⟨_, hbu, hbv⟩, _, ⟨_, hb1⟩, hsum⟩ ↦
            ⟨max_lt (by linarith) hbu, le_min hb1 hbv⟩, fun ⟨hlo, hhi⟩ ↦ ?_⟩
          have hbu := lt_of_le_of_lt (le_max_right (1 - t) u₂) hlo
          have hb1t := lt_of_le_of_lt (le_max_left (1 - t) u₂) hlo
          exact ⟨⟨ht, hbu, hhi.trans (min_le_right 1 v₂)⟩, ⟨hu₁.trans_lt ht.1, ht.2.trans hv₁⟩,
            ⟨hu₂.trans_lt hbu, hhi.trans (min_le_left 1 v₂)⟩, by linarith⟩
        rw [hpre, Real.volume_Ioc]; dsimp only [g]
        rcases le_total 0 (min 1 v₂ - max (1 - t) u₂) with h0 | h0
        · rw [max_eq_right h0]
        · rw [max_eq_left h0, ENNReal.ofReal_of_nonpos h0, ENNReal.ofReal_zero]
      · rw [show Prod.mk t ⁻¹' (R ∩ fareyTriangle) = ∅ by
          ext b; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod, R,
            Set.mem_empty_iff_false, iff_false, not_and]; exact fun hR _ ↦ ht hR.1, measure_empty]
    rw [hfun, lintegral_indicator measurableSet_Ioc, ← ofReal_integral_eq_lintegral_ofReal
      (hg_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t _ ↦ hg_nn t),
      intervalIntegral.integral_of_le huv₁]
  rw [fareyTriangleMeasure_real_apply, Measure.real, hvol,
    ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg huv₁ fun t _ ↦ hg_nn t)]

/-- ENNReal Tonelli formula for `MeasureTheory.fareyTriangleMeasure` on $(u_1, v_1] \times
(u_2, v_2]$ with $0 \le u_1 \le v_1 \le 1$ and $0 \le u_2$. -/
theorem fareyTriangleMeasure_Ioc_prod_Ioc {u₁ v₁ u₂ v₂ : ℝ}
    (hu₁ : 0 ≤ u₁) (huv₁ : u₁ ≤ v₁) (hv₁ : v₁ ≤ 1) (hu₂ : 0 ≤ u₂) :
    fareyTriangleMeasure (Set.Ioc u₁ v₁ ×ˢ Set.Ioc u₂ v₂) =
      ENNReal.ofReal (2 * ∫ t in u₁..v₁, max 0 (min 1 v₂ - max (1 - t) u₂)) := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top fareyTriangleMeasure _), ← Measure.real_def,
    fareyTriangleMeasure_real_Ioc_prod_Ioc hu₁ huv₁ hv₁ hu₂]

end MeasureTheory

/-! ### Monotone Riemann-Sum Comparison and Summation by Parts -/

section MonotoneSumHelpers

private def fareySliceLen (u₂ v₂ t : ℝ) : ℝ :=
  max 0 (min 1 v₂ - max (1 - t) u₂)

private lemma fareySliceLen_nonneg (u₂ v₂ t : ℝ) : 0 ≤ fareySliceLen u₂ v₂ t :=
  le_max_left 0 _

private lemma fareySliceLen_le_one {u₂ : ℝ} (hu₂ : 0 ≤ u₂) (v₂ t : ℝ) :
    fareySliceLen u₂ v₂ t ≤ 1 :=
  max_le zero_le_one (by linarith [min_le_left 1 v₂, le_trans hu₂ (le_max_right (1 - t) u₂)])

private lemma fareySliceLen_monotone (u₂ v₂ : ℝ) : Monotone (fareySliceLen u₂ v₂) :=
  fun _ _ h ↦ max_le_max_left 0 (sub_le_sub_left (max_le_max_right u₂ (by linarith)) _)

private lemma mul_fareySliceLen_div_eq {Q q : ℕ} (hQ : 1 ≤ Q) {u₂ v₂ : ℝ} (hv₂ : v₂ ≤ 1) :
    (Q : ℝ) * fareySliceLen u₂ v₂ ((q : ℝ) / (Q : ℝ)) =
      max 0 (v₂ * (Q : ℝ) - max ((Q : ℝ) - (q : ℝ)) (u₂ * (Q : ℝ))) := by
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hsub : (Q : ℝ) * max (1 - (q : ℝ) / (Q : ℝ)) u₂ =
      max ((Q : ℝ) - (q : ℝ)) (u₂ * (Q : ℝ)) := by
    rw [mul_max_of_nonneg _ _ hQpos.le, mul_sub, mul_one, mul_div_cancel₀ _ hQpos.ne',
      mul_comm (Q : ℝ) u₂]
  rw [fareySliceLen, min_eq_right hv₂, mul_max_of_nonneg _ _ hQpos.le, mul_zero, mul_sub,
    hsub, mul_comm (Q : ℝ) v₂]

private lemma abs_sum_Ioc_monotone_sub_mul_integral_le {g : ℝ → ℝ} (hg_mono : Monotone g)
    (hg_bounds : ∀ t, 0 ≤ g t ∧ g t ≤ 1) {Q : ℕ} (hQ : 1 ≤ Q) {u₁ v₁ : ℝ}
    (hu₁ : 0 ≤ u₁) (huv₁ : u₁ ≤ v₁) :
    |∑ q ∈ Finset.Ioc ⌊u₁ * (Q : ℝ)⌋₊ ⌊v₁ * (Q : ℝ)⌋₊, g ((q : ℝ) / (Q : ℝ)) -
        (Q : ℝ) * ∫ t in u₁..v₁, g t| ≤ 2 := by
  set A := ⌊u₁ * (Q : ℝ)⌋₊
  set B := ⌊v₁ * (Q : ℝ)⌋₊
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hAB : A ≤ B := Nat.floor_le_floor (mul_le_mul_of_nonneg_right huv₁ hQpos.le)
  have hint : ∀ a b : ℝ, IntervalIntegrable g MeasureTheory.volume a b :=
    fun _ _ ↦ hg_mono.intervalIntegrable
  have hIco : Finset.Ioc A B = Finset.Ico (A + 1) (B + 1) := by
    ext q; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
  let pts : ℕ → ℝ := fun k ↦ ((A + k : ℕ) : ℝ) / (Q : ℝ)
  have hint_split :
      (∑ k ∈ Finset.range (B - A), ∫ t in pts k..pts (k + 1), g t) =
        ∫ t in ((A : ℝ) / (Q : ℝ))..((B : ℝ) / (Q : ℝ)), g t := by
    have hpts := intervalIntegral.sum_integral_adjacent_intervals (a := pts) (n := B - A)
      (f := g) (μ := MeasureTheory.volume) (fun k _ ↦ hint (pts k) (pts (k + 1)))
    rw [show pts 0 = (A : ℝ) / (Q : ℝ) by simp [pts],
      show pts (B - A) = (B : ℝ) / (Q : ℝ) by dsimp [pts]; rw [Nat.add_sub_cancel' hAB]] at hpts
    exact hpts
  have hstep_le : ∀ q ∈ Finset.Ioc A B,
      g (((q - 1 : ℕ) : ℝ) / (Q : ℝ)) ≤
        (Q : ℝ) * ∫ t in (((q - 1 : ℕ) : ℝ) / (Q : ℝ))..((q : ℝ) / (Q : ℝ)), g t ∧
      (Q : ℝ) * ∫ t in (((q - 1 : ℕ) : ℝ) / (Q : ℝ))..((q : ℝ) / (Q : ℝ)), g t ≤
        g ((q : ℝ) / (Q : ℝ)) := by
    intro q hq
    have hq1 : 1 ≤ q := lt_of_le_of_lt (Nat.zero_le A) (Finset.mem_Ioc.mp hq).1
    set x₀ : ℝ := ((q - 1 : ℕ) : ℝ) / (Q : ℝ)
    set x₁ : ℝ := (q : ℝ) / (Q : ℝ)
    have hx_le : x₀ ≤ x₁ :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le q 1)) hQpos.le
    have hsub : x₁ - x₀ = 1 / (Q : ℝ) := by
      dsimp only [x₀, x₁]; rw [Nat.cast_sub hq1, Nat.cast_one]; ring
    have hlo := intervalIntegral.integral_mono_on hx_le intervalIntegrable_const (hint x₀ x₁)
      fun t ht ↦ hg_mono ht.1
    have hhi := intervalIntegral.integral_mono_on hx_le (hint x₀ x₁) intervalIntegrable_const
      fun t ht ↦ hg_mono ht.2
    rw [intervalIntegral.integral_const, smul_eq_mul, hsub] at hlo hhi
    have hlo' : g x₀ / (Q : ℝ) ≤ ∫ t in x₀..x₁, g t := by
      linarith [show (1 / (Q : ℝ)) * g x₀ = g x₀ / (Q : ℝ) by ring]
    have hhi' : ∫ t in x₀..x₁, g t ≤ g x₁ / (Q : ℝ) := by
      linarith [show (1 / (Q : ℝ)) * g x₁ = g x₁ / (Q : ℝ) by ring]
    exact ⟨by calc g x₀ = (Q : ℝ) * (g x₀ / (Q : ℝ)) := by field_simp [hQpos.ne']
        _ ≤ (Q : ℝ) * ∫ t in x₀..x₁, g t := mul_le_mul_of_nonneg_left hlo' hQpos.le,
      by calc (Q : ℝ) * ∫ t in x₀..x₁, g t ≤ (Q : ℝ) * (g x₁ / (Q : ℝ)) :=
          mul_le_mul_of_nonneg_left hhi' hQpos.le
        _ = g x₁ := by field_simp [hQpos.ne']⟩
  have hsum_int_eq :
      (∑ q ∈ Finset.Ioc A B,
        (Q : ℝ) * ∫ t in (((q - 1 : ℕ) : ℝ) / (Q : ℝ))..((q : ℝ) / (Q : ℝ)), g t) =
        (Q : ℝ) * ∫ t in ((A : ℝ) / (Q : ℝ))..((B : ℝ) / (Q : ℝ)), g t := by
    rw [← Finset.mul_sum]; congr 1
    rw [hIco, Finset.sum_Ico_eq_sum_range, show B + 1 - (A + 1) = B - A by omega, ← hint_split]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show A + 1 + k - 1 = A + k by omega]; dsimp [pts]; congr 2; push_cast; ring
  have hlo_sum := hsum_int_eq ▸ Finset.sum_le_sum fun q hq ↦ (hstep_le q hq).1
  have hhi_sum := hsum_int_eq ▸ Finset.sum_le_sum fun q hq ↦ (hstep_le q hq).2
  have hdiff_grid : (∑ q ∈ Finset.Ioc A B, g ((q : ℝ) / (Q : ℝ))) -
      (∑ q ∈ Finset.Ioc A B, g (((q - 1 : ℕ) : ℝ) / (Q : ℝ))) ≤ 1 := by
    rw [hIco, Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range,
      show B + 1 - (A + 1) = B - A by omega, ← Finset.sum_sub_distrib]
    have hfun : (fun k : ℕ ↦ g (((A + 1 + k : ℕ) : ℝ) / (Q : ℝ)) -
          g (((A + 1 + k - 1 : ℕ) : ℝ) / (Q : ℝ))) =
        fun k ↦ g (pts (k + 1)) - g (pts k) := by
      ext k; dsimp only [pts]
      rw [show A + 1 + k - 1 = A + k by omega, show A + 1 + k = A + (k + 1) by omega]
    rw [hfun, Finset.sum_range_sub (fun k ↦ g (pts k)) (B - A)]
    linarith [(hg_bounds (pts (B - A))).2, (hg_bounds (pts 0)).1]
  have hfl_bounds : ∀ {w : ℝ}, 0 ≤ w →
      (⌊w * (Q : ℝ)⌋₊ : ℝ) / (Q : ℝ) ≤ w ∧ w - (⌊w * (Q : ℝ)⌋₊ : ℝ) / (Q : ℝ) ≤ 1 / (Q : ℝ) := by
    intro w hw
    have h1 := Nat.floor_le (mul_nonneg hw hQpos.le)
    have h2 : w * (Q : ℝ) < (⌊w * (Q : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    refine ⟨(div_le_iff₀ hQpos).mpr h1, ?_⟩
    rw [sub_le_iff_le_add, show 1 / (Q : ℝ) + (⌊w * (Q : ℝ)⌋₊ : ℝ) / (Q : ℝ) =
      ((⌊w * (Q : ℝ)⌋₊ : ℝ) + 1) / (Q : ℝ) by ring, le_div_iff₀ hQpos]; linarith
  have htail : ∀ {a b : ℝ}, a ≤ b → b - a ≤ 1 / (Q : ℝ) →
      0 ≤ (Q : ℝ) * ∫ t in a..b, g t ∧ (Q : ℝ) * ∫ t in a..b, g t ≤ 1 := by
    intro a b hab hba
    have h0 : 0 ≤ ∫ t in a..b, g t :=
      intervalIntegral.integral_nonneg hab fun t _ ↦ (hg_bounds t).1
    have h1 : ∫ t in a..b, g t ≤ ∫ _t in a..b, (1 : ℝ) :=
      intervalIntegral.integral_mono_on hab (hint a b) intervalIntegrable_const
        fun t _ ↦ (hg_bounds t).2
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h1
    exact ⟨mul_nonneg hQpos.le h0, (mul_le_mul_of_nonneg_left (h1.trans hba) hQpos.le).trans_eq
      (mul_one_div_cancel hQpos.ne')⟩
  obtain ⟨htA0, htA1⟩ := htail (hfl_bounds hu₁).1 (hfl_bounds hu₁).2
  obtain ⟨htB0, htB1⟩ := htail (hfl_bounds (hu₁.trans huv₁)).1 (hfl_bounds (hu₁.trans huv₁)).2
  have hadj :
      (∫ t in ((A : ℝ) / (Q : ℝ))..((B : ℝ) / (Q : ℝ)), g t) - (∫ t in u₁..v₁, g t) =
        (∫ t in ((A : ℝ) / (Q : ℝ))..u₁, g t) - (∫ t in ((B : ℝ) / (Q : ℝ))..v₁, g t) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hint ((A : ℝ) / (Q : ℝ)) u₁) (hint u₁ ((B : ℝ) / (Q : ℝ)))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hint u₁ v₁) (hint v₁ ((B : ℝ) / (Q : ℝ)))
    have h3 : (∫ t in ((B : ℝ) / (Q : ℝ))..v₁, g t) = -∫ t in v₁..((B : ℝ) / (Q : ℝ)), g t :=
      intervalIntegral.integral_symm _ _
    linarith
  have hQ_adj : (Q : ℝ) * (∫ t in ((A : ℝ) / (Q : ℝ))..((B : ℝ) / (Q : ℝ)), g t) -
        (Q : ℝ) * (∫ t in u₁..v₁, g t) = (Q : ℝ) * (∫ t in ((A : ℝ) / (Q : ℝ))..u₁, g t) -
          (Q : ℝ) * (∫ t in ((B : ℝ) / (Q : ℝ))..v₁, g t) := by
    simpa [mul_sub] using congrArg ((Q : ℝ) * ·) hadj
  rw [abs_le]
  constructor <;> linarith

private lemma abs_sum_Ioc_totient_div_sub_mul_le {g : ℝ → ℝ} (hg_mono : Monotone g)
    (hg_bounds : ∀ t, 0 ≤ g t ∧ g t ≤ 1) {Q : ℕ} (hQ : 1 ≤ Q) {u₁ v₁ : ℝ}
    (huv₁ : u₁ ≤ v₁) (hv₁ : v₁ ≤ 1) :
    |∑ q ∈ Finset.Ioc ⌊u₁ * (Q : ℝ)⌋₊ ⌊v₁ * (Q : ℝ)⌋₊,
        ((q.totient : ℝ) / (q : ℝ) - 6 / Real.pi ^ 2) * g ((q : ℝ) / (Q : ℝ))| ≤
      2 * (2 * (Real.log (Q : ℝ) + 1) + 1) := by
  set A := ⌊u₁ * (Q : ℝ)⌋₊
  set B := ⌊v₁ * (Q : ℝ)⌋₊
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hAB : A ≤ B := Nat.floor_le_floor (mul_le_mul_of_nonneg_right huv₁ hQpos.le)
  have hBQ : B ≤ Q := Nat.floor_le_of_le (by nlinarith)
  set Clog : ℝ := 2 * (Real.log (Q : ℝ) + 1) + 1
  have hClog_nn : 0 ≤ Clog := by linarith [Real.log_nonneg (Nat.one_le_cast.mpr hQ)]
  rcases eq_or_lt_of_le hAB with h_eq | h_lt
  · rw [h_eq, Finset.Ioc_self, Finset.sum_empty, abs_zero]; linarith
  · let a : ℤ := (A : ℤ) + 1
    let b : ℤ := (B : ℤ) + 1
    have hab : a < b := by dsimp [a, b]; omega
    let fw : ℤ → ℝ := fun i ↦ g ((i : ℝ) / (Q : ℝ))
    let gw : ℤ → ℝ := fun i ↦ (i.toNat.totient : ℝ) / (i : ℝ) - 6 / Real.pi ^ 2
    have hsum_eq :
        ∑ q ∈ Finset.Ioc A B,
            ((q.totient : ℝ) / (q : ℝ) - 6 / Real.pi ^ 2) * g ((q : ℝ) / (Q : ℝ)) =
          ∑ i ∈ Finset.Ico a b, fw i * gw i := by
      refine Finset.sum_bij (fun q _ ↦ (q : ℤ))
        (fun q hq ↦ by
          rcases Finset.mem_Ioc.mp hq with ⟨hq1, hq2⟩
          exact Finset.mem_Ico.mpr ⟨by dsimp [a]; omega, by dsimp [b]; omega⟩)
        (fun _ _ _ _ h ↦ Int.ofNat.inj h) (fun i hi ↦ ?_)
        (fun q _ ↦ by simp only [fw, gw, Int.toNat_natCast, Int.cast_natCast]; ring)
      rcases Finset.mem_Ico.mp hi with ⟨hi1, hi2⟩
      exact ⟨i.toNat, Finset.mem_Ioc.mpr ⟨by dsimp [a] at hi1; omega,
        by dsimp [b] at hi2; omega⟩, by dsimp [a] at hi1; omega⟩
    have hf_mono : ∀ i ∈ Finset.Ico a (b - 1), fw i ≤ fw (i + 1) := fun i _ ↦
      hg_mono (div_le_div_of_nonneg_right (by push_cast; linarith) hQpos.le)
    have hpref : ∀ k ∈ Finset.Ico a b, |∑ j ∈ Finset.Ico a (k + 1), gw j| ≤ Clog := by
      intro k hk; rcases Finset.mem_Ico.mp hk with ⟨hk1, hk2⟩
      set K : ℕ := k.toNat
      have hk_nat : (K : ℤ) = k := by dsimp [K, a] at hk1 ⊢; omega
      have hAK : A ≤ K := by dsimp [a] at hk1; omega
      have hKQ : K ≤ Q := (by dsimp [b] at hk2; omega : K ≤ B).trans hBQ
      have hIco_eq : ∑ j ∈ Finset.Ico a (k + 1), gw j =
          ∑ q ∈ Finset.Ioc A K, ((q.totient : ℝ) / (q : ℝ) - 6 / Real.pi ^ 2) := by
        symm; refine Finset.sum_bij (fun q _ ↦ (q : ℤ))
          (fun q hq ↦ by rcases Finset.mem_Ioc.mp hq with ⟨hq1, hq2⟩
                         exact Finset.mem_Ico.mpr ⟨by dsimp [a]; omega, by omega⟩)
          (fun _ _ _ _ h ↦ Int.ofNat.inj h) (fun j hj ↦ ?_)
          (fun q _ ↦ by simp only [gw, Int.toNat_natCast, Int.cast_natCast])
        rcases Finset.mem_Ico.mp hj with ⟨hj1, hj2⟩
        exact ⟨j.toNat, Finset.mem_Ioc.mpr ⟨by dsimp [a] at hj1; omega, by omega⟩,
          by dsimp [a] at hj1; omega⟩
      rw [hIco_eq, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
      have htot := Nat.abs_sum_totient_div_Ioc_sub_le hQ
        (u := (A : ℝ) / (Q : ℝ)) (v := (K : ℝ) / (Q : ℝ))
        (div_nonneg (Nat.cast_nonneg _) hQpos.le)
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr hAK) hQpos.le)
        ((div_le_one hQpos).mpr (Nat.cast_le.mpr hKQ))
      rw [div_mul_cancel₀ _ hQpos.ne', Nat.floor_natCast, div_mul_cancel₀ _ hQpos.ne',
        Nat.floor_natCast] at htot
      have hsub_eq : ((K - A : ℕ) : ℝ) * (6 / Real.pi ^ 2) =
          6 / Real.pi ^ 2 * ((K : ℝ) / (Q : ℝ) - (A : ℝ) / (Q : ℝ)) * (Q : ℝ) := by
        rw [Nat.cast_sub hAK]; field_simp [hQpos.ne']
      rwa [← hsub_eq] at htot
    have hbp := Int.abs_sum_Ico_mul_le_of_monotone hab hf_mono hpref
    have hcoeff : |fw (b - 1)| + fw (b - 1) - fw a ≤ 2 := by
      rw [abs_of_nonneg (hg_bounds (((b - 1 : ℤ) : ℝ) / (Q : ℝ))).1]
      linarith [(hg_bounds (((b - 1 : ℤ) : ℝ) / (Q : ℝ))).2,
        (hg_bounds ((a : ℝ) / (Q : ℝ))).1]
    rw [hsum_eq]
    exact hbp.trans (mul_le_mul_of_nonneg_right hcoeff hClog_nn)

end MonotoneSumHelpers

/-! ### Consecutive Farey `q`-Fiber Bijection and Box Asymptotics -/

section FiberAndBoxAsymptotics

private lemma mem_Ioc_floor_of_mem_fareyNeighborBoxFinset {Q : ℕ} (hQ : 1 ≤ Q) {I : Set ℝ}
    {u₁ v₁ u₂ v₂ : ℝ} (hv₁ : v₁ ≤ 1) {r : ℚ}
    (hr : r ∈ Rat.fareyNeighborBoxFinset Q I (Set.Ioc u₁ v₁ ×ˢ Set.Ioc u₂ v₂)) :
    r.den ∈ Finset.Ioc ⌊u₁ * (Q : ℝ)⌋₊ ⌊v₁ * (Q : ℝ)⌋₊ := by
  rcases Rat.mem_fareyNeighborBoxFinset.mp hr with ⟨hrI, hr_box⟩
  have hr_den_le : r.den ≤ Q :=
    (Rat.mem_fareyHalfOpenFinset.mp (Rat.mem_fareyHalfOpenSlice.mp hrI).1).2
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hfst : u₁ < (r.den : ℝ) / (Q : ℝ) ∧ (r.den : ℝ) / (Q : ℝ) ≤ v₁ := by
    simpa [Rat.fareyDenPair_fst] using hr_box.1
  rw [← Nat.filter_Icc_eq_Ioc_floor Q hv₁, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨r.pos, hr_den_le⟩, (lt_div_iff₀ hQpos).mp hfst.1, (div_le_iff₀ hQpos).mp hfst.2⟩

private lemma card_filter_fareyNeighborBoxFinset_den_eq {Q : ℕ} (hQ : 1 ≤ Q)
    {α β u₁ v₁ u₂ v₂ : ℝ} (hα : 0 ≤ α) (hv₁ : v₁ ≤ 1) (hu₂ : 0 ≤ u₂) (hv₂ : v₂ ≤ 1)
    {q : ℕ} (hq : q ∈ Finset.Ioc ⌊u₁ * (Q : ℝ)⌋₊ ⌊v₁ * (Q : ℝ)⌋₊) :
    ((Rat.fareyNeighborBoxFinset Q (Set.Icc α β)
        (Set.Ioc u₁ v₁ ×ˢ Set.Ioc u₂ v₂)).filter fun r ↦ r.den = q).card =
      Int.hyperbolaBoxCard q (-1) (α * (q : ℝ)) (min ((q : ℝ) - 1) (β * (q : ℝ)))
        (max ((Q : ℝ) + 1 - (q : ℝ)) ((⌊u₂ * (Q : ℝ)⌋₊ : ℝ) + 1)) (v₂ * (Q : ℝ)) := by
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hq_filt : q ∈ (Finset.Icc 1 Q).filter
      (fun k : ℕ ↦ u₁ * (Q : ℝ) < (k : ℝ) ∧ (k : ℝ) ≤ v₁ * (Q : ℝ)) := by
    rwa [Nat.filter_Icc_eq_Ioc_floor Q hv₁]
  rcases Finset.mem_filter.mp hq_filt with ⟨hq_Icc, hq_lo, hq_hi⟩
  rcases Finset.mem_Icc.mp hq_Icc with ⟨hq1, hqQ⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
  have hqZ_pos : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr hq1
  rw [Int.hyperbolaBoxCard_def]
  refine Finset.card_bij (fun r _ ↦ (r.num, ((Rat.fareySucc Q r).den : ℤ))) ?_ ?_ ?_
  · intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hr_box, hr_den⟩
    rcases Rat.mem_fareyNeighborBoxFinset.mp hr_box with ⟨hr_slice, hr_R⟩
    rcases Rat.mem_fareyHalfOpenSlice.mp hr_slice with ⟨hr_ho, hr_Icc⟩
    have hr_cons := Rat.isConsecutiveFarey_fareySucc hr_ho
    have hr1 : r ≠ 1 := ((Rat.mem_fareyHalfOpenFinset.mp hr_ho).1.2).ne
    have hnum_lt : r.num ≤ (q : ℤ) - 1 := by have := hr_cons.num_lt_den; omega
    have hr_real : (r : ℝ) = (r.num : ℝ) / (q : ℝ) := by rw [Rat.cast_def, hr_den]
    have hlt_add := hr_cons.lt_add_den
    have hx_1 : (Q : ℝ) + 1 - (q : ℝ) ≤ ((Rat.fareySucc Q r).den : ℝ) := by
      exact_mod_cast (by omega : (Q : ℤ) + 1 - (q : ℤ) ≤ ((Rat.fareySucc Q r).den : ℤ))
    have hsnd : u₂ < ((Rat.fareySucc Q r).den : ℝ) / (Q : ℝ) ∧
        ((Rat.fareySucc Q r).den : ℝ) / (Q : ℝ) ≤ v₂ := by
      simpa [Rat.fareyDenPair_snd_of_ne_one hr1] using hr_R.2
    have hx_u2 : (⌊u₂ * (Q : ℝ)⌋₊ : ℝ) + 1 ≤ ((Rat.fareySucc Q r).den : ℝ) := by
      have hfl : ⌊u₂ * (Q : ℝ)⌋₊ < (Rat.fareySucc Q r).den :=
        (Nat.floor_lt (mul_nonneg hu₂ hQpos.le)).mpr ((lt_div_iff₀ hQpos).mp hsnd.1)
      exact_mod_cast (by omega : ⌊u₂ * (Q : ℝ)⌋₊ + 1 ≤ (Rat.fareySucc Q r).den)
    have hmod : r.num * ((Rat.fareySucc Q r).den : ℤ) ≡ (-1 : ℤ) [ZMOD q] := by
      simpa [hr_den, mul_comm] using hr_cons.den_mul_num_modEq
    exact Finset.mem_coe.mpr (Int.mem_hyperbolaBoxFinset.mpr
      ⟨Int.ceil_le.mpr ((le_div_iff₀ hq_pos).mp (hr_real ▸ hr_Icc.1)),
       Int.le_floor.mpr (le_min (by exact_mod_cast hnum_lt)
         ((div_le_iff₀ hq_pos).mp (hr_real ▸ hr_Icc.2))),
       Int.ceil_le.mpr (by exact_mod_cast max_le hx_1 hx_u2),
       Int.le_floor.mpr ((div_le_iff₀ hQpos).mp hsnd.2), hmod⟩)
  · intro r₁ hr₁ r₂ hr₂ heq
    rw [← Rat.num_div_den r₁, ← Rat.num_div_den r₂, (Prod.mk.inj heq).1,
      (Finset.mem_filter.mp (Finset.mem_coe.mp hr₁)).2,
      (Finset.mem_filter.mp (Finset.mem_coe.mp hr₂)).2]
  · intro p hp
    rcases Int.mem_hyperbolaBoxFinset.mp (Finset.mem_coe.mp hp) with
      ⟨hp1_lo, hp1_hi, hp2_lo, hp2_hi, hmod⟩
    have hp1_α : α * (q : ℝ) ≤ (p.1 : ℝ) := Int.ceil_le.mp hp1_lo
    have hp1_min : (p.1 : ℝ) ≤ min ((q : ℝ) - 1) (β * (q : ℝ)) := Int.le_floor.mp hp1_hi
    have hp1_nn : 0 ≤ p.1 := by exact_mod_cast (mul_nonneg hα hq_pos.le).trans hp1_α
    have hp1_lt : p.1 < (q : ℤ) := by
      exact_mod_cast (show (p.1 : ℝ) < (q : ℝ) by linarith [hp1_min.trans (min_le_left _ _)])
    have hp2_max := Int.ceil_le.mp hp2_lo
    have hp2_v2 : (p.2 : ℝ) ≤ v₂ * (Q : ℝ) := Int.le_floor.mp hp2_hi
    have hp2_Q1 : (Q : ℝ) + 1 - (q : ℝ) ≤ (p.2 : ℝ) := (le_max_left _ _).trans hp2_max
    have hp2_u2 : (⌊u₂ * (Q : ℝ)⌋₊ : ℝ) + 1 ≤ (p.2 : ℝ) := (le_max_right _ _).trans hp2_max
    have hp2_pos : 1 ≤ p.2 := by
      exact_mod_cast (show (1 : ℝ) ≤ (p.2 : ℝ) by linarith [show (q : ℝ) ≤ Q by exact_mod_cast hqQ])
    have hp2_leQ : p.2 ≤ (Q : ℤ) := by
      exact_mod_cast hp2_v2.trans (mul_le_of_le_one_left (Nat.cast_nonneg Q) hv₂)
    set b : ℕ := p.2.toNat
    have hb_eq : (b : ℤ) = p.2 := Int.toNat_of_nonneg (by omega)
    have hsum_gt : Q < q + b := by
      have : (b : ℝ) = (p.2 : ℝ) := by exact_mod_cast hb_eq
      exact_mod_cast (show (Q : ℝ) < (q : ℝ) + (b : ℝ) by linarith)
    rcases Int.modEq_iff_dvd.mp hmod with ⟨k, hk⟩
    let p' : ℤ := -k
    have hdet : p' * (q : ℤ) - p.1 * (b : ℤ) = 1 := by dsimp [p']; rw [hb_eq]; linarith
    have hp'_nn : 0 ≤ p' := by
      by_contra hlt
      exact absurd (by nlinarith : 0 < p' * (q : ℤ))
        (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (by omega) hqZ_pos.le))
    have hp'_le : p' ≤ (b : ℤ) :=
      Int.le_of_mul_le_mul_right (by nlinarith : p' * (q : ℤ) ≤ (b : ℤ) * (q : ℤ)) hqZ_pos
    have hnr : Int.AreFareyNeighbors (p.1, (q : ℤ)) (p', (b : ℤ)) :=
      Int.areFareyNeighbors_iff.mpr hdet
    let r : ℚ := Int.pairToRat (p.1, (q : ℤ))
    let r' : ℚ := Int.pairToRat (p', (b : ℤ))
    have hrp : r.reducedPair = (p.1, (q : ℤ)) :=
      Rat.reducedPair_pairToRat hqZ_pos hnr.gcd_left_eq_one
    have hrp' : r'.reducedPair = (p', (b : ℤ)) :=
      Rat.reducedPair_pairToRat (Int.natCast_pos.mpr (by omega : 1 ≤ b)) hnr.gcd_right_eq_one
    have hr_num : r.num = p.1 := by simpa using congrArg Prod.fst hrp
    have hr_den : r.den = q := Int.ofNat.inj (by simpa using congrArg Prod.snd hrp)
    have hr'_den : r'.den = b := Int.ofNat.inj (by simpa using congrArg Prod.snd hrp')
    have hu1 : Int.IsUnitReducedPair (p.1, (q : ℤ)) :=
      Int.isUnitReducedPair_iff.mpr ⟨⟨hqZ_pos, hnr.gcd_left_eq_one⟩, hp1_nn, hp1_lt.le⟩
    have hu2 : Int.IsUnitReducedPair (p', (b : ℤ)) := Int.isUnitReducedPair_iff.mpr
      ⟨⟨Int.natCast_pos.mpr (by omega : 1 ≤ b), hnr.gcd_right_eq_one⟩, hp'_nn, hp'_le⟩
    have hcons := Rat.isConsecutiveFarey_of_areFareyNeighbors_of_lt
      (Rat.mem_fareyFinset.mpr ⟨⟨hu1.pairToRat_nonneg, hu1.pairToRat_le_one⟩, by
        change r.den ≤ Q; rw [hr_den]; exact hqQ⟩)
      (Rat.mem_fareyFinset.mpr ⟨⟨hu2.pairToRat_nonneg, hu2.pairToRat_le_one⟩, by
        change r'.den ≤ Q; rw [hr'_den]; omega⟩)
      (by rw [hrp, hrp']; exact hnr) (by rw [hr_den, hr'_den]; exact hsum_gt)
    have hr'_eq : r' = Rat.fareySucc Q r := Rat.eq_fareySucc_of_isConsecutiveFarey hcons
    have hr1 : r ≠ 1 := ((Rat.mem_fareyHalfOpenFinset.mp hcons.left_mem_fareyHalfOpenFinset).1.2).ne
    have hr_Icc : (r : ℝ) ∈ Set.Icc α β := by
      rw [show (r : ℝ) = (p.1 : ℝ) / (q : ℝ) by rw [Rat.cast_def, hr_num, hr_den]]
      exact ⟨(le_div_iff₀ hq_pos).mpr hp1_α,
        (div_le_iff₀ hq_pos).mpr (hp1_min.trans (min_le_right _ _))⟩
    have hpair_fst : (Rat.fareyDenPair Q r).1 ∈ Set.Ioc u₁ v₁ := by
      rw [Rat.fareyDenPair_fst, hr_den]
      exact ⟨(lt_div_iff₀ hQpos).mpr hq_lo, (div_le_iff₀ hQpos).mpr hq_hi⟩
    have hpair_snd : (Rat.fareyDenPair Q r).2 ∈ Set.Ioc u₂ v₂ := by
      rw [Rat.fareyDenPair_snd_of_ne_one hr1, ← hr'_eq, hr'_den]
      have hb_real : (b : ℝ) = (p.2 : ℝ) := by exact_mod_cast hb_eq
      have hb_u2 : u₂ * (Q : ℝ) < (b : ℝ) :=
        (Nat.lt_floor_add_one (u₂ * (Q : ℝ))).trans_le (by linarith)
      exact ⟨(lt_div_iff₀ hQpos).mpr hb_u2, (div_le_iff₀ hQpos).mpr (hb_real ▸ hp2_v2)⟩
    refine ⟨r, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Rat.mem_fareyNeighborBoxFinset.mpr
      ⟨Rat.mem_fareyHalfOpenSlice.mpr ⟨hcons.left_mem_fareyHalfOpenFinset, hr_Icc⟩,
        ⟨hpair_fst, hpair_snd⟩⟩, hr_den⟩), ?_⟩
    rw [← hr'_eq, hr_num, hr'_den, hb_eq]

private lemma card_fareyNeighborBoxFinset_eq_sum {Q : ℕ} (hQ : 1 ≤ Q)
    {α β u₁ v₁ u₂ v₂ : ℝ} (hα : 0 ≤ α) (hv₁ : v₁ ≤ 1) (hu₂ : 0 ≤ u₂) (hv₂ : v₂ ≤ 1) :
    (Rat.fareyNeighborBoxCard Q (Set.Icc α β) (Set.Ioc u₁ v₁ ×ˢ Set.Ioc u₂ v₂) : ℝ) =
      ∑ q ∈ Finset.Ioc ⌊u₁ * (Q : ℝ)⌋₊ ⌊v₁ * (Q : ℝ)⌋₊,
        (Int.hyperbolaBoxCard q (-1) (α * (q : ℝ)) (min ((q : ℝ) - 1) (β * (q : ℝ)))
          (max ((Q : ℝ) + 1 - (q : ℝ)) ((⌊u₂ * (Q : ℝ)⌋₊ : ℝ) + 1)) (v₂ * (Q : ℝ)) : ℝ) := by
  have hpart := Finset.card_eq_sum_card_fiberwise
    (s := Rat.fareyNeighborBoxFinset Q (Set.Icc α β) (Set.Ioc u₁ v₁ ×ˢ Set.Ioc u₂ v₂))
    (t := Finset.Ioc ⌊u₁ * (Q : ℝ)⌋₊ ⌊v₁ * (Q : ℝ)⌋₊) (f := Rat.den)
    fun r hr ↦ mem_Ioc_floor_of_mem_fareyNeighborBoxFinset hQ hv₁ hr
  rw [Rat.fareyNeighborBoxCard_def, hpart, Nat.cast_sum]
  exact Finset.sum_congr rfl fun q hq ↦
    congrArg Nat.cast (card_filter_fareyNeighborBoxFinset_den_eq hQ hα hv₁ hu₂ hv₂ hq)


private lemma abs_hyperbola_fiber_sub_le {Q q : ℕ} (hQ : 1 ≤ Q) (hq : 1 ≤ q) (hqQ : q ≤ Q)
    {α β u₂ v₂ : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1) (hu₂ : 0 ≤ u₂) (hv₂ : v₂ ≤ 1) :
    |(Int.hyperbolaBoxCard q (-1) (α * (q : ℝ)) (min ((q : ℝ) - 1) (β * (q : ℝ)))
        (max ((Q : ℝ) + 1 - (q : ℝ)) ((⌊u₂ * (Q : ℝ)⌋₊ : ℝ) + 1)) (v₂ * (Q : ℝ)) : ℝ) -
      (β - α) * (Q : ℝ) * ((q.totient : ℝ) / (q : ℝ) *
        fareySliceLen u₂ v₂ ((q : ℝ) / (Q : ℝ)))| ≤
      42 * (q.divisors.card : ℝ) ^ 2 * Real.sqrt (q : ℝ) * (Real.log (q : ℝ) + 1) ^ 2 + 2 := by
  let α₁ : ℝ := α * (q : ℝ)
  let β₁ : ℝ := min ((q : ℝ) - 1) (β * (q : ℝ))
  let α₂ : ℝ := max ((Q : ℝ) + 1 - (q : ℝ)) ((⌊u₂ * (Q : ℝ)⌋₊ : ℝ) + 1)
  let β₂ : ℝ := v₂ * (Q : ℝ)
  let L₁ : ℝ := max 0 (β₁ - α₁)
  let L₂ : ℝ := max 0 (β₂ - α₂)
  let M₁ : ℝ := (β - α) * (q : ℝ)
  let M₂ : ℝ := (Q : ℝ) * fareySliceLen u₂ v₂ ((q : ℝ) / (Q : ℝ))
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hq_le_Q : (q : ℝ) ≤ (Q : ℝ) := Nat.cast_le.mpr hqQ
  have herr_nn :
      0 ≤ 42 * (q.divisors.card : ℝ) ^ 2 * Real.sqrt (q : ℝ) * (Real.log (q : ℝ) + 1) ^ 2 := by
    positivity
  have hdisc_box :
      |(Int.hyperbolaBoxCard q (-1) α₁ β₁ α₂ β₂ : ℝ) -
          (q.totient : ℝ) / (q : ℝ) ^ 2 * L₁ * L₂| ≤
        42 * (q.divisors.card : ℝ) ^ 2 * Real.sqrt (q : ℝ) * (Real.log (q : ℝ) + 1) ^ 2 := by
    by_cases h1 : α₁ ≤ β₁
    · by_cases h2 : α₂ ≤ β₂
      · have hl1 : β₁ - α₁ ≤ (q : ℝ) := by
          linarith [min_le_left ((q : ℝ) - 1) (β * (q : ℝ)), mul_nonneg hα hq_pos.le]
        have hl2 : β₂ - α₂ ≤ (q : ℝ) := by
          linarith [show β₂ ≤ (Q : ℝ) by nlinarith,
            le_max_left ((Q : ℝ) + 1 - (q : ℝ)) ((⌊u₂ * (Q : ℝ)⌋₊ : ℝ) + 1)]
        have hmain := Int.abs_hyperbolaBoxCard_neg_one_sub_le_log hq h1 h2 hl1 hl2
        dsimp only [L₁, L₂]
        rw [max_eq_right (sub_nonneg.mpr h1), max_eq_right (sub_nonneg.mpr h2)]
        exact hmain
      · rw [Int.hyperbolaBoxCard_eq_zero_of_lt_right (not_le.mp h2),
          show L₂ = 0 from max_eq_left (sub_nonpos.mpr (not_le.mp h2).le),
          Nat.cast_zero, mul_zero, sub_self, abs_zero]
        exact herr_nn
    · rw [Int.hyperbolaBoxCard_eq_zero_of_lt_left (not_le.mp h1),
        show L₁ = 0 from max_eq_left (sub_nonpos.mpr (not_le.mp h1).le),
        Nat.cast_zero, mul_zero, zero_mul, sub_self, abs_zero]
      exact herr_nn
  have hL₂_nn : 0 ≤ L₂ := le_max_left 0 _
  have hL₂_le : L₂ ≤ (q : ℝ) := max_le hq_pos.le (by
    linarith [show β₂ ≤ (Q : ℝ) by nlinarith,
      le_max_left ((Q : ℝ) + 1 - (q : ℝ)) ((⌊u₂ * (Q : ℝ)⌋₊ : ℝ) + 1)])
  have hM₁_nn : 0 ≤ M₁ := mul_nonneg (sub_nonneg.mpr hαβ) hq_pos.le
  have hM₁_le : M₁ ≤ (q : ℝ) :=
    (mul_le_mul_of_nonneg_right (by linarith) hq_pos.le).trans_eq (one_mul _)
  have hL₁_sub : |L₁ - M₁| ≤ 1 := by
    have hdiff_le : β₁ - α₁ ≤ M₁ := by linarith [min_le_right ((q : ℝ) - 1) (β * (q : ℝ))]
    have hba := mul_le_mul_of_nonneg_right (by linarith : β - α ≤ 1 - α) hq_pos.le
    have hdiff_ge : M₁ - 1 ≤ β₁ - α₁ := le_sub_iff_add_le.mpr (le_min
      (by dsimp [α₁, M₁] at *; linarith) (by dsimp [α₁, M₁]; linarith))
    exact abs_le.mpr ⟨by linarith [le_max_right 0 (β₁ - α₁)], by linarith [max_le hM₁_nn hdiff_le]⟩
  have hL₂_sub : |L₂ - M₂| ≤ 1 := by
    have hM₂_eq : M₂ = max 0 (β₂ - max ((Q : ℝ) - (q : ℝ)) (u₂ * (Q : ℝ))) :=
      mul_fareySliceLen_div_eq hQ hv₂
    have hmax_lo : max ((Q : ℝ) - (q : ℝ)) (u₂ * (Q : ℝ)) ≤ α₂ := max_le
      ((by linarith : (Q : ℝ) - (q : ℝ) ≤ (Q : ℝ) + 1 - (q : ℝ)).trans (le_max_left _ _))
      ((Nat.lt_floor_add_one (u₂ * (Q : ℝ))).le.trans (le_max_right _ _))
    have hmax_hi : α₂ ≤ max ((Q : ℝ) - (q : ℝ)) (u₂ * (Q : ℝ)) + 1 := max_le
      ((by ring : (Q : ℝ) + 1 - (q : ℝ) = ((Q : ℝ) - (q : ℝ)) + 1).trans_le
        (add_le_add (le_max_left _ _) le_rfl))
      ((by linarith [Nat.floor_le (mul_nonneg hu₂ hQ_pos.le)] :
          (⌊u₂ * (Q : ℝ)⌋₊ : ℝ) + 1 ≤ u₂ * (Q : ℝ) + 1).trans
        (add_le_add (le_max_right _ _) le_rfl))
    have hhi : L₂ ≤ M₂ := hM₂_eq ▸ max_le_max_left 0 (sub_le_sub_left hmax_lo _)
    have hlo : M₂ - 1 ≤ L₂ := by
      rw [hM₂_eq]; rcases le_total 0 (β₂ - max ((Q : ℝ) - (q : ℝ)) (u₂ * (Q : ℝ))) with hm | hm
      · rw [max_eq_right hm]; exact le_trans (by linarith) (le_max_right 0 (β₂ - α₂))
      · rw [max_eq_left hm]; linarith [hL₂_nn]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have htot_le : (q.totient : ℝ) / (q : ℝ) ^ 2 ≤ 1 / (q : ℝ) := by
    calc (q.totient : ℝ) / (q : ℝ) ^ 2
        ≤ (q : ℝ) / (q : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.totient_le q)) (sq_nonneg _)
      _ = 1 / (q : ℝ) := by field_simp [hq_pos.ne']
  have hprod_sub : |L₁ * L₂ - M₁ * M₂| ≤ 2 * (q : ℝ) := by
    calc |L₁ * L₂ - M₁ * M₂|
        = |(L₁ - M₁) * L₂ + M₁ * (L₂ - M₂)| := by ring_nf
      _ ≤ |L₁ - M₁| * L₂ + M₁ * |L₂ - M₂| := by
          refine (abs_add_le _ _).trans_eq ?_
          rw [abs_mul, abs_mul, abs_of_nonneg hL₂_nn, abs_of_nonneg hM₁_nn]
      _ ≤ 1 * (q : ℝ) + (q : ℝ) * 1 :=
          add_le_add (mul_le_mul hL₁_sub hL₂_le hL₂_nn zero_le_one)
            (mul_le_mul hM₁_le hL₂_sub (abs_nonneg _) hq_pos.le)
      _ = 2 * (q : ℝ) := by ring
  have hmain_err :
      |(q.totient : ℝ) / (q : ℝ) ^ 2 * L₁ * L₂ - (q.totient : ℝ) / (q : ℝ) ^ 2 * M₁ * M₂| ≤
        2 := by
    rw [show (q.totient : ℝ) / (q : ℝ) ^ 2 * L₁ * L₂ - (q.totient : ℝ) / (q : ℝ) ^ 2 * M₁ * M₂ =
        ((q.totient : ℝ) / (q : ℝ) ^ 2) * (L₁ * L₂ - M₁ * M₂) by ring,
      abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))]
    calc ((q.totient : ℝ) / (q : ℝ) ^ 2) * |L₁ * L₂ - M₁ * M₂|
        ≤ (1 / (q : ℝ)) * (2 * (q : ℝ)) :=
          mul_le_mul htot_le hprod_sub (abs_nonneg _) (one_div_nonneg.mpr hq_pos.le)
      _ = 2 := by field_simp [hq_pos.ne']
  have hrewrite :
      (q.totient : ℝ) / (q : ℝ) ^ 2 * M₁ * M₂ =
        (β - α) * (Q : ℝ) * ((q.totient : ℝ) / (q : ℝ) *
          fareySliceLen u₂ v₂ ((q : ℝ) / (Q : ℝ))) := by
    dsimp [M₁, M₂]; field_simp [hq_pos.ne']
  rw [← hrewrite]
  exact (abs_sub_le _ ((q.totient : ℝ) / (q : ℝ) ^ 2 * L₁ * L₂) _).trans
    (add_le_add hdisc_box hmain_err)

end FiberAndBoxAsymptotics

/-! ### Quantitative Box Discrepancy and Subinterval Counting Asymptotics -/

namespace Rat

/-- **Quantitative Boca--Cobeli--Zaharescu box discrepancy**
(`\label{thm:farey-neighbor-box-asymptotics}`, quantitative form): for every $Q \ge 1$,
subinterval $[\alpha, \beta] \subseteq [0, 1]$, and box
$(u_1, v_1] \times (u_2, v_2] \subseteq [0, 1]^2$,
$\bigl|\#\{r \in \mathcal{F}_{[0, 1)}(Q) \cap [\alpha, \beta] : \varpi_Q(r) \in
(u_1, v_1] \times (u_2, v_2]\} - \frac{3}{\pi^2}(\beta - \alpha)\,
m((u_1, v_1] \times (u_2, v_2])\,Q^2\bigr| \le
42\,Q\sqrt{Q}\,(\log Q + 1)^6 + (2 + 2(2(\log Q + 1) + 1) + 12/\pi^2)\,Q$. -/
theorem abs_fareyNeighborBoxCard_sub_le {Q : ℕ} (hQ : 1 ≤ Q)
    {α β u₁ v₁ u₂ v₂ : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1)
    (hu₁ : 0 ≤ u₁) (huv₁ : u₁ ≤ v₁) (hv₁ : v₁ ≤ 1) (hu₂ : 0 ≤ u₂) (hv₂ : v₂ ≤ 1) :
    |(fareyNeighborBoxCard Q (Set.Icc α β) (Set.Ioc u₁ v₁ ×ˢ Set.Ioc u₂ v₂) : ℝ) -
        (3 / Real.pi ^ 2) * (β - α) *
          MeasureTheory.fareyTriangleMeasure.real (Set.Ioc u₁ v₁ ×ˢ Set.Ioc u₂ v₂) *
          (Q : ℝ) ^ 2| ≤
      42 * (Q : ℝ) * Real.sqrt (Q : ℝ) * (Real.log (Q : ℝ) + 1) ^ 6 +
        (2 + 2 * (2 * (Real.log (Q : ℝ) + 1) + 1) + 12 / Real.pi ^ 2) * (Q : ℝ) := by
  let g : ℝ → ℝ := fareySliceLen u₂ v₂
  let A : ℕ := ⌊u₁ * (Q : ℝ)⌋₊
  let B : ℕ := ⌊v₁ * (Q : ℝ)⌋₊
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hBQ : B ≤ Q := Nat.floor_le_of_le (by nlinarith)
  have hsub_Icc : Finset.Ioc A B ⊆ Finset.Icc 1 Q := by
    intro q hq
    rcases Finset.mem_Ioc.mp hq with ⟨hq_gt, hq_le⟩
    exact Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt ((Nat.zero_le A).trans_lt hq_gt), hq_le.trans hBQ⟩
  have hcard_Ioc : ((Finset.Ioc A B).card : ℝ) ≤ (Q : ℝ) := by
    rw [Nat.card_Ioc]; exact_mod_cast (Nat.sub_le B A).trans hBQ
  have hg_mono : Monotone g := fareySliceLen_monotone u₂ v₂
  have hg_bounds : ∀ t, 0 ≤ g t ∧ g t ≤ 1 :=
    fun t ↦ ⟨fareySliceLen_nonneg u₂ v₂ t, fareySliceLen_le_one hu₂ v₂ t⟩
  let S₀ : ℝ := ∑ q ∈ Finset.Ioc A B,
    (β - α) * (Q : ℝ) * ((q.totient : ℝ) / (q : ℝ) * g ((q : ℝ) / (Q : ℝ)))
  let S₁ : ℝ := (β - α) * (Q : ℝ) * (6 / Real.pi ^ 2) *
    ∑ q ∈ Finset.Ioc A B, g ((q : ℝ) / (Q : ℝ))
  let S₂ : ℝ := (β - α) * (Q : ℝ) * (6 / Real.pi ^ 2) * ((Q : ℝ) * ∫ t in u₁..v₁, g t)
  have herr1 : |(fareyNeighborBoxCard Q (Set.Icc α β)
      (Set.Ioc u₁ v₁ ×ˢ Set.Ioc u₂ v₂) : ℝ) - S₀| ≤
        42 * (Q : ℝ) * Real.sqrt (Q : ℝ) * (Real.log (Q : ℝ) + 1) ^ 6 + 2 * (Q : ℝ) := by
    rw [card_fareyNeighborBoxFinset_eq_sum hQ hα hv₁ hu₂ hv₂, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hsum_step :
        ∑ q ∈ Finset.Ioc A B,
            |(Int.hyperbolaBoxCard q (-1) (α * (q : ℝ)) (min ((q : ℝ) - 1) (β * (q : ℝ)))
                (max ((Q : ℝ) + 1 - (q : ℝ)) ((⌊u₂ * (Q : ℝ)⌋₊ : ℝ) + 1)) (v₂ * (Q : ℝ)) : ℝ) -
              (β - α) * (Q : ℝ) * ((q.totient : ℝ) / (q : ℝ) * g ((q : ℝ) / (Q : ℝ)))| ≤
          ∑ q ∈ Finset.Ioc A B,
            (42 * ((q.divisors.card : ℝ) ^ 2 * Real.sqrt (q : ℝ) *
              (Real.log (q : ℝ) + 1) ^ 2) + 2) := by
      refine Finset.sum_le_sum fun q hq ↦ ?_
      rcases Finset.mem_Icc.mp (hsub_Icc hq) with ⟨hq1, hqQ⟩
      have hfib := abs_hyperbola_fiber_sub_le hQ hq1 hqQ hα hαβ hβ hu₂ hv₂
      linarith
    refine hsum_step.trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hsub_sum :
        ∑ q ∈ Finset.Ioc A B,
            (q.divisors.card : ℝ) ^ 2 * Real.sqrt (q : ℝ) * (Real.log (q : ℝ) + 1) ^ 2 ≤
          ∑ q ∈ Finset.Icc 1 Q,
            (q.divisors.card : ℝ) ^ 2 * Real.sqrt (q : ℝ) * (Real.log (q : ℝ) + 1) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc fun _ _ _ ↦ by positivity
    have hmom := hsub_sum.trans
      (Nat.sum_Icc_card_divisors_sq_mul_sqrt_mul_log_add_one_sq_le_mul_sqrt hQ)
    nlinarith [hcard_Ioc, hmom]
  have hba0 : 0 ≤ β - α := sub_nonneg.mpr hαβ
  have hbaQ : (β - α) * (Q : ℝ) ≤ (Q : ℝ) := by nlinarith
  have herr2 : |S₀ - S₁| ≤ 2 * (2 * (Real.log (Q : ℝ) + 1) + 1) * (Q : ℝ) := by
    have hdiff : S₀ - S₁ = (β - α) * (Q : ℝ) * ∑ q ∈ Finset.Ioc A B,
        ((q.totient : ℝ) / (q : ℝ) - 6 / Real.pi ^ 2) * g ((q : ℝ) / (Q : ℝ)) := by
      dsimp only [S₀, S₁]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hdiff, abs_mul, abs_of_nonneg (mul_nonneg hba0 hQ_pos.le)]
    exact (mul_le_mul hbaQ (abs_sum_Ioc_totient_div_sub_mul_le hg_mono hg_bounds hQ huv₁ hv₁)
      (abs_nonneg _) hQ_pos.le).trans_eq (by ring)
  have herr3 : |S₁ - S₂| ≤ (12 / Real.pi ^ 2) * (Q : ℝ) := by
    have hdiff : S₁ - S₂ = (β - α) * (Q : ℝ) * (6 / Real.pi ^ 2) *
        (∑ q ∈ Finset.Ioc A B, g ((q : ℝ) / (Q : ℝ)) - (Q : ℝ) * ∫ t in u₁..v₁, g t) := by
      dsimp only [S₁, S₂]; ring
    have hcoeff_nn : 0 ≤ (β - α) * (Q : ℝ) * (6 / Real.pi ^ 2) := by positivity
    have hcoeff_le : (β - α) * (Q : ℝ) * (6 / Real.pi ^ 2) ≤ (6 / Real.pi ^ 2) * (Q : ℝ) := by
      linarith [mul_le_mul_of_nonneg_right hbaQ (by positivity : 0 ≤ 6 / Real.pi ^ 2)]
    rw [hdiff, abs_mul, abs_of_nonneg hcoeff_nn]
    exact (mul_le_mul hcoeff_le
      (abs_sum_Ioc_monotone_sub_mul_integral_le hg_mono hg_bounds hQ hu₁ huv₁)
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hS₂_eq : S₂ = (3 / Real.pi ^ 2) * (β - α) *
      MeasureTheory.fareyTriangleMeasure.real (Set.Ioc u₁ v₁ ×ˢ Set.Ioc u₂ v₂) * (Q : ℝ) ^ 2 := by
    rw [MeasureTheory.fareyTriangleMeasure_real_Ioc_prod_Ioc hu₁ huv₁ hv₁ hu₂]
    dsimp only [S₂, g, fareySliceLen]; ring
  rw [← hS₂_eq]
  exact ((abs_sub_le _ S₀ _).trans (add_le_add herr1 ((abs_sub_le _ S₁ _).trans
    (add_le_add herr2 herr3)))).trans_eq (by ring)

/-- **Theorem (`\label{thm:farey-neighbor-box-asymptotics}`, part 1)**: for every subinterval
$[\alpha, \beta] \subseteq [0, 1]$ and half-open rectangle $R = (u_1, v_1] \times (u_2, v_2]$,
$\lim_{Q \to \infty} \frac{1}{Q^2}\,
\#\{r \in \mathcal{F}_{[0, 1)}(Q) \cap [\alpha, \beta] : \varpi_Q(r) \in R\}
= \frac{3}{\pi^2} (\beta - \alpha) m(R)$. -/
theorem tendsto_fareyNeighborBoxCard_div_sq {α β u₁ v₁ u₂ v₂ : ℝ}
    (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1) :
    Filter.Tendsto
      (fun Q : ℕ ↦
        (fareyNeighborBoxCard Q (Set.Icc α β) (Set.Ioc u₁ v₁ ×ˢ Set.Ioc u₂ v₂) : ℝ) /
          (Q : ℝ) ^ 2)
      Filter.atTop
      (nhds (3 / Real.pi ^ 2 * (β - α) *
        MeasureTheory.fareyTriangleMeasure.real (Set.Ioc u₁ v₁ ×ˢ Set.Ioc u₂ v₂))) := by
  let u₁' : ℝ := max 0 (min 1 u₁)
  let v₁' : ℝ := max 0 (min 1 v₁)
  let u₂' : ℝ := max 0 (min 1 u₂)
  let v₂' : ℝ := max 0 (min 1 v₂)
  have hclamp_meas :
      MeasureTheory.fareyTriangleMeasure.real (Set.Ioc u₁ v₁ ×ˢ Set.Ioc u₂ v₂) =
        MeasureTheory.fareyTriangleMeasure.real (Set.Ioc u₁' v₁' ×ˢ Set.Ioc u₂' v₂') := by
    rw [MeasureTheory.Measure.real_def, MeasureTheory.Measure.real_def,
      MeasureTheory.fareyTriangleMeasure_Ioc_prod_Ioc_clamp]
  have hclamp_card : ∀ Q : ℕ, 1 ≤ Q →
      fareyNeighborBoxCard Q (Set.Icc α β) (Set.Ioc u₁ v₁ ×ˢ Set.Ioc u₂ v₂) =
        fareyNeighborBoxCard Q (Set.Icc α β) (Set.Ioc u₁' v₁' ×ˢ Set.Ioc u₂' v₂') := by
    intro Q hQ; rw [fareyNeighborBoxCard_def, fareyNeighborBoxCard_def]; congr 1; ext r
    rw [mem_fareyNeighborBoxFinset, mem_fareyNeighborBoxFinset]
    refine and_congr_right fun hr ↦ ?_
    have hp := fareyDenPair_mem_Ioc_prod_Ioc hQ
      (fareyHalfOpenFinset_subset_fareyFinset Q (mem_fareyHalfOpenSlice.mp hr).1)
    exact and_congr (MeasureTheory.mem_Ioc_iff_mem_Ioc_clamp hp.1.1 hp.1.2)
      (MeasureTheory.mem_Ioc_iff_mem_Ioc_clamp hp.2.1 hp.2.2)
  rw [hclamp_meas]
  rcases le_or_gt u₁' v₁' with huv₁' | hvu₁'
  · have hlog12 : Filter.Tendsto (fun Q : ℕ ↦ (Real.log (Q : ℝ) + 1) / (Q : ℝ) ^ (1 / 12 : ℝ))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun Q : ℕ ↦ Real.log (Q : ℝ) / (Q : ℝ) ^ (1 / 12 : ℝ))
          Filter.atTop (nhds 0) :=
        (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 12)).tendsto_div_nhds_zero.comp
          tendsto_natCast_atTop_atTop
      have h2 : Filter.Tendsto (fun Q : ℕ ↦ (1 : ℝ) / (Q : ℝ) ^ (1 / 12 : ℝ))
          Filter.atTop (nhds 0) := by
        refine ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 12)).comp
          tendsto_natCast_atTop_atTop).congr fun Q ↦ ?_
        simp [Function.comp, one_div, Real.rpow_neg (Nat.cast_nonneg Q)]
      simpa [add_div] using h1.add h2
    have hlog6 : Filter.Tendsto
        (fun Q : ℕ ↦ 42 * ((Real.log (Q : ℝ) + 1) / (Q : ℝ) ^ (1 / 12 : ℝ)) ^ 6)
        Filter.atTop (nhds 0) := by
      simpa using (hlog12.pow 6).const_mul (42 : ℝ)
    have hlog := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    have hinv : Filter.Tendsto (fun Q : ℕ ↦ (Q : ℝ)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hbound : Filter.Tendsto (fun Q : ℕ ↦
        42 * ((Real.log (Q : ℝ) + 1) / (Q : ℝ) ^ (1 / 12 : ℝ)) ^ 6 +
          (4 * (Real.log (Q : ℝ) / (Q : ℝ)) + (8 + 12 / Real.pi ^ 2) * (Q : ℝ)⁻¹))
        Filter.atTop (nhds 0) := by
      simpa using hlog6.add ((hlog.const_mul 4).add (hinv.const_mul (8 + 12 / Real.pi ^ 2)))
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound
    filter_upwards [Filter.eventually_ge_atTop 1] with Q hQ
    have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
    have hsub := abs_fareyNeighborBoxCard_sub_le (u₁ := u₁') (v₁ := v₁') (u₂ := u₂')
      (v₂ := v₂') hQ hα hαβ hβ (le_max_left 0 _) huv₁'
      (max_le zero_le_one (min_le_left 1 v₁)) (le_max_left 0 _)
      (max_le zero_le_one (min_le_left 1 v₂))
    rw [← hclamp_card Q hQ] at hsub
    set L : ℝ := 3 / Real.pi ^ 2 * (β - α) *
      MeasureTheory.fareyTriangleMeasure.real (Set.Ioc u₁' v₁' ×ˢ Set.Ioc u₂' v₂')
    have hsqrt_pow : ((Q : ℝ) ^ (1 / 12 : ℝ)) ^ 6 = Real.sqrt (Q : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hQpos.le, Real.sqrt_eq_rpow]
      congr 1; norm_num
    have hpow_eq :
        (42 * (Q : ℝ) * Real.sqrt (Q : ℝ) * (Real.log (Q : ℝ) + 1) ^ 6) / (Q : ℝ) ^ 2 =
          42 * ((Real.log (Q : ℝ) + 1) / (Q : ℝ) ^ (1 / 12 : ℝ)) ^ 6 := by
      rw [div_pow, hsqrt_pow]
      have hsq : Real.sqrt (Q : ℝ) * Real.sqrt (Q : ℝ) = (Q : ℝ) := Real.mul_self_sqrt hQpos.le
      have hsq_ne : Real.sqrt (Q : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hQpos).ne'
      field_simp [hQpos.ne', hsq_ne]
      nlinarith [hsq]
    rw [Real.norm_eq_abs, show (fareyNeighborBoxCard Q (Set.Icc α β)
        (Set.Ioc u₁ v₁ ×ˢ Set.Ioc u₂ v₂) : ℝ) / (Q : ℝ) ^ 2 - L =
        ((fareyNeighborBoxCard Q (Set.Icc α β) (Set.Ioc u₁ v₁ ×ˢ Set.Ioc u₂ v₂) : ℝ) -
          L * (Q : ℝ) ^ 2) / (Q : ℝ) ^ 2 from by field_simp [hQpos.ne'],
      abs_div, abs_of_pos (sq_pos_of_pos hQpos)]
    calc _ ≤ (42 * (Q : ℝ) * Real.sqrt (Q : ℝ) * (Real.log (Q : ℝ) + 1) ^ 6 +
          (2 + 2 * (2 * (Real.log (Q : ℝ) + 1) + 1) + 12 / Real.pi ^ 2) * (Q : ℝ)) / (Q : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right (by simpa [L, mul_assoc] using hsub) (sq_nonneg _)
      _ = _ := by
          rw [add_div, hpow_eq]
          congr 1
          field_simp [hQpos.ne']
          ring
  · have hzero_meas :
        MeasureTheory.fareyTriangleMeasure.real (Set.Ioc u₁' v₁' ×ˢ Set.Ioc u₂' v₂') = 0 := by
      rw [MeasureTheory.Measure.real_def,
        MeasureTheory.fareyTriangleMeasure_Ioc_prod_Ioc_eq_zero_of_le_left hvu₁'.le,
        ENNReal.toReal_zero]
    rw [hzero_meas, mul_zero]
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [Filter.eventually_ge_atTop 1] with Q hQ
    rw [hclamp_card Q hQ, fareyNeighborBoxCard_def, Set.Ioc_eq_empty (not_lt.mpr hvu₁'.le),
      Set.empty_prod, fareyNeighborBoxFinset_empty_right, Finset.card_empty, Nat.cast_zero,
      zero_div]

/-- **Theorem (`\label{thm:farey-neighbor-box-asymptotics}`, part 2, half-open)**: for
$0 \le \alpha \le \beta \le 1$,
$\lim_{Q \to \infty} \frac{N_{[\alpha, \beta]}(Q)}{Q^2} = \frac{3}{\pi^2} (\beta - \alpha)$. -/
theorem tendsto_fareySubintervalCount_Icc_div_sq {α β : ℝ}
    (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1) :
    Filter.Tendsto
      (fun Q : ℕ ↦ (fareySubintervalCount (Set.Icc α β) Q : ℝ) / (Q : ℝ) ^ 2)
      Filter.atTop (nhds (3 / Real.pi ^ 2 * (β - α))) := by
  have h := tendsto_fareyNeighborBoxCard_div_sq (u₁ := 0) (v₁ := 1) (u₂ := 0) (v₂ := 1)
    hα hαβ hβ
  simp_rw [fareyNeighborBoxCard_Ioc_prod_Ioc_unit,
    MeasureTheory.fareyTriangleMeasure_real_Ioc_prod_Ioc_unit, mul_one] at h
  exact h

private lemma tendsto_div_sq_of_le_add_one {a b : ℕ → ℕ} {L : ℝ}
    (ha : Filter.Tendsto (fun Q : ℕ ↦ (a Q : ℝ) / (Q : ℝ) ^ 2) Filter.atTop (nhds L))
    (hle₁ : ∀ Q, a Q ≤ b Q + 1) (hle₂ : ∀ Q, b Q ≤ a Q + 1) :
    Filter.Tendsto (fun Q : ℕ ↦ (b Q : ℝ) / (Q : ℝ) ^ 2) Filter.atTop (nhds L) := by
  have hinv : Filter.Tendsto (fun Q : ℕ ↦ (Q : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hinv2 : Filter.Tendsto (fun Q : ℕ ↦ (1 : ℝ) / (Q : ℝ) ^ 2) Filter.atTop (nhds 0) := by
    simpa [one_div, pow_two] using hinv.mul hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using ha.sub hinv2) (by simpa using ha.add hinv2) (fun Q ↦ ?_) (fun Q ↦ ?_)
  · have h : (a Q : ℝ) - 1 ≤ (b Q : ℝ) := by
      have := (Nat.cast_le (α := ℝ)).mpr (hle₁ Q); push_cast at this; linarith
    dsimp only; rw [← one_div, ← sub_div]; exact div_le_div_of_nonneg_right h (sq_nonneg _)
  · have h : (b Q : ℝ) ≤ (a Q : ℝ) + 1 := by exact_mod_cast hle₂ Q
    dsimp only; rw [← one_div, ← add_div]; exact div_le_div_of_nonneg_right h (sq_nonneg _)

/-- **Theorem (`\label{thm:farey-neighbor-box-asymptotics}`, part 2, closed)**: for
$0 \le \alpha \le \beta \le 1$, $\lim_{Q \to \infty} \frac{\overline{N}_{[\alpha, \beta]}(Q)}{Q^2}
= \frac{3}{\pi^2} (\beta - \alpha)$. -/
theorem tendsto_fareyClosedSubintervalCount_Icc_div_sq {α β : ℝ}
    (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1) :
    Filter.Tendsto
      (fun Q : ℕ ↦ (fareyClosedSubintervalCount (Set.Icc α β) Q : ℝ) / (Q : ℝ) ^ 2)
      Filter.atTop (nhds (3 / Real.pi ^ 2 * (β - α))) :=
  tendsto_div_sq_of_le_add_one (tendsto_fareySubintervalCount_Icc_div_sq hα hαβ hβ)
    (fun Q ↦ (fareySubintervalCount_le_fareyClosedSubintervalCount _ Q).trans (Nat.le_succ _))
    (fun Q ↦ fareyClosedSubintervalCount_le_fareySubintervalCount_add_one _ Q)

/-- **Theorem (`\label{thm:farey-neighbor-box-asymptotics}`, part 2, half-open `Ico`)**: for
$0 \le \alpha \le \beta \le 1$,
$\lim_{Q \to \infty} \frac{N_{[\alpha, \beta)}(Q)}{Q^2} = \frac{3}{\pi^2}(\beta - \alpha)$. -/
theorem tendsto_fareySubintervalCount_Ico_div_sq {α β : ℝ}
    (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1) :
    Filter.Tendsto
      (fun Q : ℕ ↦ (fareySubintervalCount (Set.Ico α β) Q : ℝ) / (Q : ℝ) ^ 2)
      Filter.atTop (nhds (3 / Real.pi ^ 2 * (β - α))) := by
  refine tendsto_div_sq_of_le_add_one (tendsto_fareySubintervalCount_Icc_div_sq hα hαβ hβ)
    (fun Q ↦ ?_)
    (fun Q ↦ (Finset.card_le_card
      (fareyHalfOpenSlice_mono Q Set.Ico_subset_Icc_self)).trans (Nat.le_succ _))
  classical
  have hsub : fareyHalfOpenSlice Q (Set.Ico α β) ⊆ fareyHalfOpenSlice Q (Set.Icc α β) :=
    fareyHalfOpenSlice_mono Q Set.Ico_subset_Icc_self
  have hadd := Finset.card_sdiff_add_card_eq_card hsub
  have hle :
      (fareyHalfOpenSlice Q (Set.Icc α β) \ fareyHalfOpenSlice Q (Set.Ico α β)).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun r₁ hr₁ r₂ hr₂ ↦ ?_
    rw [Finset.mem_sdiff, mem_fareyHalfOpenSlice, mem_fareyHalfOpenSlice] at hr₁ hr₂
    have h1 : (r₁ : ℝ) = β :=
      le_antisymm hr₁.1.2.2 (not_lt.mp fun h ↦ hr₁.2 ⟨hr₁.1.1, hr₁.1.2.1, h⟩)
    have h2 : (r₂ : ℝ) = β :=
      le_antisymm hr₂.1.2.2 (not_lt.mp fun h ↦ hr₂.2 ⟨hr₂.1.1, hr₂.1.2.1, h⟩)
    exact Rat.cast_injective (h1.trans h2.symm)
  rw [fareySubintervalCount_def, fareySubintervalCount_def]; omega

/-- **Theorem (`\label{thm:farey-neighbor-box-asymptotics}`, part 2, closed `Ico`)**: for
$0 \le \alpha \le \beta \le 1$,
$\lim_{Q \to \infty} \frac{\overline{N}_{[\alpha, \beta)}(Q)}{Q^2} =
\frac{3}{\pi^2}(\beta - \alpha)$. -/
theorem tendsto_fareyClosedSubintervalCount_Ico_div_sq {α β : ℝ}
    (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1) :
    Filter.Tendsto
      (fun Q : ℕ ↦ (fareyClosedSubintervalCount (Set.Ico α β) Q : ℝ) / (Q : ℝ) ^ 2)
      Filter.atTop (nhds (3 / Real.pi ^ 2 * (β - α))) :=
  tendsto_div_sq_of_le_add_one (tendsto_fareySubintervalCount_Ico_div_sq hα hαβ hβ)
    (fun Q ↦ (fareySubintervalCount_le_fareyClosedSubintervalCount _ Q).trans (Nat.le_succ _))
    (fun Q ↦ fareyClosedSubintervalCount_le_fareySubintervalCount_add_one _ Q)

end Rat
