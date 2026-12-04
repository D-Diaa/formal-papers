module

public import PaperLib.InformationTheory.RateDistortion.ConstrainedQuantizer.Basic
public import PaperLib.InformationTheory.RateDistortion.ConstrainedQuantizer.Defs
public import PaperLib.InformationTheory.RateDistortion.ConstrainedQuantizer.IntervalMeasure

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Multi-Point Optimal Constrained Quantizers for Uniform Interval Distributions

Exact multi-point (`n ≥ 2`) optimal constrained quantizer characterization for the uniform
probability measure `intervalUniformMeasure A B` on `[A, B]` constrained to `[d, e]` in the
overlapping case (`d < B`, `A < e`):

1. **Multi-point codebooks**: explicit definitions and cardinality lemmas for the four canonical
   optimal codebooks: `intervalUniformInteriorCodebook`, `intervalUniformLeftClampedCodebook`,
   `intervalUniformRightClampedCodebook`, and `intervalUniformTwoClampedCodebook`.
2. **Support clamping and full cardinality**: every optimal `n`-point codebook for `n ≥ 2` on
   `[d, e]` has full cardinality `n` and lies inside `[max d A, min e B]`.
3. **Bregman optimality across all four regimes**: Voronoi splitting, unified endpoint-and-cubic
   Bregman comparison, uniqueness and exact minimum quadratic error in the interior, left-clamped,
   right-clamped, and two-clamped regimes, equivalence of the two-clamped threshold
   `1 + (e - d) / (2 * min (d - A) (B - e)) < n`, and exhaustiveness of the four regimes.

## Main declarations

- `PaperLib.InformationTheory.intervalUniformInteriorCodebook`,
  `PaperLib.InformationTheory.intervalUniformLeftClampedCodebook`,
  `PaperLib.InformationTheory.intervalUniformRightClampedCodebook`,
  `PaperLib.InformationTheory.intervalUniformTwoClampedCodebook`.
- `PaperLib.InformationTheory.IsConstrainedOptimalSet.card_eq_of_intervalUniformMeasure`,
  `IsConstrainedOptimalSet.subset_inter_interval_of_intervalUniformMeasure`
  (in `PaperLib.InformationTheory`).
- `PaperLib.InformationTheory.isConstrainedOptimalSet_intervalUniformMeasure_interior`,
  `PaperLib.InformationTheory.constrainedQuantizationError_intervalUniformMeasure_interior`,
  `PaperLib.InformationTheory.isConstrainedOptimalSet_intervalUniformMeasure_leftClamped`,
  `PaperLib.InformationTheory.constrainedQuantizationError_intervalUniformMeasure_leftClamped`,
  `PaperLib.InformationTheory.isConstrainedOptimalSet_intervalUniformMeasure_rightClamped`,
  `PaperLib.InformationTheory.constrainedQuantizationError_intervalUniformMeasure_rightClamped`,
  `PaperLib.InformationTheory.isConstrainedOptimalSet_intervalUniformMeasure_twoClamped`,
  `PaperLib.InformationTheory.constrainedQuantizationError_intervalUniformMeasure_twoClamped`,
  `PaperLib.InformationTheory.intervalUniform_twoClamped_iff`,
  `PaperLib.InformationTheory.intervalUniform_regimes_exhaustive`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

noncomputable section

namespace PaperLib.InformationTheory

/-! ### Multi-Point Overlapping Uniform Interval Codebooks -/

section Codebooks

private theorem fin_cast_affine_inj {n : ℕ} {c s : ℝ} (hs : s ≠ 0) :
    Function.Injective fun i : Fin n ↦ c + (i : ℝ) * s := fun _ _ h ↦
  Fin.ext (Nat.cast_injective (mul_right_cancel₀ hs (add_left_cancel h)))

/-- Optimal `n`-point interior codebook on `[A, B]` (`0`-indexed `i : Fin n`). -/
def intervalUniformInteriorCodebook (n : ℕ) (A B : ℝ) : Finset ℝ :=
  Finset.univ.image fun i : Fin n ↦ A + (2 * (i : ℝ) + 1) / (2 * n) * (B - A)

/-- Definitional unfolding of `PaperLib.InformationTheory.intervalUniformInteriorCodebook`. -/
theorem intervalUniformInteriorCodebook_def (n : ℕ) (A B : ℝ) :
    intervalUniformInteriorCodebook n A B =
      Finset.univ.image fun i : Fin n ↦ A + (2 * (i : ℝ) + 1) / (2 * n) * (B - A) := by rfl

/-- Cardinality of `intervalUniformInteriorCodebook n A B` when `A < B`. -/
@[simp, grind =]
theorem card_intervalUniformInteriorCodebook (n : ℕ) {A B : ℝ} (hAB : A < B) :
    (intervalUniformInteriorCodebook n A B).card = n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [intervalUniformInteriorCodebook_def]
  have hne : (B - A) / (n : ℝ) ≠ 0 :=
    div_ne_zero (sub_pos.2 hAB).ne' (Nat.cast_ne_zero.2 hn0)
  have heq : (fun i : Fin n ↦ A + (2 * (i : ℝ) + 1) / (2 * n) * (B - A)) =
      fun i : Fin n ↦ (A + (B - A) / (2 * n)) + (i : ℝ) * ((B - A) / n) := by
    ext i; field_simp [Nat.cast_ne_zero.2 hn0]; ring
  rw [intervalUniformInteriorCodebook_def, heq,
    Finset.card_image_of_injective _ (fin_cast_affine_inj hne), Finset.card_fin]

/-- Optimal `n`-point left-clamped codebook on `[d, B]`. -/
def intervalUniformLeftClampedCodebook (n : ℕ) (d B : ℝ) : Finset ℝ :=
  Finset.univ.image fun i : Fin n ↦ d + 2 * (i : ℝ) / (2 * n - 1) * (B - d)

/-- Definitional unfolding of `PaperLib.InformationTheory.intervalUniformLeftClampedCodebook`. -/
theorem intervalUniformLeftClampedCodebook_def (n : ℕ) (d B : ℝ) :
    intervalUniformLeftClampedCodebook n d B =
      Finset.univ.image fun i : Fin n ↦ d + 2 * (i : ℝ) / (2 * n - 1) * (B - d) := by rfl

/-- Cardinality of `intervalUniformLeftClampedCodebook n d B` when `1 ≤ n` and `d < B`. -/
@[simp, grind =]
theorem card_intervalUniformLeftClampedCodebook {n : ℕ} (hn : 1 ≤ n) {d B : ℝ} (hdB : d < B) :
    (intervalUniformLeftClampedCodebook n d B).card = n := by
  have h2n : (2 * (n : ℝ) - 1) ≠ 0 := by
    have : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
    linarith
  have hne : 2 * (B - d) / (2 * n - 1) ≠ 0 := div_ne_zero (by linarith) h2n
  have heq : (fun i : Fin n ↦ d + 2 * (i : ℝ) / (2 * n - 1) * (B - d)) =
      fun i : Fin n ↦ d + (i : ℝ) * (2 * (B - d) / (2 * n - 1)) := by
    ext i; ring
  rw [intervalUniformLeftClampedCodebook_def, heq,
    Finset.card_image_of_injective _ (fin_cast_affine_inj hne), Finset.card_fin]

/-- Optimal `n`-point right-clamped codebook on `[A, e]`. -/
def intervalUniformRightClampedCodebook (n : ℕ) (A e : ℝ) : Finset ℝ :=
  Finset.univ.image fun i : Fin n ↦ e - 2 * ((n : ℝ) - 1 - i) / (2 * n - 1) * (e - A)

/-- Definitional unfolding of `PaperLib.InformationTheory.intervalUniformRightClampedCodebook`. -/
theorem intervalUniformRightClampedCodebook_def (n : ℕ) (A e : ℝ) :
    intervalUniformRightClampedCodebook n A e =
      Finset.univ.image fun i : Fin n ↦
        e - 2 * ((n : ℝ) - 1 - i) / (2 * n - 1) * (e - A) := by rfl

/-- Cardinality of `intervalUniformRightClampedCodebook n A e` when `1 ≤ n` and `A < e`. -/
@[simp, grind =]
theorem card_intervalUniformRightClampedCodebook {n : ℕ} (hn : 1 ≤ n) {A e : ℝ} (hAe : A < e) :
    (intervalUniformRightClampedCodebook n A e).card = n := by
  have h2n : (2 * (n : ℝ) - 1) ≠ 0 := by
    have : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
    linarith
  have hne : 2 * (e - A) / (2 * n - 1) ≠ 0 := div_ne_zero (by linarith) h2n
  have heq : (fun i : Fin n ↦ e - 2 * ((n : ℝ) - 1 - i) / (2 * n - 1) * (e - A)) =
      fun i : Fin n ↦ (e - 2 * ((n : ℝ) - 1) / (2 * n - 1) * (e - A)) +
        (i : ℝ) * (2 * (e - A) / (2 * n - 1)) := by
    ext i; ring
  rw [intervalUniformRightClampedCodebook_def, heq,
    Finset.card_image_of_injective _ (fin_cast_affine_inj hne), Finset.card_fin]

/-- Optimal `n`-point two-clamped uniform grid on `[d, e]` (`n ≥ 2`). -/
def intervalUniformTwoClampedCodebook (n : ℕ) (d e : ℝ) : Finset ℝ :=
  Finset.univ.image fun i : Fin n ↦ d + (i : ℝ) / ((n : ℝ) - 1) * (e - d)

/-- Definitional unfolding of `PaperLib.InformationTheory.intervalUniformTwoClampedCodebook`. -/
theorem intervalUniformTwoClampedCodebook_def (n : ℕ) (d e : ℝ) :
    intervalUniformTwoClampedCodebook n d e =
      Finset.univ.image fun i : Fin n ↦ d + (i : ℝ) / ((n : ℝ) - 1) * (e - d) := by rfl

/-- Cardinality of `intervalUniformTwoClampedCodebook n d e` when `2 ≤ n` and `d < e`. -/
@[simp, grind =]
theorem card_intervalUniformTwoClampedCodebook {n : ℕ} (hn : 2 ≤ n) {d e : ℝ} (hde : d < e) :
    (intervalUniformTwoClampedCodebook n d e).card = n := by
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.2 hn
    linarith
  have hne : (e - d) / ((n : ℝ) - 1) ≠ 0 := div_ne_zero (sub_pos.2 hde).ne' hn1
  have heq : (fun i : Fin n ↦ d + (i : ℝ) / ((n : ℝ) - 1) * (e - d)) =
      fun i : Fin n ↦ d + (i : ℝ) * ((e - d) / ((n : ℝ) - 1)) := by
    ext i; ring
  rw [intervalUniformTwoClampedCodebook_def, heq,
    Finset.card_image_of_injective _ (fin_cast_affine_inj hne), Finset.card_fin]

end Codebooks

/-! ### Support Clamping and Full Cardinality -/

section ClampingAndCardinality

private theorem dist_clamp_le {A B d e : ℝ} (hAB : A < B) (hde : d < e) (hdB : d < B)
    (hAe : A < e) {x a : ℝ} (hx : x ∈ Set.Icc A B) (ha : a ∈ Set.Icc d e) :
    dist x (min (max a (max d A)) (min e B)) ≤ dist x a := by
  let d_star := max d A
  let e_star := min e B
  have hds_es : d_star < e_star := lt_min (max_lt hde hAe) (max_lt hdB hAB)
  rcases lt_or_ge a d_star with ha_lt | ha_ge
  · have hds_eq : d_star = A := by
      rcases max_cases d A with ⟨h, _⟩ | ⟨h, _⟩ <;> [linarith [ha.1]; exact h]
    rw [min_eq_left ((max_eq_right ha_lt.le).symm ▸ hds_es.le), max_eq_right ha_lt.le,
      hds_eq, Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hx.1),
      abs_of_nonneg (by linarith [hx.1, hds_eq ▸ ha_lt])]
    linarith [hds_eq ▸ ha_lt]
  · rcases lt_or_ge e_star a with ha_gt | ha_le
    · have hes_eq : e_star = B := by
        rcases min_cases e B with ⟨h, _⟩ | ⟨h, _⟩ <;> [linarith [ha.2]; exact h]
      rw [max_eq_left ha_ge, min_eq_right ha_gt.le, hes_eq, Real.dist_eq, Real.dist_eq,
        abs_of_nonpos (sub_nonpos.2 hx.2), abs_of_nonpos (by linarith [hx.2, hes_eq ▸ ha_gt])]
      linarith [hes_eq ▸ ha_gt]
    · rw [max_eq_left ha_ge, min_eq_left ha_le]

private theorem infDist_clamp_le {A B d e : ℝ} (hAB : A < B) (hde : d < e) (hdB : d < B)
    (hAe : A < e) {γ : Finset ℝ} (hγ : γ.Nonempty) (hγS : (γ : Set ℝ) ⊆ Set.Icc d e)
    {x : ℝ} (hx : x ∈ Set.Icc A B) :
    Metric.infDist x ((γ.image fun a ↦ min (max a (max d A)) (min e B) : Finset ℝ) : Set ℝ) ≤
      Metric.infDist x (γ : Set ℝ) := by
  let clamp : ℝ → ℝ := fun a ↦ min (max a (max d A)) (min e B)
  rw [infDist_coe_finset_eq_inf' x (hγ.image _), infDist_coe_finset_eq_inf' x hγ]
  refine Finset.le_inf' hγ _ fun a ha ↦ ?_
  exact (Finset.inf'_le (fun z ↦ dist x z) (Finset.mem_image_of_mem clamp ha)).trans
    (dist_clamp_le hAB hde hdB hAe hx (hγS ha))

private theorem card_clamp_eq_of_isConstrainedOptimalSet {n : ℕ} {A B d e : ℝ}
    (hAB : A < B) (hde : d < e) (hdB : d < B) (hAe : A < e) {γ : Finset ℝ}
    (hopt : IsConstrainedOptimalSet n 2 (intervalUniformMeasure A B) (Set.Icc d e) γ) :
    (γ.image fun a ↦ min (max a (max d A)) (min e B)).card = n := by
  let clamp : ℝ → ℝ := fun a ↦ min (max a (max d A)) (min e B)
  let γ' := γ.image clamp
  have hds_es : max d A < min e B := lt_min (max_lt hde hAe) (max_lt hdB hAB)
  have hγ'_sub : (γ' : Set ℝ) ⊆ Set.Icc d e := by
    intro z hz
    rcases Finset.mem_coe.1 hz |> Finset.mem_image.1 with ⟨a, _, rfl⟩
    exact ⟨(le_max_left d A).trans (le_min (le_max_right _ _) hds_es.le),
      (min_le_right _ _).trans (min_le_left e B)⟩
  by_contra hne
  have hlt : γ'.card < n := lt_of_le_of_ne (Finset.card_image_le.trans hopt.card_le) hne
  obtain ⟨b, hb_oo, hb_not⟩ := Set.Infinite.exists_notMem_finset (Set.Ioo_infinite hds_es) γ'
  have hbS : b ∈ Set.Icc d e :=
    ⟨(le_max_left d A).trans hb_oo.1.le, hb_oo.2.le.trans (min_le_left e B)⟩
  have hopen : IsOpen (Metric.openVoronoiCell ((insert b γ' : Finset ℝ) : Set ℝ) b) :=
    Metric.isOpen_openVoronoiCell_of_finite (insert b γ').finite_toSet b
  obtain ⟨ε, hε_pos, hball⟩ :=
    Metric.isOpen_iff.1 hopen b (Metric.self_mem_openVoronoiCell _ b)
  let δ : ℝ := min ε (min (b - A) (B - b))
  have hAb : A < b := (le_max_right d A).trans_lt hb_oo.1
  have hbB : b < B := hb_oo.2.trans_le (min_le_right e B)
  have hδ_pos : 0 < δ := lt_min hε_pos (lt_min (sub_pos.2 hAb) (sub_pos.2 hbB))
  have hδ_le_eps : δ ≤ ε := min_le_left _ _
  have hδ_le_bA : δ ≤ b - A := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le_Bb : δ ≤ B - b := (min_le_right _ _).trans (min_le_right _ _)
  have hpos_open : 0 < intervalUniformMeasure A B
      (Metric.openVoronoiCell ((insert b γ' : Finset ℝ) : Set ℝ) b) := by
    have hsub_ball : Set.Ioo (b - δ) (b + δ) ⊆
        Metric.openVoronoiCell ((insert b γ' : Finset ℝ) : Set ℝ) b := fun x hx ↦
      hball (by rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]; exact ⟨by linarith [hx.2],
        by linarith [hx.1]⟩)
    exact (intervalUniformMeasure_Ioo_pos (by linarith) (by linarith) (by linarith)).trans_le
      (measure_mono hsub_ball)
  have : IsProbabilityMeasure (intervalUniformMeasure A B) :=
    isProbabilityMeasure_intervalUniformMeasure hAB
  have hP := hasFiniteMoment_intervalUniformMeasure hAB (ENNReal.ofReal 2)
  have hlt_dist : constrainedDistortion 2 (intervalUniformMeasure A B) (insert b γ') <
      constrainedDistortion 2 (intervalUniformMeasure A B) γ' :=
    constrainedDistortion_lt_of_openVoronoiCell_pos (by norm_num) hP
      (hopt.nonempty.image clamp) hb_not hpos_open
  have hle_dist : constrainedDistortion 2 (intervalUniformMeasure A B) γ' ≤
      constrainedDistortion 2 (intervalUniformMeasure A B) γ := by
    rw [constrainedDistortion_intervalUniformMeasure hAB,
      constrainedDistortion_intervalUniformMeasure hAB]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hcont : ∀ β : Finset ℝ, IntervalIntegrable
        (fun x ↦ Metric.infDist x (β : Set ℝ) ^ (2 : ℝ)) volume A B := fun β ↦
      ((Metric.continuous_infDist_pt (β : Set ℝ)).rpow_const
        (fun _ ↦ Or.inr (by norm_num))).intervalIntegrable A B
    refine intervalIntegral.integral_mono_on hAB.le (hcont γ') (hcont γ)
      fun x hx ↦ Real.rpow_le_rpow Metric.infDist_nonneg
        (infDist_clamp_le hAB hde hdB hAe hopt.nonempty hopt.subset hx) (by norm_num)
  have hge := hopt.le_distortion (Finset.insert_nonempty b γ')
    (Finset.coe_insert b γ' ▸ Set.insert_subset_iff.2 ⟨hbS, hγ'_sub⟩)
    ((Finset.card_insert_of_notMem hb_not).symm ▸ hlt)
  linarith

/-- Any optimal `n`-point codebook for `intervalUniformMeasure A B` on `[d, e]` (`n ≥ 2`, `d < B`,
`A < e`) has full cardinality `n`. -/
theorem IsConstrainedOptimalSet.card_eq_of_intervalUniformMeasure {n : ℕ}
    {A B d e : ℝ} (hAB : A < B) (hde : d < e) (hdB : d < B) (hAe : A < e) {γ : Finset ℝ}
    (hopt : IsConstrainedOptimalSet n 2 (intervalUniformMeasure A B) (Set.Icc d e) γ) :
    γ.card = n :=
  le_antisymm hopt.card_le
    ((card_clamp_eq_of_isConstrainedOptimalSet hAB hde hdB hAe hopt) ▸ Finset.card_image_le)

/-- Any optimal `n`-point codebook for `intervalUniformMeasure A B` on `[d, e]` (`2 ≤ n`, `d < B`,
`A < e`) lies inside `[max d A, min e B]`. -/
theorem IsConstrainedOptimalSet.subset_inter_interval_of_intervalUniformMeasure {n : ℕ}
    (hn : 2 ≤ n) {A B d e : ℝ} (hAB : A < B) (hde : d < e) (hdB : d < B) (hAe : A < e)
    {γ : Finset ℝ}
    (hopt : IsConstrainedOptimalSet n 2 (intervalUniformMeasure A B) (Set.Icc d e) γ) :
    (γ : Set ℝ) ⊆ Set.Icc (max d A) (min e B) := by
  let clamp : ℝ → ℝ := fun a ↦ min (max a (max d A)) (min e B)
  let γ' := γ.image clamp
  have hγ'_card : γ'.card = n := card_clamp_eq_of_isConstrainedOptimalSet hAB hde hdB hAe hopt
  have hinj : Set.InjOn clamp γ := Finset.card_image_iff.1
    (hγ'_card.trans (hopt.card_eq_of_intervalUniformMeasure hAB hde hdB hAe).symm)
  have hds_es : max d A < min e B := lt_min (max_lt hde hAe) (max_lt hdB hAB)
  have hγ'_sub : (γ' : Set ℝ) ⊆ Set.Icc (max d A) (min e B) := by
    intro z hz
    rcases Finset.mem_coe.1 hz |> Finset.mem_image.1 with ⟨a, _, rfl⟩
    exact ⟨le_min (le_max_right _ _) hds_es.le, min_le_right _ _⟩
  intro a₀ ha₀
  by_contra ha₀_out
  have ha₀S := hopt.subset ha₀
  have : IsProbabilityMeasure (intervalUniformMeasure A B) :=
    isProbabilityMeasure_intervalUniformMeasure hAB
  have hP := hasFiniteMoment_intervalUniformMeasure hAB (ENNReal.ofReal 2)
  have hf_int : Integrable (fun x ↦ Metric.infDist x (γ' : Set ℝ) ^ (2 : ℝ))
      (intervalUniformMeasure A B) := integrable_infDist_rpow (by norm_num) hP γ'
  have hg_int : Integrable (fun x ↦ Metric.infDist x (γ : Set ℝ) ^ (2 : ℝ))
      (intervalUniformMeasure A B) := integrable_infDist_rpow (by norm_num) hP γ
  have hle_ae : ∀ᵐ x ∂intervalUniformMeasure A B,
      Metric.infDist x (γ' : Set ℝ) ^ (2 : ℝ) ≤ Metric.infDist x (γ : Set ℝ) ^ (2 : ℝ) := by
    have hae_mem : ∀ᵐ x ∂intervalUniformMeasure A B, x ∈ Set.Icc A B := by
      rw [ae_iff, intervalUniformMeasure_def, smul_apply, smul_eq_mul,
        Measure.restrict_apply' measurableSet_Icc,
        show {a : ℝ | a ∉ Set.Icc A B} ∩ Set.Icc A B = ∅ by ext; simp, measure_empty, mul_zero]
    filter_upwards [hae_mem] with x hx
    exact Real.rpow_le_rpow Metric.infDist_nonneg
      (infDist_clamp_le hAB hde hdB hAe hopt.nonempty hopt.subset hx) (by norm_num)
  have hlt_dist : constrainedDistortion 2 (intervalUniformMeasure A B) γ' <
      constrainedDistortion 2 (intervalUniformMeasure A B) γ := by
    suffices hpos_sub : ∃ u v : ℝ, A ≤ u ∧ u < v ∧ v ≤ B ∧ ∀ x ∈ Set.Ioo u v,
        Metric.infDist x (γ' : Set ℝ) ^ (2 : ℝ) < Metric.infDist x (γ : Set ℝ) ^ (2 : ℝ) by
      obtain ⟨u, v, hAu, huv, hvB, hlt_pt⟩ := hpos_sub
      have hint_pos : 0 < ∫ x, (Metric.infDist x (γ : Set ℝ) ^ (2 : ℝ) -
          Metric.infDist x (γ' : Set ℝ) ^ (2 : ℝ)) ∂intervalUniformMeasure A B :=
        (integral_pos_iff_support_of_nonneg_ae (hle_ae.mono fun _ h ↦ sub_nonneg.2 h)
          (hg_int.sub hf_int)).2 ((intervalUniformMeasure_Ioo_pos hAu huv hvB).trans_le
            (measure_mono fun x hx ↦ sub_ne_zero.2 (hlt_pt x hx).ne'))
      rw [integral_sub hg_int hf_int] at hint_pos
      rw [constrainedDistortion_def, constrainedDistortion_def]
      linarith
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at ha₀_out
    rcases ha₀_out with ha₀_lt | ha₀_gt
    · have hds_eq : max d A = A := by
        rcases max_cases d A with ⟨h, _⟩ | ⟨h, _⟩ <;> [linarith [ha₀S.1]; exact h]
      have ha₀A : a₀ < A := hds_eq ▸ ha₀_lt
      have hcA : clamp a₀ = A := by
        simp [clamp, hds_eq, max_eq_right ha₀A.le, min_eq_left (le_min hAe.le hAB.le)]
      have hA_mem : A ∈ γ' := hcA ▸ Finset.mem_image_of_mem clamp ha₀
      have her_ne : (γ'.erase A).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hA_mem, hγ'_card]; omega
      let b : ℝ := (γ'.erase A).min' her_ne
      have hb_mem : b ∈ γ'.erase A := Finset.min'_mem _ her_ne
      have hAb : A < b := lt_of_le_of_ne (hds_eq ▸ (hγ'_sub (Finset.mem_of_mem_erase hb_mem)).1)
        (Finset.ne_of_mem_erase hb_mem).symm
      let m : ℝ := min B ((A + b) / 2)
      refine ⟨A, m, le_rfl, lt_min hAB (by linarith), min_le_left _ _, fun x hx ↦ ?_⟩
      have hxm : x < (A + b) / 2 := hx.2.trans_le (min_le_right _ _)
      have hinf' : Metric.infDist x (γ' : Set ℝ) = x - A := by
        rw [infDist_coe_finset_eq_inf' x (hopt.nonempty.image clamp)]
        refine le_antisymm ((Finset.inf'_le (fun z ↦ dist x z) hA_mem).trans_eq
          (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hx.1.le)])) ?_
        refine Finset.le_inf' (hopt.nonempty.image clamp) _ fun z hz ↦ ?_
        rcases eq_or_ne z A with rfl | hzA
        · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hx.1.le)]
        · have hbz : b ≤ z := Finset.min'_le _ z (Finset.mem_erase.2 ⟨hzA, hz⟩)
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 (by linarith))]; linarith
      have hlt_all : ∀ a ∈ γ, x - A < dist x a := fun a ha ↦ by
        rcases eq_or_ne a a₀ with rfl | haa₀
        · rw [Real.dist_eq, abs_of_nonneg (by linarith [hx.1, ha₀A])]; linarith
        · have hbc : b ≤ clamp a := Finset.min'_le _ _ (Finset.mem_erase.2
            ⟨fun hca ↦ haa₀ (hinj ha ha₀ (hca.trans hcA.symm)), Finset.mem_image_of_mem clamp ha⟩)
          have hxc : x - A < dist x (clamp a) := by
            rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 (by linarith))]; linarith
          exact hxc.trans_le (dist_clamp_le hAB hde hdB hAe
            ⟨hx.1.le, hx.2.le.trans (min_le_left _ _)⟩ (hopt.subset ha))
      have hinf_gt : x - A < Metric.infDist x (γ : Set ℝ) := by
        rw [infDist_coe_finset_eq_inf' x hopt.nonempty]
        exact (Finset.lt_inf'_iff hopt.nonempty).2 hlt_all
      rw [hinf', Real.rpow_two, Real.rpow_two]
      exact sq_lt_sq' (by linarith [hx.1, Metric.infDist_nonneg (x := x) (s := (γ : Set ℝ))])
        hinf_gt
    · have hes_eq : min e B = B := by
        rcases min_cases e B with ⟨h, _⟩ | ⟨h, _⟩ <;> [linarith [ha₀S.2]; exact h]
      have hBa₀ : B < a₀ := hes_eq ▸ ha₀_gt
      have hcB : clamp a₀ = B := by
        simp [clamp, hes_eq, max_eq_left ((max_le hdB.le hAB.le).trans hBa₀.le),
          min_eq_right hBa₀.le]
      have hB_mem : B ∈ γ' := hcB ▸ Finset.mem_image_of_mem clamp ha₀
      have her_ne : (γ'.erase B).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hB_mem, hγ'_card]; omega
      let b : ℝ := (γ'.erase B).max' her_ne
      have hb_mem : b ∈ γ'.erase B := Finset.max'_mem _ her_ne
      have hbB : b < B := lt_of_le_of_ne (hes_eq ▸ (hγ'_sub (Finset.mem_of_mem_erase hb_mem)).2)
        (Finset.ne_of_mem_erase hb_mem)
      let m : ℝ := max A ((b + B) / 2)
      refine ⟨m, B, le_max_left _ _, max_lt hAB (by linarith), le_rfl, fun x hx ↦ ?_⟩
      have hmx : (b + B) / 2 < x := (le_max_right _ _).trans_lt hx.1
      have hinf' : Metric.infDist x (γ' : Set ℝ) = B - x := by
        rw [infDist_coe_finset_eq_inf' x (hopt.nonempty.image clamp)]
        refine le_antisymm ((Finset.inf'_le (fun z ↦ dist x z) hB_mem).trans_eq
          (by rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hx.2.le)]; ring)) ?_
        refine Finset.le_inf' (hopt.nonempty.image clamp) _ fun z hz ↦ ?_
        rcases eq_or_ne z B with rfl | hzB
        · rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hx.2.le)]; linarith
        · have hzb : z ≤ b := Finset.le_max' _ z (Finset.mem_erase.2 ⟨hzB, hz⟩)
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (by linarith))]; linarith
      have hlt_all : ∀ a ∈ γ, B - x < dist x a := fun a ha ↦ by
        rcases eq_or_ne a a₀ with rfl | haa₀
        · rw [Real.dist_eq, abs_of_nonpos (by linarith [hx.2, hBa₀])]; linarith
        · have hcb : clamp a ≤ b := Finset.le_max' _ _ (Finset.mem_erase.2
            ⟨fun hcb ↦ haa₀ (hinj ha ha₀ (hcb.trans hcB.symm)), Finset.mem_image_of_mem clamp ha⟩)
          have hxc : B - x < dist x (clamp a) := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (by linarith))]; linarith
          exact hxc.trans_le (dist_clamp_le hAB hde hdB hAe
            ⟨(le_max_left _ _).trans hx.1.le, hx.2.le⟩ (hopt.subset ha))
      have hinf_gt : B - x < Metric.infDist x (γ : Set ℝ) := by
        rw [infDist_coe_finset_eq_inf' x hopt.nonempty]
        exact (Finset.lt_inf'_iff hopt.nonempty).2 hlt_all
      rw [hinf', Real.rpow_two, Real.rpow_two]
      exact sq_lt_sq' (by linarith [hx.2, Metric.infDist_nonneg (x := x) (s := (γ : Set ℝ))])
        hinf_gt
  have hge := hopt.le_distortion (hopt.nonempty.image clamp)
    (hγ'_sub.trans (Set.Icc_subset_Icc (le_max_left d A) (min_le_left e B)))
    (hγ'_card ▸ le_rfl)
  linarith

end ClampingAndCardinality

/-! ### Voronoi Splitting and Master Bregman Optimality -/

section MasterOptimality

private def voronoiBreak {n : ℕ} (A B : ℝ) (a : Fin n → ℝ) (k : ℕ) : ℝ :=
  if k = 0 then A else if hk : k < n then (a ⟨k - 1, by omega⟩ + a ⟨k, hk⟩) / 2 else B

private theorem voronoiBreak_zero {n : ℕ} (A B : ℝ) (a : Fin n → ℝ) :
    voronoiBreak A B a 0 = A := by
  simp [voronoiBreak]

private theorem voronoiBreak_of_lt {n : ℕ} {A B : ℝ} {a : Fin n → ℝ} {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < n) :
    voronoiBreak A B a k = (a ⟨k - 1, by omega⟩ + a ⟨k, hkn⟩) / 2 := by
  dsimp only [voronoiBreak]
  split_ifs
  · omega
  · rfl

private theorem voronoiBreak_of_le {n : ℕ} (hn : 1 ≤ n) {A B : ℝ} {a : Fin n → ℝ} {k : ℕ}
    (hnk : n ≤ k) :
    voronoiBreak A B a k = B := by
  dsimp only [voronoiBreak]
  split_ifs with h0 hlt
  · omega
  · omega
  · rfl

private theorem voronoiBreak_of_ge_one {n : ℕ} {A B : ℝ} {a : Fin n → ℝ} (hn : 1 ≤ n) :
    voronoiBreak A B a n = B :=
  voronoiBreak_of_le hn le_rfl

private def finClamp {n : ℕ} (hn : 1 ≤ n) (k : ℕ) : Fin n :=
  ⟨min k (n - 1), by omega⟩

private theorem finClamp_of_lt {n : ℕ} (hn : 1 ≤ n) {k : ℕ} (hk : k < n) :
    finClamp hn k = ⟨k, hk⟩ := by
  ext; simp [finClamp]; omega

private theorem intervalIntegral_infDist_voronoi_split {n : ℕ} (hn : 2 ≤ n) {A B : ℝ}
    (hAB : A < B) {a : Fin n → ℝ} (ha_mono : StrictMono a) (haA : A ≤ a ⟨0, by omega⟩)
    (haB : a ⟨n - 1, by omega⟩ ≤ B) (γ : Finset ℝ) (hγ_eq : Finset.univ.image a = γ) :
    (B - A) * constrainedDistortion 2 (intervalUniformMeasure A B) γ =
      ∑ k ∈ Finset.range n,
        ∫ x in voronoiBreak A B a k..voronoiBreak A B a (k + 1),
          (x - a (finClamp (by omega : 1 ≤ n) k)) ^ 2 := by
  have hn1 : 1 ≤ n := by omega
  have : NeZero n := ⟨by omega⟩
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let p := voronoiBreak A B a
  have hp0 : p 0 = A := voronoiBreak_zero A B a
  have hpn : p n = B := voronoiBreak_of_ge_one hn1
  have hp_mono : ∀ k < n, p k ≤ p (k + 1) := fun k hk ↦ by
    dsimp only [p]
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [voronoiBreak_zero, voronoiBreak_of_lt le_rfl (by omega)]
      have h01 : a ⟨0, by omega⟩ < a ⟨1, by omega⟩ := ha_mono (Fin.mk_lt_mk.2 (by omega))
      linarith
    · rcases lt_or_ge (k + 1) n with hk1n | hnk1
      · rw [voronoiBreak_of_lt (by omega) hk, voronoiBreak_of_lt (by omega) hk1n,
          show (⟨k + 1 - 1, by omega⟩ : Fin n) = ⟨k, hk⟩ from Fin.ext (by dsimp)]
        have h1 : a ⟨k - 1, by omega⟩ < a ⟨k, hk⟩ := ha_mono (Fin.mk_lt_mk.2 (by omega))
        have h2 : a ⟨k, hk⟩ < a ⟨k + 1, hk1n⟩ := ha_mono (Fin.mk_lt_mk.2 (by omega))
        linarith
      · rw [voronoiBreak_of_lt (by omega) hk, voronoiBreak_of_le hn1 hnk1]
        have h1 : a ⟨k - 1, by omega⟩ < a ⟨k, hk⟩ := ha_mono (Fin.mk_lt_mk.2 (by omega))
        have h2 : a ⟨k, hk⟩ ≤ B := (ha_mono.monotone (Fin.mk_le_mk.2 (by omega))).trans haB
        linarith
  have hint_inf : ∀ k < n, IntervalIntegrable
      (fun x ↦ Metric.infDist x (γ : Set ℝ) ^ (2 : ℝ)) volume (p k) (p (k + 1)) := fun k _ ↦
    ((Metric.continuous_infDist_pt (γ : Set ℝ)).rpow_const
      (fun _ ↦ Or.inr (by norm_num))).intervalIntegrable (p k) (p (k + 1))
  have hpiece : ∀ k < n,
      ∫ x in p k..p (k + 1), Metric.infDist x (γ : Set ℝ) ^ (2 : ℝ) =
        ∫ x in p k..p (k + 1), (x - a (finClamp hn1 k)) ^ 2 := fun k hk ↦ by
    rw [finClamp_of_lt hn1 hk]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (hp_mono k hk)] at hx
    have hinf_eq : Metric.infDist x (γ : Set ℝ) = dist x (a ⟨k, hk⟩) := by
      have hγ_ne : γ.Nonempty := hγ_eq ▸ Finset.univ_nonempty.image a
      rw [infDist_coe_finset_eq_inf' x hγ_ne]
      refine le_antisymm ?_ ?_
      · refine Finset.inf'_le (fun z ↦ dist x z) ?_
        rw [← hγ_eq]
        exact Finset.mem_image_of_mem a (Finset.mem_univ _)
      · refine Finset.le_inf' hγ_ne _ fun z hz ↦ ?_
        rw [← hγ_eq, Finset.mem_image] at hz
        obtain ⟨j, _, rfl⟩ := hz
        rcases lt_trichotomy j.1 k with hjk | rfl | hkj
        · have haj_lt : a j < a ⟨k, hk⟩ := ha_mono (Fin.mk_lt_mk.2 hjk)
          have hpk : (a j + a ⟨k, hk⟩) / 2 ≤ p k := by
            have : k ≠ 0 := by omega
            dsimp only [p]
            rw [voronoiBreak_of_lt (by omega) hk]
            have hj_le : a j ≤ a ⟨k - 1, by omega⟩ := ha_mono.monotone (Fin.mk_le_mk.2 (by omega))
            linarith
          have hmid : (a j + a ⟨k, hk⟩) / 2 ≤ x := hpk.trans hx.1
          rw [Real.dist_eq, Real.dist_eq, abs_le]
          have habs : |x - a j| = x - a j := abs_of_nonneg (by linarith)
          rw [habs]
          exact ⟨by linarith, by linarith⟩
        · rfl
        · have hak_lt : a ⟨k, hk⟩ < a j := ha_mono (Fin.mk_lt_mk.2 hkj)
          have hpk1 : p (k + 1) ≤ (a ⟨k, hk⟩ + a j) / 2 := by
            dsimp only [p]
            rw [voronoiBreak_of_lt (by omega) (by omega),
              show (⟨k + 1 - 1, by omega⟩ : Fin n) = ⟨k, hk⟩ from Fin.ext (by dsimp)]
            have hj_ge : a ⟨k + 1, by omega⟩ ≤ a j := ha_mono.monotone (Fin.mk_le_mk.2 hkj)
            linarith
          have hmid : x ≤ (a ⟨k, hk⟩ + a j) / 2 := hx.2.trans hpk1
          rw [Real.dist_eq, Real.dist_eq, abs_le]
          have habs : |x - a j| = a j - x := by rw [abs_of_nonpos (by linarith)]; ring
          rw [habs]
          exact ⟨by linarith, by linarith⟩
    rw [hinf_eq, Real.rpow_two, Real.dist_eq, sq_abs]
  rw [constrainedDistortion_intervalUniformMeasure hAB]
  have hmul : (B - A) * ((1 / (B - A)) * ∫ x in A..B, Metric.infDist x (γ : Set ℝ) ^ (2 : ℝ)) =
      ∫ x in p 0..p n, Metric.infDist x (γ : Set ℝ) ^ (2 : ℝ) := by
    rw [hp0, hpn]
    have hne : B - A ≠ 0 := (sub_pos.2 hAB).ne'
    field_simp [hne]
  rw [hmul, ← intervalIntegral.sum_integral_adjacent_intervals hint_inf]
  exact Finset.sum_congr rfl fun k hk ↦ hpiece k (Finset.mem_range.1 hk)

private theorem sum_Ico_sub_adjacent (p : ℕ → ℝ) :
    ∀ {a b : ℕ}, a ≤ b → ∑ k ∈ Finset.Ico a b, (p (k + 1) - p k) = p b - p a
  | _, b, hab => by
      induction b, hab using Nat.le_induction with
      | base => simp
      | succ m hm ih => rw [Finset.sum_Ico_succ_top hm, ih]; ring

private theorem intervalIntegral_sub_sq_mid (p q u : ℝ) :
    ∫ x in p..q, (x - u) ^ 2 = (q - p) * (u - (p + q) / 2) ^ 2 + (q - p) ^ 3 / 12 := by
  rw [intervalIntegral_sub_sq_eq]; ring

private theorem intervalIntegral_shift_left (A t u : ℝ) :
    ∫ x in A..A + t, (x - u) ^ 2 = ∫ x in (0 : ℝ)..t, (x - (u - A)) ^ 2 := by
  have hcomp := intervalIntegral.integral_comp_add_right (fun x : ℝ ↦ (x - u) ^ 2) A
    (a := 0) (b := t)
  rw [zero_add, add_comm t A] at hcomp
  rw [← hcomp]
  exact intervalIntegral.integral_congr fun x _ ↦ by ring

private theorem intervalIntegral_shift_right (B t u : ℝ) :
    ∫ x in B - t..B, (x - u) ^ 2 = ∫ x in (0 : ℝ)..t, (x - (B - u)) ^ 2 := by
  have hcomp := intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ (x - u) ^ 2) B
    (a := 0) (b := t)
  rw [sub_zero] at hcomp
  rw [← hcomp]
  exact intervalIntegral.integral_congr fun x _ ↦ by ring

private theorem max_half_max_add_eq (δ s : ℝ) :
    max δ (max (δ + s) (2 * s) / 2) = max (δ + s) (2 * s) - s := by
  rcases le_or_gt δ s with h | h
  · have h1 : max (δ + s) (2 * s) = 2 * s := max_eq_right (by linarith)
    rw [h1, max_eq_right (by linarith)]; ring
  · have h1 : max (δ + s) (2 * s) = δ + s := max_eq_left (by linarith)
    rw [h1, max_eq_left (by linarith)]; ring

private theorem endpointGapSlope_max_eq (δ s : ℝ) :
    endpointGapSlope δ (max (δ + s) (2 * s)) = s ^ 2 := by
  rcases le_or_gt δ s with h | h
  · rw [max_eq_right (by linarith), endpointGapSlope_of_ge (by linarith)]; ring
  · rw [max_eq_left (by linarith), endpointGapSlope_of_le (by linarith)]; ring

private theorem uniform_interval_master_opt {n : ℕ} (hn : 2 ≤ n) {A B d e s : ℝ}
    (hAB : A < B) (hde : d < e) (hdB : d < B) (hAe : A < e) (hs_pos : 0 < s)
    (hbal : max ((max d A - A) + s) (2 * s) + 2 * ((n : ℝ) - 2) * s +
      max ((B - min e B) + s) (2 * s) = B - A) :
    let δ₁ := max d A - A
    let δₙ := B - min e B
    let t₁_star := max (δ₁ + s) (2 * s)
    let tₙ_star := max (δₙ + s) (2 * s)
    let a_star : Fin n → ℝ := fun i ↦ A + t₁_star + (2 * (i : ℝ) - 1) * s
    let γ_star := Finset.univ.image a_star
    (∀ γ : Finset ℝ, IsConstrainedOptimalSet n 2 (intervalUniformMeasure A B) (Set.Icc d e) γ ↔
      γ = γ_star) ∧
    constrainedQuantizationError n 2 (intervalUniformMeasure A B) (Set.Icc d e) =
      (endpointMinError δ₁ t₁_star + ((n : ℝ) - 2) * (2 * s) ^ 3 / 12 +
        endpointMinError δₙ tₙ_star) / (B - A) := by
  intro δ₁ δₙ t₁_star tₙ_star a_star γ_star
  have hn1 : 1 ≤ n := by omega
  have : NeZero n := ⟨by omega⟩
  have hδ₁_nn : 0 ≤ δ₁ := sub_nonneg.2 (le_max_right d A)
  have hδₙ_nn : 0 ≤ δₙ := sub_nonneg.2 (min_le_right e B)
  have ht₁_star_ge : δ₁ ≤ t₁_star := (by linarith : δ₁ ≤ δ₁ + s).trans (le_max_left _ _)
  have htₙ_star_ge : δₙ ≤ tₙ_star := (by linarith : δₙ ≤ δₙ + s).trans (le_max_left _ _)
  have ha_star_mono : StrictMono a_star := fun i j hij ↦ by
    dsimp only [a_star]; have : (i : ℝ) < (j : ℝ) := Nat.cast_lt.2 hij; nlinarith
  have ha_star_0 : a_star 0 = A + t₁_star - s := by dsimp only [a_star]; simp; ring
  have ha_star_last : a_star ⟨n - 1, by omega⟩ = B - (tₙ_star - s) := by
    dsimp only [a_star]
    rw [show ((⟨n - 1, by omega⟩ : Fin n) : ℝ) = (n : ℝ) - 1 by
      simp [Nat.cast_sub (by omega : 1 ≤ n)]]
    linarith
  have ha_star_left : max d A ≤ a_star 0 := by
    rw [ha_star_0]; linarith [le_max_left (δ₁ + s) (2 * s)]
  have ha_star_right : a_star ⟨n - 1, by omega⟩ ≤ min e B := by
    rw [ha_star_last]; linarith [le_max_left (δₙ + s) (2 * s)]
  have ha_star_sub : (γ_star : Set ℝ) ⊆ Set.Icc d e := by
    intro z hz
    rcases Finset.mem_coe.1 hz |> Finset.mem_image.1 with ⟨i, _, rfl⟩
    exact ⟨(le_max_left d A).trans (ha_star_left.trans (ha_star_mono.monotone (Fin.zero_le i))),
      ((ha_star_mono.monotone (Fin.mk_le_mk.2 (by omega))).trans ha_star_right).trans
        (min_le_left e B)⟩
  have hγ_star_ne : γ_star.Nonempty := Finset.univ_nonempty.image a_star
  have hγ_star_card : γ_star.card ≤ n := (Finset.card_image_le).trans (by simp)
  have h_star_err : (B - A) * constrainedDistortion 2 (intervalUniformMeasure A B) γ_star =
      endpointMinError δ₁ t₁_star + ((n : ℝ) - 2) * (2 * s) ^ 3 / 12 +
        endpointMinError δₙ tₙ_star := by
    let p_star := voronoiBreak A B a_star
    have hsplit := intervalIntegral_infDist_voronoi_split hn hAB ha_star_mono
      ((le_max_right d A).trans ha_star_left) (ha_star_right.trans (min_le_right e B)) γ_star rfl
    have hp_star_val : ∀ k, 1 ≤ k → k < n → p_star k = A + t₁_star + 2 * ((k : ℝ) - 1) * s := by
      intro k hk1 hkn
      dsimp only [p_star]
      rw [voronoiBreak_of_lt hk1 hkn]
      dsimp only [a_star]
      rw [Nat.cast_sub hk1, Nat.cast_one]; ring
    rw [hsplit, ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    have hIco_eq : Finset.Ico 1 n = Finset.Ico 1 ((n - 1) + 1) := by congr 1; omega
    have hsub1 : n - 1 + 1 = n := by omega
    rw [hIco_eq, Finset.sum_Ico_succ_top (by omega : 1 ≤ n - 1), hsub1]
    have hf0 : ∫ x in p_star 0..p_star 1, (x - a_star (finClamp hn1 0)) ^ 2 =
        endpointMinError δ₁ t₁_star := by
      dsimp only [p_star]
      rw [finClamp_of_lt hn1 (by omega), voronoiBreak_zero]
      have hp1 : p_star 1 = A + t₁_star := by
        rw [hp_star_val 1 le_rfl hn]; ring
      rw [show voronoiBreak A B a_star 1 = A + t₁_star from hp1,
        intervalIntegral_shift_left, show (⟨0, by omega⟩ : Fin n) = 0 from rfl,
        ha_star_0, show A + t₁_star - s - A = t₁_star - s by ring, ← max_half_max_add_eq]
      exact endpointMinError_eq_intervalIntegral_max δ₁ t₁_star
    have hfn : ∫ x in p_star (n - 1)..p_star n, (x - a_star (finClamp hn1 (n - 1))) ^ 2 =
        endpointMinError δₙ tₙ_star := by
      dsimp only [p_star]
      rw [finClamp_of_lt hn1 (by omega), voronoiBreak_of_ge_one hn1]
      have hpn1 : p_star (n - 1) = B - tₙ_star := by
        rw [hp_star_val (n - 1) (by omega) (by omega), Nat.cast_sub (by omega), Nat.cast_one]
        linarith
      rw [show voronoiBreak A B a_star (n - 1) = B - tₙ_star from hpn1,
        intervalIntegral_shift_right, ha_star_last, show B - (B - (tₙ_star - s)) = tₙ_star - s by
        ring, ← max_half_max_add_eq]
      exact endpointMinError_eq_intervalIntegral_max δₙ tₙ_star
    have hfmid : ∑ k ∈ Finset.Ico 1 (n - 1),
          ∫ x in p_star k..p_star (k + 1), (x - a_star (finClamp hn1 k)) ^ 2 =
        ((n : ℝ) - 2) * (2 * s) ^ 3 / 12 := by
      have hterm : ∀ k ∈ Finset.Ico 1 (n - 1),
          ∫ x in p_star k..p_star (k + 1), (x - a_star (finClamp hn1 k)) ^ 2 =
            (2 * s) ^ 3 / 12 := fun k hk ↦ by
        rw [Finset.mem_Ico] at hk
        rw [finClamp_of_lt hn1 (by omega), hp_star_val k hk.1 (by omega),
          hp_star_val (k + 1) (by omega) (by omega), intervalIntegral_sub_sq_mid]
        have hlen : A + t₁_star + 2 * (((k + 1 : ℕ) : ℝ) - 1) * s -
            (A + t₁_star + 2 * ((k : ℝ) - 1) * s) = 2 * s := by push_cast; ring
        have hmid : a_star ⟨k, by omega⟩ - (A + t₁_star + 2 * ((k : ℝ) - 1) * s +
            (A + t₁_star + 2 * (((k + 1 : ℕ) : ℝ) - 1) * s)) / 2 = 0 := by
          dsimp only [a_star]; push_cast; ring
        rw [hlen, hmid]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
        Nat.sub_sub, Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]; ring
    dsimp only [p_star] at hf0 hfn hfmid
    rw [hf0, hfn, hfmid]; ring
  have hlower_of_adm : ∀ γ : Finset ℝ, γ.card = n → (γ : Set ℝ) ⊆ Set.Icc (max d A) (min e B) →
      constrainedDistortion 2 (intervalUniformMeasure A B) γ_star ≤
        constrainedDistortion 2 (intervalUniformMeasure A B) γ ∧
      (constrainedDistortion 2 (intervalUniformMeasure A B) γ =
        constrainedDistortion 2 (intervalUniformMeasure A B) γ_star → γ = γ_star) := by
    intro γ hγ_card hγ_sub
    let a : Fin n → ℝ := γ.orderEmbOfFin hγ_card
    have ha_mono : StrictMono a := (γ.orderEmbOfFin hγ_card).strictMono
    have ha_mem : ∀ i : Fin n, a i ∈ γ := fun i ↦ γ.orderEmbOfFin_mem hγ_card i
    have hγ_eq : Finset.univ.image a = γ := Finset.eq_of_subset_of_card_le
      (fun _ hx ↦ by rcases Finset.mem_image.1 hx with ⟨i, _, rfl⟩; exact ha_mem i)
      (by rw [Finset.card_image_of_injective _ ha_mono.injective, Finset.card_fin, hγ_card])
    have ha_left : max d A ≤ a 0 := (hγ_sub (ha_mem 0)).1
    have ha_right : a ⟨n - 1, by omega⟩ ≤ min e B := (hγ_sub (ha_mem ⟨n - 1, by omega⟩)).2
    let p := voronoiBreak A B a
    have hsplit := intervalIntegral_infDist_voronoi_split hn hAB ha_mono
      ((le_max_right d A).trans ha_left) (ha_right.trans (min_le_right e B)) γ hγ_eq
    let t₁ := p 1 - A
    let tₙ := B - p (n - 1)
    let l : ℕ → ℝ := fun k ↦ p (k + 1) - p k
    have hp1_val : p 1 = (a 0 + a ⟨1, by omega⟩) / 2 := by
      dsimp only [p]
      rw [voronoiBreak_of_lt le_rfl (by omega)]; rfl
    have hpn1_val : p (n - 1) = (a ⟨n - 2, by omega⟩ + a ⟨n - 1, by omega⟩) / 2 := by
      dsimp only [p]
      rw [voronoiBreak_of_lt (by omega) (by omega),
        show (⟨n - 1 - 1, by omega⟩ : Fin n) = ⟨n - 2, by omega⟩ from Fin.ext (by dsimp; omega)]
    have ha01 : a 0 < a ⟨1, by omega⟩ :=
      ha_mono (by rw [Fin.lt_def, Fin.val_zero]; exact Nat.zero_lt_one)
    have ha_last2 : a ⟨n - 2, by omega⟩ < a ⟨n - 1, by omega⟩ :=
      ha_mono (Fin.mk_lt_mk.2 (by omega))
    have : A ≤ a 0 := (le_max_right d A).trans ha_left
    have : a ⟨n - 1, by omega⟩ ≤ B := ha_right.trans (min_le_right e B)
    have ht₁_pos : 0 < t₁ := by dsimp only [t₁]; linarith [hp1_val]
    have ht₁_ge : δ₁ ≤ t₁ := by dsimp only [t₁, δ₁]; linarith [hp1_val]
    have htₙ_pos : 0 < tₙ := by dsimp only [tₙ]; linarith [hpn1_val]
    have htₙ_ge : δₙ ≤ tₙ := by dsimp only [tₙ, δₙ]; linarith [hpn1_val]
    have hl_nn : ∀ k ∈ Finset.Ico 1 (n - 1), 0 ≤ l k := fun k hk ↦ by
      rw [Finset.mem_Ico] at hk
      dsimp only [l, p]
      rw [voronoiBreak_of_lt hk.1 (by omega), voronoiBreak_of_lt (by omega) (by omega),
        show (⟨k + 1 - 1, by omega⟩ : Fin n) = ⟨k, by omega⟩ from Fin.ext (by dsimp)]
      have h1 : a ⟨k - 1, by omega⟩ < a ⟨k, by omega⟩ := ha_mono (Fin.mk_lt_mk.2 (by omega))
      have h2 : a ⟨k, by omega⟩ < a ⟨k + 1, by omega⟩ := ha_mono (Fin.mk_lt_mk.2 (by omega))
      linarith
    have hl_sum : t₁ + (∑ k ∈ Finset.Ico 1 (n - 1), l k) + tₙ = B - A := by
      have htel := sum_Ico_sub_adjacent p (by omega : 1 ≤ n - 1)
      dsimp only [t₁, tₙ, l] at htel ⊢; linarith
    have hsplit_sum : (B - A) * constrainedDistortion 2 (intervalUniformMeasure A B) γ =
        ((∫ x in (0 : ℝ)..t₁, (x - (a 0 - A)) ^ 2) +
          ∑ k ∈ Finset.Ico 1 (n - 1),
            (l k * (a (finClamp hn1 k) - (p k + p (k + 1)) / 2) ^ 2 + l k ^ 3 / 12)) +
          ∫ x in (0 : ℝ)..tₙ, (x - (B - a ⟨n - 1, by omega⟩)) ^ 2 := by
      rw [hsplit, ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
      have hIco_eq : Finset.Ico 1 n = Finset.Ico 1 ((n - 1) + 1) := by congr 1; omega
      have hsub1 : n - 1 + 1 = n := by omega
      rw [hIco_eq, Finset.sum_Ico_succ_top (by omega : 1 ≤ n - 1), hsub1,
        finClamp_of_lt hn1 (by omega), finClamp_of_lt hn1 (by omega),
        voronoiBreak_zero, voronoiBreak_of_ge_one hn1]
      have h0 : ∫ x in A..voronoiBreak A B a 1, (x - a ⟨0, by omega⟩) ^ 2 =
          ∫ x in (0 : ℝ)..t₁, (x - (a 0 - A)) ^ 2 := by
        have hp1 : voronoiBreak A B a 1 = A + t₁ := by dsimp only [t₁, p]; ring
        rw [hp1, intervalIntegral_shift_left, show (⟨0, by omega⟩ : Fin n) = 0 from rfl]
      have hn' : ∫ x in voronoiBreak A B a (n - 1)..B, (x - a ⟨n - 1, by omega⟩) ^ 2 =
          ∫ x in (0 : ℝ)..tₙ, (x - (B - a ⟨n - 1, by omega⟩)) ^ 2 := by
        have hpn1 : voronoiBreak A B a (n - 1) = B - tₙ := by dsimp only [tₙ, p]; ring
        rw [hpn1, intervalIntegral_shift_right]
      rw [h0, hn']
      have hmid_eq : ∑ k ∈ Finset.Ico 1 (n - 1),
            ∫ x in p k..p (k + 1), (x - a (finClamp hn1 k)) ^ 2 =
          ∑ k ∈ Finset.Ico 1 (n - 1),
            (l k * (a (finClamp hn1 k) - (p k + p (k + 1)) / 2) ^ 2 + l k ^ 3 / 12) :=
        Finset.sum_congr rfl fun k _ ↦ intervalIntegral_sub_sq_mid (p k) (p (k + 1)) _
      dsimp only [p] at hmid_eq
      rw [hmid_eq]; ring
    let gap_int0 := (∫ x in (0 : ℝ)..t₁, (x - (a 0 - A)) ^ 2) - endpointMinError δ₁ t₁
    let gap_intn := (∫ x in (0 : ℝ)..tₙ, (x - (B - a ⟨n - 1, by omega⟩)) ^ 2) -
      endpointMinError δₙ tₙ
    let gap_mid := ∑ k ∈ Finset.Ico 1 (n - 1),
      l k * (a (finClamp hn1 k) - (p k + p (k + 1)) / 2) ^ 2
    let gap_breg1 := endpointMinError δ₁ t₁ - endpointMinError δ₁ t₁_star -
      endpointGapSlope δ₁ t₁_star * (t₁ - t₁_star)
    let gap_bregn := endpointMinError δₙ tₙ - endpointMinError δₙ tₙ_star -
      endpointGapSlope δₙ tₙ_star * (tₙ - tₙ_star)
    let gap_cubic := ∑ k ∈ Finset.Ico 1 (n - 1),
      (l k ^ 3 - (2 * s) ^ 3 - 3 * (2 * s) ^ 2 * (l k - 2 * s)) / 12
    have hgap_int0_nn : 0 ≤ gap_int0 := sub_nonneg.2
      (endpointMinError_le_intervalIntegral ht₁_pos.le (by linarith [ha_left]))
    have hgap_intn_nn : 0 ≤ gap_intn := sub_nonneg.2
      (endpointMinError_le_intervalIntegral htₙ_pos.le (by linarith [ha_right]))
    have hgap_mid_nn : 0 ≤ gap_mid := Finset.sum_nonneg fun k hk ↦
      mul_nonneg (hl_nn k hk) (sq_nonneg _)
    have hgap_breg1_nn : 0 ≤ gap_breg1 :=
      endpointMinError_bregman_gap_nonneg hδ₁_nn ht₁_ge ht₁_star_ge
    have hgap_bregn_nn : 0 ≤ gap_bregn :=
      endpointMinError_bregman_gap_nonneg hδₙ_nn htₙ_ge htₙ_star_ge
    have hgap_cubic_nn : 0 ≤ gap_cubic := Finset.sum_nonneg fun k hk ↦
      div_nonneg (cubic_bregman_gap_nonneg (hl_nn k hk) (by positivity)) (by norm_num)
    have hdiff_id : (B - A) * (constrainedDistortion 2 (intervalUniformMeasure A B) γ -
          constrainedDistortion 2 (intervalUniformMeasure A B) γ_star) =
        gap_int0 + gap_intn + gap_mid + gap_breg1 + gap_bregn + gap_cubic := by
      have hlin_sum : endpointGapSlope δ₁ t₁_star * (t₁ - t₁_star) +
          (∑ k ∈ Finset.Ico 1 (n - 1), (3 * (2 * s) ^ 2 * (l k - 2 * s)) / 12) +
          endpointGapSlope δₙ tₙ_star * (tₙ - tₙ_star) = 0 := by
        rw [endpointGapSlope_max_eq, endpointGapSlope_max_eq]
        have hsum_l : ∑ k ∈ Finset.Ico 1 (n - 1), (3 * (2 * s) ^ 2 * (l k - 2 * s)) / 12 =
            s ^ 2 * ((∑ k ∈ Finset.Ico 1 (n - 1), l k) - ((n : ℝ) - 2) * (2 * s)) := by
          have hterm : ∀ k ∈ Finset.Ico 1 (n - 1),
              (3 * (2 * s) ^ 2 * (l k - 2 * s)) / 12 = s ^ 2 * (l k - 2 * s) := fun _ _ ↦ by ring
          rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_sub_distrib,
            Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.sub_sub,
            Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]
        rw [hsum_l]
        have hbal_diff : (t₁ - t₁_star) + ((∑ k ∈ Finset.Ico 1 (n - 1), l k) -
            ((n : ℝ) - 2) * (2 * s)) + (tₙ - tₙ_star) = 0 := by linarith
        linear_combination s ^ 2 * hbal_diff
      have hmid_split : (∑ k ∈ Finset.Ico 1 (n - 1),
            (l k * (a (finClamp hn1 k) - (p k + p (k + 1)) / 2) ^ 2 + l k ^ 3 / 12)) =
          gap_mid + ∑ k ∈ Finset.Ico 1 (n - 1), l k ^ 3 / 12 := Finset.sum_add_distrib
      have hcub_split : gap_cubic = (∑ k ∈ Finset.Ico 1 (n - 1), l k ^ 3 / 12) -
          ((n : ℝ) - 2) * (2 * s) ^ 3 / 12 -
          ∑ k ∈ Finset.Ico 1 (n - 1), (3 * (2 * s) ^ 2 * (l k - 2 * s)) / 12 := by
        dsimp only [gap_cubic]
        have h1 : ∀ k ∈ Finset.Ico 1 (n - 1),
            (l k ^ 3 - (2 * s) ^ 3 - 3 * (2 * s) ^ 2 * (l k - 2 * s)) / 12 =
              l k ^ 3 / 12 - (2 * s) ^ 3 / 12 - (3 * (2 * s) ^ 2 * (l k - 2 * s)) / 12 :=
          fun _ _ ↦ by ring
        rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.sub_sub,
          Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]
        ring
      rw [mul_sub, hsplit_sum, h_star_err, hmid_split]
      dsimp only [gap_int0, gap_intn, gap_breg1, gap_bregn]
      linarith [hlin_sum, hcub_split]
    have hBA_pos : 0 < B - A := sub_pos.2 hAB
    refine ⟨?_, fun heq ↦ ?_⟩
    · have h0 : 0 ≤ (B - A) * (constrainedDistortion 2 (intervalUniformMeasure A B) γ -
          constrainedDistortion 2 (intervalUniformMeasure A B) γ_star) := by
        rw [hdiff_id]; linarith
      linarith [nonneg_of_mul_nonneg_right h0 hBA_pos]
    · have hzero : gap_int0 + gap_intn + gap_mid + gap_breg1 + gap_bregn + gap_cubic = 0 := by
        rw [← hdiff_id, heq, sub_self, mul_zero]
      have hg0 : gap_int0 = 0 := by linarith
      have hgn : gap_intn = 0 := by linarith
      have hgmid : gap_mid = 0 := by linarith
      have hgb1 : gap_breg1 = 0 := by linarith
      have hgbn : gap_bregn = 0 := by linarith
      have hgcub : gap_cubic = 0 := by linarith
      have ht₁_eq : t₁ = t₁_star :=
        (endpointMinError_bregman_gap_eq_zero_iff hδ₁_nn ht₁_ge ht₁_star_ge).1 hgb1
      have htₙ_eq : tₙ = tₙ_star :=
        (endpointMinError_bregman_gap_eq_zero_iff hδₙ_nn htₙ_ge htₙ_star_ge).1 hgbn
      have hl_eq : ∀ k ∈ Finset.Ico 1 (n - 1), l k = 2 * s := fun k hk ↦ by
        have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦
          div_nonneg (cubic_bregman_gap_nonneg (hl_nn j hj) (by positivity)) (by norm_num)).1
          hgcub k hk
        exact (cubic_bregman_gap_eq_zero_iff (hl_nn k hk) (by positivity)).1 (by linarith)
      have hp_eq : ∀ k, 1 ≤ k → k ≤ n - 1 → p k = A + t₁_star + 2 * ((k : ℝ) - 1) * s := by
        intro k hk1
        induction k, hk1 using Nat.le_induction with
        | base => intro _; simp; linarith [show t₁ = p 1 - A from rfl, ht₁_eq]
        | succ m hm ih =>
            intro hm1
            have hml : l m = 2 * s := hl_eq m (Finset.mem_Ico.2 ⟨hm, by omega⟩)
            have ihm := ih (by omega)
            push_cast
            linarith [show l m = p (m + 1) - p m from rfl]
      have ha0_eq : a 0 = a_star 0 := by
        dsimp only [gap_int0] at hg0
        have hmin0 : a 0 - A = max δ₁ (t₁ / 2) :=
          (endpointMinError_eq_intervalIntegral_iff ht₁_pos (by linarith [ha_left])).1
            (sub_eq_zero.1 hg0)
        rw [ht₁_eq, max_half_max_add_eq] at hmin0
        linarith [ha_star_0]
      have han_eq : a ⟨n - 1, by omega⟩ = a_star ⟨n - 1, by omega⟩ := by
        dsimp only [gap_intn] at hgn
        have hminn : B - a ⟨n - 1, by omega⟩ = max δₙ (tₙ / 2) :=
          (endpointMinError_eq_intervalIntegral_iff htₙ_pos (by linarith [ha_right])).1
            (sub_eq_zero.1 hgn)
        rw [htₙ_eq, max_half_max_add_eq] at hminn
        linarith [ha_star_last]
      have ha_mid_eq : ∀ k ∈ Finset.Ico 1 (n - 1),
          a (finClamp hn1 k) = a_star (finClamp hn1 k) := fun k hk ↦ by
        have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦
          mul_nonneg (hl_nn j hj) (sq_nonneg _)).1 hgmid k hk
        rw [mul_eq_zero, sq_eq_zero_iff, sub_eq_zero] at hterm
        rcases hterm with hl0 | hmid
        · exfalso; linarith [hl_eq k hk]
        · rw [Finset.mem_Ico] at hk
          have hmid' : a (finClamp hn1 k) = (p k + p (k + 1)) / 2 := sub_eq_zero.1 hmid
          rw [hmid', hp_eq k hk.1 (by omega), hp_eq (k + 1) (by omega) (by omega),
            finClamp_of_lt hn1 (by omega)]
          dsimp only [a_star]; push_cast; ring
      have ha_all : ∀ i : Fin n, a i = a_star i := fun i ↦ by
        by_cases hi0 : i.1 = 0
        · have : i = 0 := Fin.ext hi0; rw [this, ha0_eq]
        · by_cases hin : i.1 = n - 1
          · have : i = ⟨n - 1, by omega⟩ := Fin.ext hin; rw [this, han_eq]
          · simpa [finClamp_of_lt hn1 i.2] using
              ha_mid_eq i.1 (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
      rw [← hγ_eq]
      exact Finset.image_congr fun i _ ↦ ha_all i
  have : IsProbabilityMeasure (intervalUniformMeasure A B) :=
    isProbabilityMeasure_intervalUniformMeasure hAB
  have hP := hasFiniteMoment_intervalUniformMeasure hAB (ENNReal.ofReal 2)
  obtain ⟨γ₀, hopt₀⟩ := exists_isConstrainedOptimalSet_of_properSpace hn1
    (by norm_num : (0 : ℝ) < 2) hP isClosed_Icc ⟨d, Set.left_mem_Icc.2 hde.le⟩
  obtain ⟨hγ₀_ge, _⟩ := hlower_of_adm γ₀ (hopt₀.card_eq_of_intervalUniformMeasure hAB hde hdB hAe)
    (hopt₀.subset_inter_interval_of_intervalUniformMeasure hn hAB hde hdB hAe)
  have hγ_star_err : constrainedQuantizationError n 2 (intervalUniformMeasure A B) (Set.Icc d e) =
      constrainedDistortion 2 (intervalUniformMeasure A B) γ_star :=
    le_antisymm (constrainedQuantizationError_le hγ_star_ne ha_star_sub hγ_star_card)
      (hγ₀_ge.trans_eq hopt₀.distortion_eq)
  refine ⟨fun γ ↦ ⟨fun hopt ↦ (hlower_of_adm γ
    (hopt.card_eq_of_intervalUniformMeasure hAB hde hdB hAe)
    (hopt.subset_inter_interval_of_intervalUniformMeasure hn hAB hde hdB hAe)).2
      (hopt.distortion_eq.trans hγ_star_err), ?_⟩, ?_⟩
  · rintro rfl
    exact isConstrainedOptimalSet_iff.2 ⟨hγ_star_ne, ha_star_sub, hγ_star_card, hγ_star_err.symm⟩
  · rw [hγ_star_err, ← h_star_err]
    have hne : B - A ≠ 0 := (sub_pos.2 hAB).ne'
    field_simp [hne]

end MasterOptimality

/-! ### Four Multi-Point Overlapping Regimes and Exhaustiveness -/

section FourRegimes

private theorem interior_aux {n : ℕ} (hn : 2 ≤ n) {A B d e : ℝ} (hAB : A < B) (hde : d < e)
    (hd_le : d ≤ A + (B - A) / (2 * n)) (he_ge : B - (B - A) / (2 * n) ≤ e) :
    (∀ γ : Finset ℝ, IsConstrainedOptimalSet n 2 (intervalUniformMeasure A B) (Set.Icc d e) γ ↔
      γ = intervalUniformInteriorCodebook n A B) ∧
    constrainedQuantizationError n 2 (intervalUniformMeasure A B) (Set.Icc d e) =
      (B - A) ^ 2 / (12 * (n : ℝ) ^ 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hn_ge2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.2 hn
  let s : ℝ := (B - A) / (2 * n)
  have hs_pos : 0 < s := by dsimp only [s]; positivity
  have hs_lt : s < B - A := by
    dsimp only [s]; rw [div_lt_iff₀ (by positivity)]; nlinarith [sub_pos.2 hAB]
  have hdB : d < B := by linarith
  have hAe : A < e := by linarith
  have hδ₁ : max d A - A ≤ s := sub_le_iff_le_add.2 (max_le (by linarith) (by linarith))
  have hδₙ : B - min e B ≤ s := sub_le_comm.2 (le_min (by linarith) (by linarith))
  have hm₁ : max ((max d A - A) + s) (2 * s) = 2 * s := max_eq_right (by linarith [hδ₁])
  have hm₂ : max ((B - min e B) + s) (2 * s) = 2 * s := max_eq_right (by linarith [hδₙ])
  have hbal : max ((max d A - A) + s) (2 * s) + 2 * ((n : ℝ) - 2) * s +
      max ((B - min e B) + s) (2 * s) = B - A := by
    rw [hm₁, hm₂]; dsimp only [s]; field_simp [hn_pos.ne']; ring
  obtain ⟨hiff, herr⟩ := uniform_interval_master_opt hn hAB hde hdB hAe hs_pos hbal
  refine ⟨fun γ ↦ ?_, ?_⟩
  · rw [hiff γ]
    have hcode : (Finset.univ.image fun i : Fin n ↦
          A + max (max d A - A + s) (2 * s) + (2 * (i : ℝ) - 1) * s) =
        intervalUniformInteriorCodebook n A B := by
      rw [intervalUniformInteriorCodebook_def]
      refine Finset.image_congr fun i _ ↦ ?_
      rw [hm₁]; dsimp only [s]; field_simp [hn_pos.ne']; ring
    rw [hcode]
  · rw [herr, hm₁, hm₂, endpointMinError_of_ge (by linarith), endpointMinError_of_ge (by linarith)]
    dsimp only [s]
    have hBA : B - A ≠ 0 := (sub_pos.2 hAB).ne'
    field_simp [hn_pos.ne', hBA]; ring

/-- Optimal `n`-point constrained quantizer in the interior regime (`n ≥ 2`). -/
theorem isConstrainedOptimalSet_intervalUniformMeasure_interior {n : ℕ} (hn : 2 ≤ n)
    {A B d e : ℝ} (hAB : A < B) (hde : d < e)
    (hd_le : d ≤ A + (B - A) / (2 * n)) (he_ge : B - (B - A) / (2 * n) ≤ e) (γ : Finset ℝ) :
    IsConstrainedOptimalSet n 2 (intervalUniformMeasure A B) (Set.Icc d e) γ ↔
      γ = intervalUniformInteriorCodebook n A B :=
  (interior_aux hn hAB hde hd_le he_ge).1 γ

/-- Minimum `n`-point quadratic quantization error in the interior regime (`n ≥ 2`):
`V_{n,2}(U[A, B]; [d, e]) = (B - A)^2 / (12 * n^2)`. -/
theorem constrainedQuantizationError_intervalUniformMeasure_interior {n : ℕ} (hn : 2 ≤ n)
    {A B d e : ℝ} (hAB : A < B) (hde : d < e)
    (hd_le : d ≤ A + (B - A) / (2 * n)) (he_ge : B - (B - A) / (2 * n) ≤ e) :
    constrainedQuantizationError n 2 (intervalUniformMeasure A B) (Set.Icc d e) =
      (B - A) ^ 2 / (12 * (n : ℝ) ^ 2) :=
  (interior_aux hn hAB hde hd_le he_ge).2

private theorem leftClamped_aux {n : ℕ} (hn : 2 ≤ n) {A B d e : ℝ} (hAB : A < B) (hde : d < e)
    (hdB : d < B) (hAd : A + (B - A) / (2 * n) < d) (he_ge : B - (B - d) / (2 * n - 1) ≤ e) :
    (∀ γ : Finset ℝ, IsConstrainedOptimalSet n 2 (intervalUniformMeasure A B) (Set.Icc d e) γ ↔
      γ = intervalUniformLeftClampedCodebook n d B) ∧
    constrainedQuantizationError n 2 (intervalUniformMeasure A B) (Set.Icc d e) =
      (d - A) ^ 3 / (3 * (B - A)) + (B - d) ^ 3 / (3 * (B - A) * (2 * n - 1) ^ 2) := by
  have : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.2 hn; linarith
  have hAd_lt : A < d := by linarith [show 0 < (B - A) / (2 * n) by positivity]
  have hAe : A < e := hAd_lt.trans hde
  let s : ℝ := (B - d) / (2 * n - 1)
  have hs_pos : 0 < s := by dsimp only [s]; positivity
  have hs_lt_δ₁ : s < d - A := by
    have h1 : (2 * (n : ℝ) - 1) * s = B - d := by dsimp only [s]; field_simp [h2n_pos.ne']
    have h2 : (B - A) / (2 * n) < d - A := by linarith
    rw [div_lt_iff₀ (by positivity)] at h2
    nlinarith
  have hδ₁_eq : max d A - A = d - A := by rw [max_eq_left hAd_lt.le]
  have hδₙ : B - min e B ≤ s := sub_le_comm.2 (le_min (by linarith) (by linarith))
  have hm₁ : max ((max d A - A) + s) (2 * s) = d - A + s := by
    rw [hδ₁_eq]; exact max_eq_left (by linarith [hs_lt_δ₁])
  have hm₂ : max ((B - min e B) + s) (2 * s) = 2 * s := max_eq_right (by linarith [hδₙ])
  have hbal : max ((max d A - A) + s) (2 * s) + 2 * ((n : ℝ) - 2) * s +
      max ((B - min e B) + s) (2 * s) = B - A := by
    rw [hm₁, hm₂]; dsimp only [s]; field_simp [h2n_pos.ne']; ring
  obtain ⟨hiff, herr⟩ := uniform_interval_master_opt hn hAB hde hdB hAe hs_pos hbal
  refine ⟨fun γ ↦ ?_, ?_⟩
  · rw [hiff γ]
    have hcode : (Finset.univ.image fun i : Fin n ↦
          A + max (max d A - A + s) (2 * s) + (2 * (i : ℝ) - 1) * s) =
        intervalUniformLeftClampedCodebook n d B := by
      rw [intervalUniformLeftClampedCodebook_def]
      refine Finset.image_congr fun i _ ↦ ?_
      rw [hm₁]; dsimp only [s]; field_simp [h2n_pos.ne']; ring
    rw [hcode]
  · rw [herr, hm₁, hm₂, hδ₁_eq, endpointMinError_of_le (by linarith),
      endpointMinError_of_ge (by linarith)]
    dsimp only [s]
    have hBA : B - A ≠ 0 := (sub_pos.2 hAB).ne'
    field_simp [h2n_pos.ne', hBA]; ring

/-- Optimal `n`-point constrained quantizer in the left-clamped regime (`n ≥ 2`). -/
theorem isConstrainedOptimalSet_intervalUniformMeasure_leftClamped {n : ℕ} (hn : 2 ≤ n)
    {A B d e : ℝ} (hAB : A < B) (hde : d < e) (hdB : d < B)
    (hAd : A + (B - A) / (2 * n) < d) (he_ge : B - (B - d) / (2 * n - 1) ≤ e) (γ : Finset ℝ) :
    IsConstrainedOptimalSet n 2 (intervalUniformMeasure A B) (Set.Icc d e) γ ↔
      γ = intervalUniformLeftClampedCodebook n d B :=
  (leftClamped_aux hn hAB hde hdB hAd he_ge).1 γ

/-- Minimum `n`-point quadratic quantization error in the left-clamped regime (`n ≥ 2`). -/
theorem constrainedQuantizationError_intervalUniformMeasure_leftClamped {n : ℕ} (hn : 2 ≤ n)
    {A B d e : ℝ} (hAB : A < B) (hde : d < e) (hdB : d < B)
    (hAd : A + (B - A) / (2 * n) < d) (he_ge : B - (B - d) / (2 * n - 1) ≤ e) :
    constrainedQuantizationError n 2 (intervalUniformMeasure A B) (Set.Icc d e) =
      (d - A) ^ 3 / (3 * (B - A)) + (B - d) ^ 3 / (3 * (B - A) * (2 * n - 1) ^ 2) :=
  (leftClamped_aux hn hAB hde hdB hAd he_ge).2

private theorem rightClamped_aux {n : ℕ} (hn : 2 ≤ n) {A B d e : ℝ} (hAB : A < B) (hde : d < e)
    (hAe : A < e) (heB : e < B - (B - A) / (2 * n)) (hd_le : d ≤ A + (e - A) / (2 * n - 1)) :
    (∀ γ : Finset ℝ, IsConstrainedOptimalSet n 2 (intervalUniformMeasure A B) (Set.Icc d e) γ ↔
      γ = intervalUniformRightClampedCodebook n A e) ∧
    constrainedQuantizationError n 2 (intervalUniformMeasure A B) (Set.Icc d e) =
      (B - e) ^ 3 / (3 * (B - A)) + (e - A) ^ 3 / (3 * (B - A) * (2 * n - 1) ^ 2) := by
  have : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.2 hn; linarith
  have heB_lt : e < B := by linarith [show 0 < (B - A) / (2 * n) by positivity]
  have hdB : d < B := hde.trans heB_lt
  let s : ℝ := (e - A) / (2 * n - 1)
  have hs_pos : 0 < s := by dsimp only [s]; positivity
  have hs_lt_δₙ : s < B - e := by
    have h1 : (2 * (n : ℝ) - 1) * s = e - A := by dsimp only [s]; field_simp [h2n_pos.ne']
    have h2 : (B - A) / (2 * n) < B - e := by linarith
    rw [div_lt_iff₀ (by positivity)] at h2
    nlinarith
  have hδₙ_eq : B - min e B = B - e := by rw [min_eq_left heB_lt.le]
  have hδ₁ : max d A - A ≤ s := sub_le_iff_le_add.2 (max_le (by linarith) (by linarith))
  have hm₁ : max ((max d A - A) + s) (2 * s) = 2 * s := max_eq_right (by linarith [hδ₁])
  have hm₂ : max ((B - min e B) + s) (2 * s) = B - e + s := by
    rw [hδₙ_eq]; exact max_eq_left (by linarith [hs_lt_δₙ])
  have hbal : max ((max d A - A) + s) (2 * s) + 2 * ((n : ℝ) - 2) * s +
      max ((B - min e B) + s) (2 * s) = B - A := by
    rw [hm₁, hm₂]; dsimp only [s]; field_simp [h2n_pos.ne']; ring
  obtain ⟨hiff, herr⟩ := uniform_interval_master_opt hn hAB hde hdB hAe hs_pos hbal
  refine ⟨fun γ ↦ ?_, ?_⟩
  · rw [hiff γ]
    have hcode : (Finset.univ.image fun i : Fin n ↦
          A + max (max d A - A + s) (2 * s) + (2 * (i : ℝ) - 1) * s) =
        intervalUniformRightClampedCodebook n A e := by
      rw [intervalUniformRightClampedCodebook_def]
      refine Finset.image_congr fun i _ ↦ ?_
      rw [hm₁]; dsimp only [s]; field_simp [h2n_pos.ne']; ring
    rw [hcode]
  · rw [herr, hm₁, hm₂, hδₙ_eq, endpointMinError_of_ge (by linarith),
      endpointMinError_of_le (by linarith)]
    dsimp only [s]
    have hBA : B - A ≠ 0 := (sub_pos.2 hAB).ne'
    field_simp [h2n_pos.ne', hBA]; ring

/-- Optimal `n`-point constrained quantizer in the right-clamped regime (`n ≥ 2`). -/
theorem isConstrainedOptimalSet_intervalUniformMeasure_rightClamped {n : ℕ} (hn : 2 ≤ n)
    {A B d e : ℝ} (hAB : A < B) (hde : d < e) (hAe : A < e)
    (heB : e < B - (B - A) / (2 * n)) (hd_le : d ≤ A + (e - A) / (2 * n - 1)) (γ : Finset ℝ) :
    IsConstrainedOptimalSet n 2 (intervalUniformMeasure A B) (Set.Icc d e) γ ↔
      γ = intervalUniformRightClampedCodebook n A e :=
  (rightClamped_aux hn hAB hde hAe heB hd_le).1 γ

/-- Minimum `n`-point quadratic quantization error in the right-clamped regime (`n ≥ 2`). -/
theorem constrainedQuantizationError_intervalUniformMeasure_rightClamped {n : ℕ} (hn : 2 ≤ n)
    {A B d e : ℝ} (hAB : A < B) (hde : d < e) (hAe : A < e)
    (heB : e < B - (B - A) / (2 * n)) (hd_le : d ≤ A + (e - A) / (2 * n - 1)) :
    constrainedQuantizationError n 2 (intervalUniformMeasure A B) (Set.Icc d e) =
      (B - e) ^ 3 / (3 * (B - A)) + (e - A) ^ 3 / (3 * (B - A) * (2 * n - 1) ^ 2) :=
  (rightClamped_aux hn hAB hde hAe heB hd_le).2

private theorem twoClamped_bounds {n : ℕ} (hn : 2 ≤ n) {A B d e : ℝ} (hde : d < e)
    (hAd : A + (e - A) / (2 * n - 1) < d) (heB : e < B - (B - d) / (2 * n - 1)) :
    A < d ∧ e < B ∧ A < e ∧ d < B := by
  have h2n_ge3 : (3 : ℝ) ≤ 2 * (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.2 hn; linarith
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
  have hAe : A < e := by
    by_contra h
    have : e ≤ A := le_of_not_gt h
    have hge : e - A ≤ (e - A) / (2 * (n : ℝ) - 1) := (le_div_iff₀ h2n_pos).2 (by nlinarith)
    linarith
  have hAd_lt : A < d := by linarith [show 0 < (e - A) / (2 * (n : ℝ) - 1) by positivity]
  have hdB : d < B := by
    by_contra h
    have : B ≤ d := le_of_not_gt h
    have hge : B - d ≤ (B - d) / (2 * (n : ℝ) - 1) := (le_div_iff₀ h2n_pos).2 (by nlinarith)
    linarith
  have heB_lt : e < B := by linarith [show 0 < (B - d) / (2 * (n : ℝ) - 1) by positivity]
  exact ⟨hAd_lt, heB_lt, hAe, hdB⟩

private theorem twoClamped_aux {n : ℕ} (hn : 2 ≤ n) {A B d e : ℝ} (hAB : A < B) (hde : d < e)
    (hAd : A + (e - A) / (2 * n - 1) < d) (heB : e < B - (B - d) / (2 * n - 1)) :
    (∀ γ : Finset ℝ, IsConstrainedOptimalSet n 2 (intervalUniformMeasure A B) (Set.Icc d e) γ ↔
      γ = intervalUniformTwoClampedCodebook n d e) ∧
    constrainedQuantizationError n 2 (intervalUniformMeasure A B) (Set.Icc d e) =
      ((d - A) ^ 3 + (B - e) ^ 3) / (3 * (B - A)) +
        (e - d) ^ 3 / (12 * (B - A) * ((n : ℝ) - 1) ^ 2) := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.2 hn; linarith
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
  obtain ⟨hAd_lt, heB_lt, hAe, hdB⟩ := twoClamped_bounds hn hde hAd heB
  let s : ℝ := (e - d) / (2 * ((n : ℝ) - 1))
  have hs_pos : 0 < s := by dsimp only [s]; positivity
  have hs_lt_δ₁ : s < d - A := by
    have h1 : (e - A) / (2 * (n : ℝ) - 1) < d - A := by linarith
    rw [div_lt_iff₀ h2n_pos] at h1
    have h2 : (2 * ((n : ℝ) - 1)) * s = e - d := by dsimp only [s]; field_simp [hn1_pos.ne']
    nlinarith
  have hs_lt_δₙ : s < B - e := by
    have h1 : (B - d) / (2 * (n : ℝ) - 1) < B - e := by linarith
    rw [div_lt_iff₀ h2n_pos] at h1
    have h2 : (2 * ((n : ℝ) - 1)) * s = e - d := by dsimp only [s]; field_simp [hn1_pos.ne']
    nlinarith
  have hδ₁_eq : max d A - A = d - A := by rw [max_eq_left hAd_lt.le]
  have hδₙ_eq : B - min e B = B - e := by rw [min_eq_left heB_lt.le]
  have hm₁ : max ((max d A - A) + s) (2 * s) = d - A + s := by
    rw [hδ₁_eq]; exact max_eq_left (by linarith [hs_lt_δ₁])
  have hm₂ : max ((B - min e B) + s) (2 * s) = B - e + s := by
    rw [hδₙ_eq]; exact max_eq_left (by linarith [hs_lt_δₙ])
  have hbal : max ((max d A - A) + s) (2 * s) + 2 * ((n : ℝ) - 2) * s +
      max ((B - min e B) + s) (2 * s) = B - A := by
    rw [hm₁, hm₂]; dsimp only [s]; field_simp [hn1_pos.ne']; ring
  obtain ⟨hiff, herr⟩ := uniform_interval_master_opt hn hAB hde hdB hAe hs_pos hbal
  refine ⟨fun γ ↦ ?_, ?_⟩
  · rw [hiff γ]
    have hcode : (Finset.univ.image fun i : Fin n ↦
          A + max (max d A - A + s) (2 * s) + (2 * (i : ℝ) - 1) * s) =
        intervalUniformTwoClampedCodebook n d e := by
      rw [intervalUniformTwoClampedCodebook_def]
      refine Finset.image_congr fun i _ ↦ ?_
      rw [hm₁]; dsimp only [s]; field_simp [hn1_pos.ne']; ring
    rw [hcode]
  · rw [herr, hm₁, hm₂, hδ₁_eq, hδₙ_eq, endpointMinError_of_le (by linarith),
      endpointMinError_of_le (by linarith)]
    dsimp only [s]
    have hBA : B - A ≠ 0 := (sub_pos.2 hAB).ne'
    field_simp [hn1_pos.ne', hBA]; ring

/-- Optimal `n`-point constrained quantizer in the two-clamped regime (`n ≥ 2`). -/
theorem isConstrainedOptimalSet_intervalUniformMeasure_twoClamped {n : ℕ} (hn : 2 ≤ n)
    {A B d e : ℝ} (hAB : A < B) (hde : d < e)
    (hAd : A + (e - A) / (2 * n - 1) < d) (heB : e < B - (B - d) / (2 * n - 1))
    (γ : Finset ℝ) :
    IsConstrainedOptimalSet n 2 (intervalUniformMeasure A B) (Set.Icc d e) γ ↔
      γ = intervalUniformTwoClampedCodebook n d e :=
  (twoClamped_aux hn hAB hde hAd heB).1 γ

/-- Minimum `n`-point quadratic quantization error in the two-clamped regime (`n ≥ 2`). -/
theorem constrainedQuantizationError_intervalUniformMeasure_twoClamped {n : ℕ} (hn : 2 ≤ n)
    {A B d e : ℝ} (hAB : A < B) (hde : d < e)
    (hAd : A + (e - A) / (2 * n - 1) < d) (heB : e < B - (B - d) / (2 * n - 1)) :
    constrainedQuantizationError n 2 (intervalUniformMeasure A B) (Set.Icc d e) =
      ((d - A) ^ 3 + (B - e) ^ 3) / (3 * (B - A)) +
        (e - d) ^ 3 / (12 * (B - A) * ((n : ℝ) - 1) ^ 2) :=
  (twoClamped_aux hn hAB hde hAd heB).2

/-- Equivalence between the two-clamped endpoint inequalities and the threshold condition
`1 + (e - d) / (2 * min (d - A) (B - e)) < n` (`n ≥ 2`). -/
theorem intervalUniform_twoClamped_iff {n : ℕ} (hn : 2 ≤ n) {A B d e : ℝ} (hde : d < e) :
    (A + (e - A) / (2 * n - 1) < d ∧ e < B - (B - d) / (2 * n - 1)) ↔
      (A < d ∧ e < B ∧ 1 + (e - d) / (2 * min (d - A) (B - e)) < n) := by
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.2 hn; linarith
  constructor
  · rintro ⟨hAd, heB⟩
    obtain ⟨hAd_lt, heB_lt, _, _⟩ := twoClamped_bounds hn hde hAd heB
    refine ⟨hAd_lt, heB_lt, ?_⟩
    have hmin_pos : 0 < 2 * min (d - A) (B - e) :=
      mul_pos zero_lt_two (lt_min (sub_pos.2 hAd_lt) (sub_pos.2 heB_lt))
    have h1 : (e - A) / (2 * (n : ℝ) - 1) < d - A := by linarith
    have h2 : (B - d) / (2 * (n : ℝ) - 1) < B - e := by linarith
    rw [div_lt_iff₀ h2n_pos] at h1 h2
    have h3 : (e - d) / (2 * min (d - A) (B - e)) < (n : ℝ) - 1 := by
      rw [div_lt_iff₀ hmin_pos]
      rcases le_total (d - A) (B - e) with hm | hm
      · rw [min_eq_left hm]; nlinarith
      · rw [min_eq_right hm]; nlinarith
    linarith
  · rintro ⟨hAd_lt, heB_lt, hthresh⟩
    have hmin_pos : 0 < 2 * min (d - A) (B - e) :=
      mul_pos zero_lt_two (lt_min (sub_pos.2 hAd_lt) (sub_pos.2 heB_lt))
    have hthresh' : (e - d) / (2 * min (d - A) (B - e)) < (n : ℝ) - 1 := by linarith
    rw [div_lt_iff₀ hmin_pos] at hthresh'
    have hn1_nn : 0 ≤ (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.2 hn; linarith
    have hm1 : e - d < ((n : ℝ) - 1) * (2 * (d - A)) :=
      hthresh'.trans_le (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_left _ _)
        zero_le_two) hn1_nn)
    have hm2 : e - d < ((n : ℝ) - 1) * (2 * (B - e)) :=
      hthresh'.trans_le (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_right _ _)
        zero_le_two) hn1_nn)
    have h1 : (e - A) / (2 * (n : ℝ) - 1) < d - A := (div_lt_iff₀ h2n_pos).2 (by linarith)
    have h2 : (B - d) / (2 * (n : ℝ) - 1) < B - e := (div_lt_iff₀ h2n_pos).2 (by linarith)
    exact ⟨by linarith, by linarith⟩

/-- Exhaustiveness of the four multi-point overlapping regime inequalities for `2 ≤ n`. -/
theorem intervalUniform_regimes_exhaustive {n : ℕ} (hn : 2 ≤ n) (A B d e : ℝ) :
    (d ≤ A + (B - A) / (2 * n) ∧ B - (B - A) / (2 * n) ≤ e) ∨
    (A + (B - A) / (2 * n) < d ∧ B - (B - d) / (2 * n - 1) ≤ e) ∨
    (e < B - (B - A) / (2 * n) ∧ d ≤ A + (e - A) / (2 * n - 1)) ∨
    (A + (e - A) / (2 * n - 1) < d ∧ e < B - (B - d) / (2 * n - 1)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have h2n_ge3 : (3 : ℝ) ≤ 2 * (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.2 hn; linarith
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
  rcases le_or_gt d (A + (B - A) / (2 * n)) with hd1 | hd1
  · rcases le_or_gt (B - (B - A) / (2 * n)) e with he1 | he1
    · exact Or.inl ⟨hd1, he1⟩
    · rcases le_or_gt d (A + (e - A) / (2 * n - 1)) with hd2 | hd2
      · exact Or.inr (Or.inr (Or.inl ⟨he1, hd2⟩))
      · rcases le_or_gt (B - (B - d) / (2 * n - 1)) e with he2 | he2
        · exfalso
          have h1 : (e - A) / (2 * (n : ℝ) - 1) < d - A := by linarith
          have h2 : B - e ≤ (B - d) / (2 * (n : ℝ) - 1) := by linarith
          have h3 : d - A ≤ (B - A) / (2 * (n : ℝ)) := by linarith
          have h4 : (B - A) / (2 * (n : ℝ)) < B - e := by linarith
          rw [div_lt_iff₀ h2n_pos] at h1
          rw [le_div_iff₀ h2n_pos] at h2
          rw [le_div_iff₀ (by positivity)] at h3
          rw [div_lt_iff₀ (by positivity)] at h4
          nlinarith
        · exact Or.inr (Or.inr (Or.inr ⟨hd2, he2⟩))
  · rcases le_or_gt (B - (B - d) / (2 * n - 1)) e with he2 | he2
    · exact Or.inr (Or.inl ⟨hd1, he2⟩)
    · rcases le_or_gt d (A + (e - A) / (2 * n - 1)) with hd2 | hd2
      · exfalso
        have h1 : d - A ≤ (e - A) / (2 * (n : ℝ) - 1) := by linarith
        have h2 : (B - d) / (2 * (n : ℝ) - 1) < B - e := by linarith
        have h3 : (B - A) / (2 * (n : ℝ)) < d - A := by linarith
        rw [le_div_iff₀ h2n_pos] at h1
        rw [div_lt_iff₀ h2n_pos] at h2
        rw [div_lt_iff₀ (by positivity)] at h3
        have h1' : (2 * (n : ℝ) - 1) * ((d - A) * (2 * (n : ℝ) - 1)) ≤
            (2 * (n : ℝ) - 1) * (e - A) := mul_le_mul_of_nonneg_left h1 h2n_pos.le
        nlinarith
      · exact Or.inr (Or.inr (Or.inr ⟨hd2, he2⟩))

end FourRegimes

end PaperLib.InformationTheory

end
