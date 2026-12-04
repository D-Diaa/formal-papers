module

public import PaperLib.Analysis.NonlinearKineticDecoupling.ParaboloidWeights
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Multilinear Kakeya Inequality via Loomis–Whitney and Induction on Scales

This module establishes the exact Loomis–Whitney inequality in `ℝ^{m + 1}` (`m ≥ 1`) and
Guth's induction-on-scales proof of the Bennett–Carbery–Tao multilinear Kakeya inequality
with `R ^ ε` loss for arbitrary `ν`-transverse families of weighted tubes.

## Main declarations

* `MeasureTheory.loomisWhitney_pi_of_one_le`, `MeasureTheory.loomisWhitney_euclid`: exact
  constant-`1` Loomis–Whitney inequalities.
* `MeasureTheory.kakeyaTube`, `MeasureTheory.tubeSum`: cylindrical tubes and weighted tube sums
  (reusing half-open coordinate cubes `MeasureTheory.euclidCube` from `ParaboloidWeights`).
* `MeasureTheory.mem_euclidCube_self`, `MeasureTheory.not_mem_euclidCube_of_lt`,
  `MeasureTheory.exists_mem_and_not_mem_euclidCube`, `MeasureTheory.mem_kakeyaTube_self`,
  `MeasureTheory.exists_not_mem_kakeyaTube`, `MeasureTheory.exists_mem_and_not_mem_kakeyaTube`:
  positive and negative membership witnesses for cubes and cylindrical tubes.
* `MeasureTheory.multilinearKakeyaConst`, `MeasureTheory.multilinearKakeya_unit`,
  `MeasureTheory.multilinearKakeya_radius`: transverse multilinear Kakeya inequalities.
-/

open scoped BigOperators ENNReal NNReal InnerProductSpace
open MeasureTheory Set Filter

namespace MeasureTheory

@[expose] public section

/-! ### Auxiliary `ℝ≥0∞` and Euclidean-norm inequalities -/

/-- Subadditivity of `x ↦ x ^ p` on finite sums in `ℝ≥0∞` for `0 < p ≤ 1`. -/
lemma rpow_sum_le_sum_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (∑ i ∈ s, f i) ^ p ≤ ∑ i ∈ s, f i ^ p := by
  classical
  induction s using Finset.induction with
  | empty => simp [ENNReal.zero_rpow_of_pos hp0]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (ENNReal.rpow_add_le_add_rpow _ _ hp0.le hp1).trans (add_le_add le_rfl ih)

/-- The lower corner `c` belongs to `euclidCube c L` whenever `0 < L`. -/
lemma mem_euclidCube_self {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) {L : ℝ} (hL : 0 < L) :
    c ∈ euclidCube c L :=
  fun _ ↦ ⟨le_rfl, lt_add_of_pos_right _ hL⟩

/-- A point with some coordinate strictly below `c i` does not belong to `euclidCube c L`. -/
lemma not_mem_euclidCube_of_lt {n : ℕ} {c x : EuclideanSpace ℝ (Fin n)} {L : ℝ}
    {i : Fin n} (hxi : x i < c i) :
    x ∉ euclidCube c L :=
  fun hx ↦ not_lt_of_ge (hx i).1 hxi

/-- Positive and negative membership witnesses for `euclidCube` on `EuclideanSpace ℝ (Fin 2)`. -/
lemma exists_mem_and_not_mem_euclidCube :
    ∃ x y : EuclideanSpace ℝ (Fin 2),
      x ∈ euclidCube (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
        y ∉ euclidCube (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  refine ⟨0, -EuclideanSpace.single 0 1, mem_euclidCube_self 0 zero_lt_one, ?_⟩
  refine not_mem_euclidCube_of_lt (i := (0 : Fin 2)) ?_
  simp [EuclideanSpace.single]

/-- Closed cylindrical tube of radius `r` around the line `a + ℝ · v`. -/
def kakeyaTube {n : ℕ} (a v : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ‖(x - a) - ⟪x - a, v⟫_ℝ • v‖ ≤ r}

/-- Orthogonal-distance membership characterization of `kakeyaTube a v r`. -/
@[simp] lemma mem_kakeyaTube_iff {n : ℕ} {a v x : EuclideanSpace ℝ (Fin n)} {r : ℝ} :
    x ∈ kakeyaTube a v r ↔ ‖(x - a) - ⟪x - a, v⟫_ℝ • v‖ ≤ r := Iff.rfl

/-- The base point `a` belongs to `kakeyaTube a v r` whenever `0 ≤ r`. -/
lemma mem_kakeyaTube_self {n : ℕ} (a v : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 ≤ r) :
    a ∈ kakeyaTube a v r := by
  simp [mem_kakeyaTube_iff, hr]

/-- Negative membership witness for `kakeyaTube` on `EuclideanSpace ℝ (Fin 2)`: every
cylindrical tube around the `0`-th coordinate axis omits a point displaced along the
orthogonal `1`-st coordinate axis. -/
lemma exists_not_mem_kakeyaTube (a : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    ∃ x : EuclideanSpace ℝ (Fin 2),
      x ∉ kakeyaTube a (EuclideanSpace.single 0 1) r := by
  refine ⟨a + (|r| + 1) • EuclideanSpace.single 1 1, ?_⟩
  rw [mem_kakeyaTube_iff, add_sub_cancel_left]
  have horth : ⟪(EuclideanSpace.single (1 : Fin 2) (1 : ℝ)),
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫_ℝ = 0 := by
    simp [EuclideanSpace.inner_single_left]
  have hnorm : ‖EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ = 1 := by
    simp [EuclideanSpace.single, PiLp.norm_single]
  rw [inner_smul_left, RCLike.conj_to_real, horth, mul_zero, zero_smul, sub_zero,
    norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < |r| + 1), hnorm, mul_one]
  linarith [le_abs_self r]

/-- Positive and negative membership witnesses for `kakeyaTube` on `EuclideanSpace ℝ (Fin 2)`. -/
lemma exists_mem_and_not_mem_kakeyaTube :
    ∃ x y : EuclideanSpace ℝ (Fin 2),
      x ∈ kakeyaTube (0 : EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single 0 1) 1 ∧
        y ∉ kakeyaTube (0 : EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single 0 1) 1 := by
  obtain ⟨y, hy⟩ := exists_not_mem_kakeyaTube 0 1
  exact ⟨0, y, mem_kakeyaTube_self 0 (EuclideanSpace.single 0 1) zero_le_one, hy⟩

/-- Weighted sum of indicator functions of a finite family of tubes. -/
noncomputable def tubeSum {n : ℕ} {ι : Type*} (s : Finset ι)
    (a v : ι → EuclideanSpace ℝ (Fin n)) (w : ι → ℝ≥0) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  ∑ t ∈ s, (w t : ℝ≥0∞) * (kakeyaTube (a t) (v t) r).indicator 1 x

/-- The weighted tube sum over the empty `Finset` vanishes identically. -/
@[simp] lemma tubeSum_empty {n : ℕ} {ι : Type*}
    (a v : ι → EuclideanSpace ℝ (Fin n)) (w : ι → ℝ≥0) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    tubeSum (∅ : Finset ι) a v w r x = 0 := by simp [tubeSum]

/-- Evaluation formula for `tubeSum`. -/
lemma tubeSum_eq_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (a v : ι → EuclideanSpace ℝ (Fin n)) (w : ι → ℝ≥0) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    tubeSum s a v w r x = ∑ t ∈ s, (w t : ℝ≥0∞) * (kakeyaTube (a t) (v t) r).indicator 1 x :=
  rfl

end

/-! ### Exact Loomis–Whitney Inequality -/

private lemma measurable_succAbove_comp {m : ℕ} (j : Fin (m + 1)) :
    Measurable (fun x : Fin (m + 1) → ℝ ↦ x ∘ j.succAbove) :=
  Measurable.of_eval fun i ↦ measurable_pi_apply (j.succAbove i)

private lemma loomisWhitney_pi_aux : ∀ (k : ℕ)
    (g : Fin (k + 2) → (Fin (k + 1) → ℝ) → ℝ≥0∞),
    (∀ j, Measurable (g j)) →
    ∫⁻ x : Fin (k + 2) → ℝ,
        (∏ j : Fin (k + 2), g j (x ∘ j.succAbove)) ^ (1 / ((k + 1 : ℕ) : ℝ)) ≤
      (∏ j : Fin (k + 2), ∫⁻ y : Fin (k + 1) → ℝ, g j y) ^ (1 / ((k + 1 : ℕ) : ℝ))
  | 0, g, hg => by
    have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) 0
    have huniq := volume_preserving_piUnique (fun _ : Fin 1 ↦ ℝ)
    have hprod_eq : ∀ x : Fin 2 → ℝ,
        (∏ j : Fin 2, g j (x ∘ j.succAbove)) ^ (1 / ((1 : ℕ) : ℝ)) =
          g 0 (x ∘ (0 : Fin 2).succAbove) * g 1 (fun _ : Fin 1 ↦ x 0) := by
      intro x
      rw [Nat.cast_one, div_one, ENNReal.rpow_one, Fin.prod_univ_two]
      congr 2; ext i; fin_cases i; rfl
    simp_rw [hprod_eq]
    have hmeas : Measurable (fun p : ℝ × (Fin 1 → ℝ) ↦ g 0 p.2 * g 1 (fun _ : Fin 1 ↦ p.1)) :=
      ((hg 0).comp measurable_snd).mul ((hg 1).comp (Measurable.of_eval fun _ ↦ measurable_fst))
    have hlhs : ∫⁻ x : Fin 2 → ℝ, g 0 (x ∘ (0 : Fin 2).succAbove) * g 1 (fun _ : Fin 1 ↦ x 0) =
        ∫⁻ p : ℝ × (Fin 1 → ℝ), g 0 p.2 * g 1 (fun _ : Fin 1 ↦ p.1) := by
      rw [← hmp.lintegral_comp hmeas]; rfl
    rw [hlhs, Measure.volume_eq_prod, lintegral_prod _ hmeas.aemeasurable]
    have hinner : ∀ t : ℝ,
        ∫⁻ y : Fin 1 → ℝ, g 0 y * g 1 (fun _ : Fin 1 ↦ t) =
          (∫⁻ y : Fin 1 → ℝ, g 0 y) * g 1 (fun _ : Fin 1 ↦ t) := fun t ↦
      lintegral_mul_const _ (hg 0)
    simp_rw [hinner]
    have hg1_meas : Measurable (fun t : ℝ ↦ g 1 (fun _ : Fin 1 ↦ t)) :=
      (hg 1).comp (Measurable.of_eval fun _ ↦ measurable_id)
    rw [lintegral_const_mul _ hg1_meas]
    have h1 : ∫⁻ t : ℝ, g 1 (fun _ : Fin 1 ↦ t) = ∫⁻ y : Fin 1 → ℝ, g 1 y := by
      rw [← huniq.lintegral_comp hg1_meas]
      congr 1; ext y; congr 1; ext i; fin_cases i; rfl
    rw [h1, Nat.cast_one, div_one, ENNReal.rpow_one, Fin.prod_univ_two]
  | k + 1, g, hg => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 3) ↦ ℝ) (Fin.last (k + 2))
    let e' := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 2) ↦ ℝ) (Fin.last (k + 1))
    have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (k + 3) ↦ ℝ) (Fin.last (k + 2))
    have hmp' := volume_preserving_piFinSuccAbove (fun _ : Fin (k + 2) ↦ ℝ) (Fin.last (k + 1))
    let h : Fin (k + 2) → ℝ → (Fin (k + 1) → ℝ) → ℝ≥0∞ :=
      fun j t z ↦ g (Fin.castSucc j) (e'.symm (t, z))
    have hh_meas : ∀ j, Measurable (Function.uncurry (h j)) := fun j ↦
      (hg (Fin.castSucc j)).comp e'.symm.measurable
    have hsucc_eq : ∀ (x : Fin (k + 3) → ℝ) (j : Fin (k + 2)),
        x ∘ (Fin.castSucc j).succAbove =
          e'.symm (x (Fin.last (k + 2)), (x ∘ (Fin.last (k + 2)).succAbove) ∘ j.succAbove) := by
      intro x j
      apply e'.injective
      rw [MeasurableEquiv.apply_symm_apply]
      ext1
      · change x ((Fin.castSucc j).succAbove (Fin.last (k + 1))) = x (Fin.last (k + 2))
        congr 1; ext
        have hj : ¬ (k + 1 < (j : ℕ)) := by omega
        simp [Fin.succAbove, Fin.lt_def, hj]
      · ext r
        change x ((Fin.castSucc j).succAbove ((Fin.last (k + 1)).succAbove r)) =
          x ((Fin.last (k + 2)).succAbove (j.succAbove r))
        simp [Fin.succAbove_last, Fin.castSucc_succAbove_castSucc]
    have h_rewrite : ∀ x : Fin (k + 3) → ℝ,
        (∏ j : Fin (k + 3), g j (x ∘ j.succAbove)) ^ (1 / ((k + 2 : ℕ) : ℝ)) =
          g (Fin.last (k + 2)) (e x).2 ^ (1 / ((k + 2 : ℕ) : ℝ)) *
            ∏ j : Fin (k + 2),
              h j (e x).1 ((e x).2 ∘ j.succAbove) ^ (1 / ((k + 2 : ℕ) : ℝ)) := by
      intro x
      rw [Fin.prod_univ_castSucc, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), mul_comm]
      congr 1
      rw [ENNReal.prod_rpow_of_nonneg (by positivity)]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      change g j.castSucc (x ∘ j.castSucc.succAbove) =
        g j.castSucc (e'.symm
          (x (Fin.last (k + 2)), (x ∘ (Fin.last (k + 2)).succAbove) ∘ j.succAbove))
      rw [← hsucc_eq x j]
    simp_rw [h_rewrite]
    let Φ : ℝ × (Fin (k + 2) → ℝ) → ℝ≥0∞ := fun p ↦
      g (Fin.last (k + 2)) p.2 ^ (1 / ((k + 2 : ℕ) : ℝ)) *
        ∏ j : Fin (k + 2), h j p.1 (p.2 ∘ j.succAbove) ^ (1 / ((k + 2 : ℕ) : ℝ))
    have hΦ_meas : Measurable Φ := by
      refine (((hg (Fin.last (k + 2))).comp measurable_snd).pow_const _).mul ?_
      refine Finset.measurable_prod _ fun j _ ↦ ?_
      refine ((hh_meas j).comp (measurable_fst.prodMk
        ((measurable_succAbove_comp j).comp measurable_snd))).pow_const _
    have hstep1 : ∫⁻ x : Fin (k + 3) → ℝ, Φ (e x) = ∫⁻ p : ℝ × (Fin (k + 2) → ℝ), Φ p :=
      hmp.lintegral_comp hΦ_meas
    rw [show (∫⁻ x : Fin (k + 3) → ℝ,
        g (Fin.last (k + 2)) (e x).2 ^ (1 / ((k + 2 : ℕ) : ℝ)) *
          ∏ j : Fin (k + 2), h j (e x).1 ((e x).2 ∘ j.succAbove) ^ (1 / ((k + 2 : ℕ) : ℝ))) =
        ∫⁻ p : ℝ × (Fin (k + 2) → ℝ), Φ p from hstep1]
    rw [Measure.volume_eq_prod, lintegral_prod_symm _ hΦ_meas.aemeasurable]
    let H : Fin (k + 2) → (Fin (k + 1) → ℝ) → ℝ≥0∞ := fun j z ↦ ∫⁻ t : ℝ, h j t z
    have hH_meas : ∀ j, Measurable (H j) := fun j ↦ (hh_meas j).lintegral_prod_left'
    have hH_int : ∀ j, ∫⁻ z : Fin (k + 1) → ℝ, H j z =
        ∫⁻ w : Fin (k + 2) → ℝ, g (Fin.castSucc j) w := fun j ↦ by
      change ∫⁻ z : Fin (k + 1) → ℝ, (∫⁻ t : ℝ, Function.uncurry (h j) (t, z)) = _
      rw [← lintegral_prod_symm _ (hh_meas j).aemeasurable, ← Measure.volume_eq_prod]
      exact hmp'.symm.lintegral_comp (hg (Fin.castSucc j))
    have hinner_le : ∀ y : Fin (k + 2) → ℝ,
        ∫⁻ t : ℝ, Φ (t, y) ≤
          g (Fin.last (k + 2)) y ^ (1 / ((k + 2 : ℕ) : ℝ)) *
            ∏ j : Fin (k + 2), H j (y ∘ j.succAbove) ^ (1 / ((k + 2 : ℕ) : ℝ)) := by
      intro y
      have hprod_meas : Measurable (fun t : ℝ ↦
          ∏ j : Fin (k + 2), h j t (y ∘ j.succAbove) ^ (1 / ((k + 2 : ℕ) : ℝ))) :=
        Finset.measurable_prod _ fun j _ ↦
          ((hh_meas j).comp (measurable_id.prodMk measurable_const)).pow_const _
      have hconst : ∫⁻ t : ℝ, Φ (t, y) =
          g (Fin.last (k + 2)) y ^ (1 / ((k + 2 : ℕ) : ℝ)) *
            ∫⁻ t : ℝ, ∏ j : Fin (k + 2), h j t (y ∘ j.succAbove) ^ (1 / ((k + 2 : ℕ) : ℝ)) := by
        dsimp only [Φ]
        exact lintegral_const_mul _ hprod_meas
      rw [hconst]
      gcongr
      refine ENNReal.lintegral_prod_norm_pow_le Finset.univ ?_ ?_ (fun _ _ ↦ by positivity)
      · intro j _; exact ((hh_meas j).comp (measurable_id.prodMk measurable_const)).aemeasurable
      · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hpos : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp
    have hle1 : ∫⁻ y : Fin (k + 2) → ℝ, ∫⁻ t : ℝ, Φ (t, y) ≤
        ∫⁻ y : Fin (k + 2) → ℝ,
          g (Fin.last (k + 2)) y ^ (1 / ((k + 2 : ℕ) : ℝ)) *
            (∏ j : Fin (k + 2), H j (y ∘ j.succAbove)) ^ (1 / ((k + 2 : ℕ) : ℝ)) :=
      lintegral_mono fun y ↦ (hinner_le y).trans_eq <| by
        rw [ENNReal.prod_rpow_of_nonneg (by positivity)]
    have hpq : ((k + 2 : ℕ) : ℝ).HolderConjugate (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
      rw [Real.holderConjugate_iff]
      refine ⟨by norm_cast; omega, ?_⟩
      have h1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have h2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp; push_cast; ring
    have hle2 : ∫⁻ y : Fin (k + 2) → ℝ,
          g (Fin.last (k + 2)) y ^ (1 / ((k + 2 : ℕ) : ℝ)) *
            (∏ j : Fin (k + 2), H j (y ∘ j.succAbove)) ^ (1 / ((k + 2 : ℕ) : ℝ)) ≤
        (∫⁻ y : Fin (k + 2) → ℝ, g (Fin.last (k + 2)) y) ^ (1 / ((k + 2 : ℕ) : ℝ)) *
          (∫⁻ y : Fin (k + 2) → ℝ,
            (∏ j : Fin (k + 2), H j (y ∘ j.succAbove)) ^ (1 / ((k + 1 : ℕ) : ℝ))) ^
              (((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) := by
      have hf1 : AEMeasurable (fun y : Fin (k + 2) → ℝ ↦
          g (Fin.last (k + 2)) y ^ (1 / ((k + 2 : ℕ) : ℝ))) volume :=
        ((hg (Fin.last (k + 2))).pow_const _).aemeasurable
      have hf2 : AEMeasurable (fun y : Fin (k + 2) → ℝ ↦
          (∏ j : Fin (k + 2), H j (y ∘ j.succAbove)) ^ (1 / ((k + 2 : ℕ) : ℝ))) volume :=
        ((Finset.measurable_prod _ fun j _ ↦
          (hH_meas j).comp (measurable_succAbove_comp j)).pow_const _).aemeasurable
      have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq hf1 hf2
      have h1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have h2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have hexp1 : (1 / ((k + 2 : ℕ) : ℝ)) * ((k + 2 : ℕ) : ℝ) = 1 := by field_simp
      have hexp2 : (1 / ((k + 2 : ℕ) : ℝ)) * (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) =
          1 / ((k + 1 : ℕ) : ℝ) := by field_simp
      have hinvq : 1 / (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) =
          ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) := one_div_div _ _
      simp_rw [← ENNReal.rpow_mul, hexp1, ENNReal.rpow_one, hexp2, hinvq] at hhold
      exact hhold
    have hIH := loomisWhitney_pi_aux k H hH_meas
    have hle3 : (∫⁻ y : Fin (k + 2) → ℝ,
            (∏ j : Fin (k + 2), H j (y ∘ j.succAbove)) ^ (1 / ((k + 1 : ℕ) : ℝ))) ^
              (((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) ≤
        (∏ j : Fin (k + 2), ∫⁻ w : Fin (k + 2) → ℝ, g (Fin.castSucc j) w) ^
          (1 / ((k + 2 : ℕ) : ℝ)) := by
      refine (ENNReal.rpow_le_rpow hIH (by positivity)).trans_eq ?_
      rw [← ENNReal.rpow_mul]
      have h1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have h2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [show (1 / ((k + 1 : ℕ) : ℝ)) * (((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) =
          1 / ((k + 2 : ℕ) : ℝ) by field_simp]
      congr 1; exact Finset.prod_congr rfl fun j _ ↦ hH_int j
    refine hle1.trans (hle2.trans ?_)
    calc _ ≤ (∫⁻ y, g (Fin.last (k + 2)) y) ^ (1 / ((k + 2 : ℕ) : ℝ)) *
            (∏ j : Fin (k + 2), ∫⁻ w, g (Fin.castSucc j) w) ^ (1 / ((k + 2 : ℕ) : ℝ)) := by
          gcongr
      _ = _ := by
          rw [mul_comm, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
          congr 1
          exact (Fin.prod_univ_castSucc (fun j : Fin (k + 3) ↦ ∫⁻ y, g j y)).symm

/-- Exact constant-`1` Loomis–Whitney inequality on `Fin (m + 1) → ℝ` for `1 ≤ m`. -/
public theorem loomisWhitney_pi_of_one_le {m : ℕ} (hm : 1 ≤ m)
    (g : Fin (m + 1) → (Fin m → ℝ) → ℝ≥0∞) (hg : ∀ j, Measurable (g j)) :
    ∫⁻ x : Fin (m + 1) → ℝ,
        (∏ j : Fin (m + 1), g j (x ∘ j.succAbove)) ^ (1 / (m : ℝ)) ≤
      (∏ j : Fin (m + 1), ∫⁻ y : Fin m → ℝ, g j y) ^ (1 / (m : ℝ)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  exact loomisWhitney_pi_aux k g hg

/-- Exact constant-`1` Loomis–Whitney inequality on `EuclideanSpace ℝ (Fin (m + 1))` for `1 ≤ m`. -/
public theorem loomisWhitney_euclid {m : ℕ} (hm : 1 ≤ m)
    (g : Fin (m + 1) → (Fin m → ℝ) → ℝ≥0∞) (hg : ∀ j, Measurable (g j)) :
    ∫⁻ x : EuclideanSpace ℝ (Fin (m + 1)),
        (∏ j : Fin (m + 1), g j (fun i ↦ x (j.succAbove i))) ^ (1 / (m : ℝ)) ≤
      (∏ j : Fin (m + 1), ∫⁻ y : Fin m → ℝ, g j y) ^ (1 / (m : ℝ)) := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1))
  have hmeas : Measurable (fun x : Fin (m + 1) → ℝ ↦
      (∏ j : Fin (m + 1), g j (x ∘ j.succAbove)) ^ (1 / (m : ℝ))) :=
    (Finset.measurable_prod _ fun j _ ↦ (hg j).comp (measurable_succAbove_comp j)).pow_const _
  rw [show (∫⁻ x : EuclideanSpace ℝ (Fin (m + 1)),
      (∏ j : Fin (m + 1), g j (fun i ↦ x (j.succAbove i))) ^ (1 / (m : ℝ))) =
      ∫⁻ x : Fin (m + 1) → ℝ,
        (∏ j : Fin (m + 1), g j (x ∘ j.succAbove)) ^ (1 / (m : ℝ)) from hmp.lintegral_comp hmeas]
  exact loomisWhitney_pi_of_one_le hm g hg

/-! ### Cubes, Tubes, and Elementary Geometry -/

private lemma norm_le_dim_mul_of_coord_le {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) {L : ℝ}
    (hL : 0 ≤ L) (hcoord : ∀ i : Fin n, |u i| ≤ L) :
    ‖u‖ ≤ (n : ℝ) * L := by
  have hsq : ‖u‖ ^ 2 ≤ ((n : ℝ) * L) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin n, ‖u i‖ ^ 2
        = ∑ i : Fin n, |u i| ^ 2 := by simp [Real.norm_eq_abs]
      _ ≤ ∑ _i : Fin n, L ^ 2 := Finset.sum_le_sum fun i _ ↦
          sq_le_sq' (by linarith [abs_nonneg (u i), hcoord i]) (hcoord i)
      _ = (n : ℝ) * L ^ 2 := by simp
      _ ≤ (n : ℝ) ^ 2 * L ^ 2 := by
          rcases Nat.eq_zero_or_pos n with rfl | hn
          · simp
          · have h1 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
              have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
              nlinarith
            exact mul_le_mul_of_nonneg_right h1 (sq_nonneg L)
      _ = ((n : ℝ) * L) ^ 2 := by ring
  nlinarith [norm_nonneg u, mul_nonneg (Nat.cast_nonneg n) hL]

/-- Every closed cylindrical tube `kakeyaTube a v r` is measurable. -/
public lemma measurableSet_kakeyaTube {n : ℕ} (a v : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    MeasurableSet (kakeyaTube a v r) := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
      ‖(x - a) - ⟪x - a, v⟫_ℝ • v‖) := by fun_prop
  exact (isClosed_le hcont continuous_const).measurableSet

private lemma norm_sub_inner_smul_le_of_unit {n : ℕ} (u v : EuclideanSpace ℝ (Fin n))
    (hv : ‖v‖ = 1) (t : ℝ) :
    ‖u - ⟪u, v⟫_ℝ • v‖ ≤ ‖u - t • v‖ := by
  have hsq : ‖u - t • v‖ ^ 2 = ‖u - ⟪u, v⟫_ℝ • v‖ ^ 2 + (⟪u, v⟫_ℝ - t) ^ 2 := by
    have h1 : u - t • v = (u - ⟪u, v⟫_ℝ • v) + (⟪u, v⟫_ℝ - t) • v := by rw [sub_smul]; abel
    rw [h1, norm_add_sq_real]
    have horth : ⟪u - ⟪u, v⟫_ℝ • v, (⟪u, v⟫_ℝ - t) • v⟫_ℝ = 0 := by
      rw [inner_smul_right, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hv]
      simp only [conj_trivial]; ring
    rw [horth, norm_smul, hv, Real.norm_eq_abs, mul_one, sq_abs]; ring
  nlinarith [sq_nonneg (⟪u, v⟫_ℝ - t), norm_nonneg (u - ⟪u, v⟫_ℝ • v), norm_nonneg (u - t • v)]

private lemma norm_sub_inner_smul_le_norm {n : ℕ} (u v : EuclideanSpace ℝ (Fin n))
    (hv : ‖v‖ = 1) :
    ‖u - ⟪u, v⟫_ℝ • v‖ ≤ ‖u‖ := by
  simpa using norm_sub_inner_smul_le_of_unit u v hv 0

private lemma smul_mem_kakeyaTube_iff {n : ℕ} (a v : EuclideanSpace ℝ (Fin n)) {r s : ℝ}
    (hs : 0 < s) (x : EuclideanSpace ℝ (Fin n)) :
    s • x ∈ kakeyaTube a v (s * r) ↔ x ∈ kakeyaTube (s⁻¹ • a) v r := by
  simp only [kakeyaTube, mem_ofPred_eq]
  have hsub : s • x - a = s • (x - s⁻¹ • a) := by rw [smul_sub, smul_inv_smul₀ hs.ne']
  rw [hsub, inner_smul_left, RCLike.conj_to_real, mul_smul, ← smul_sub, norm_smul,
    Real.norm_eq_abs, abs_of_pos hs]
  exact mul_le_mul_iff_right₀ hs

private lemma norm_le_dim_mul_of_mem_euclidCube {n : ℕ} {c x y : EuclideanSpace ℝ (Fin n)}
    {L : ℝ} (hL : 0 ≤ L) (hx : x ∈ euclidCube c L) (hy : y ∈ euclidCube c L) :
    ‖x - y‖ ≤ (n : ℝ) * L :=
  norm_le_dim_mul_of_coord_le (x - y) hL fun i ↦ by
    rw [PiLp.sub_apply, abs_le]; constructor <;> linarith [(hx i).1, (hx i).2, (hy i).1, (hy i).2]

private lemma measurable_tubeSum {n : ℕ} {ι : Type*} (s : Finset ι)
    (a v : ι → EuclideanSpace ℝ (Fin n)) (w : ι → ℝ≥0) (r : ℝ) :
    Measurable (tubeSum s a v w r) :=
  Finset.measurable_sum s fun t _ ↦
    measurable_const.mul (measurable_const.indicator (measurableSet_kakeyaTube (a t) (v t) r))

private lemma lintegral_eq_smul_lintegral_comp {n : ℕ} {r : ℝ} (hr : 0 < r)
    {Φ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ x, Φ x = ENNReal.ofReal (r ^ n) * ∫⁻ y, Φ (r • y) := by
  have hmap : Measure.map (fun y : EuclideanSpace ℝ (Fin n) ↦ r • y) volume =
      ENNReal.ofReal (r ^ n)⁻¹ • (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
    have hsm := Measure.map_addHaar_smul (volume : Measure (EuclideanSpace ℝ (Fin n))) hr.ne'
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
    rw [hdim, abs_of_pos (inv_pos.2 (pow_pos hr n))] at hsm
    exact hsm
  have hch := lintegral_map (μ := volume) hΦ (measurable_const_smul r)
  rw [hmap, lintegral_smul_measure, smul_eq_mul] at hch
  rw [← hch, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]

/-! ### Near-Coordinate Multilinear Kakeya -/

/-- Single-cube bound for near-coordinate tubes on a cube of side `S ≥ 1`. -/
private lemma nearCoord_single_cube {m : ℕ} (hm : 1 ≤ m) {ι : Type*}
    (s : Fin (m + 1) → Finset ι)
    (a v : Fin (m + 1) → ι → EuclideanSpace ℝ (Fin (m + 1)))
    (w : Fin (m + 1) → ι → ℝ≥0)
    (c : EuclideanSpace ℝ (Fin (m + 1))) {S : ℝ} (hS : 1 ≤ S)
    (hv_norm : ∀ j, ∀ t ∈ s j, ‖v j t‖ = 1)
    (hv_near : ∀ j, ∀ t ∈ s j,
      ‖v j t - EuclideanSpace.single j 1‖ ≤ 1 / (4 * ((m + 1 : ℕ) : ℝ) * S)) :
    ∫⁻ x in euclidCube c S,
        (∏ j : Fin (m + 1), tubeSum (s j) (a j) (v j) (w j) 1 x) ^ (1 / (m : ℝ)) ≤
      ENNReal.ofReal ((6 : ℝ) ^ (m + 1)) *
        (∏ j : Fin (m + 1),
          ∑ t ∈ s j, ⨆ (_ : (kakeyaTube (a j t) (v j t) 1 ∩ euclidCube c S).Nonempty),
            (w j t : ℝ≥0∞)) ^ (1 / (m : ℝ)) := by
  classical
  let q := euclidCube c S
  let projBox : (j : Fin (m + 1)) → ι → Set (Fin m → ℝ) := fun j t ↦
    if hne : (kakeyaTube (a j t) (v j t) 1 ∩ q).Nonempty then
      Set.univ.pi fun i : Fin m ↦
        Icc (hne.choose (j.succAbove i) - 3) (hne.choose (j.succAbove i) + 3)
    else ∅
  have hbox_meas : ∀ j t, MeasurableSet (projBox j t) := fun j t ↦ by
    dsimp only [projBox]
    split_ifs with hne
    · exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
    · exact MeasurableSet.empty
  have hbox_vol : ∀ j t, volume (projBox j t) ≤
      ⨆ (_ : (kakeyaTube (a j t) (v j t) 1 ∩ q).Nonempty), ENNReal.ofReal ((6 : ℝ) ^ m) := by
    intro j t
    dsimp only [projBox]
    split_ifs with hne
    · rw [ciSup_pos hne, volume_pi, Measure.pi_pi]
      have hlen : ∀ i : Fin m,
          volume (Icc (hne.choose (j.succAbove i) - 3) (hne.choose (j.succAbove i) + 3)) =
            ENNReal.ofReal 6 := fun i ↦ by rw [Real.volume_Icc]; ring_nf
      simp_rw [hlen, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 6)]
      exact le_rfl
    · simp
  have hbox_cover : ∀ j, ∀ t ∈ s j, ∀ x ∈ q,
      (kakeyaTube (a j t) (v j t) 1).indicator (1 : EuclideanSpace ℝ (Fin (m + 1)) → ℝ≥0∞) x ≤
        (projBox j t).indicator 1 (fun i ↦ x (j.succAbove i)) := by
    intro j t ht x hx
    by_cases hxt : x ∈ kakeyaTube (a j t) (v j t) 1
    · have hne : (kakeyaTube (a j t) (v j t) 1 ∩ q).Nonempty := ⟨x, hxt, hx⟩
      rw [indicator_of_mem hxt, indicator_of_mem]
      · simp
      · dsimp only [projBox]
        rw [dite_eq_left hne]
        intro i _
        set x₀ := hne.choose
        have hx₀t : x₀ ∈ kakeyaTube (a j t) (v j t) 1 := hne.choose_spec.1
        have hx₀q : x₀ ∈ q := hne.choose_spec.2
        set u := x - x₀
        have hu_norm : ‖u‖ ≤ ((m + 1 : ℕ) : ℝ) * S :=
          norm_le_dim_mul_of_mem_euclidCube (by linarith) hx hx₀q
        have hu_perp : ‖u - ⟪u, v j t⟫_ℝ • v j t‖ ≤ 2 := by
          have hsub : u - ⟪u, v j t⟫_ℝ • v j t =
              ((x - a j t) - ⟪x - a j t, v j t⟫_ℝ • v j t) -
                ((x₀ - a j t) - ⟪x₀ - a j t, v j t⟫_ℝ • v j t) := by
            have : u = (x - a j t) - (x₀ - a j t) := by simp [u]
            rw [this, inner_sub_left, sub_smul]; abel
          rw [hsub]
          simp only [kakeyaTube, mem_ofPred_eq] at hxt hx₀t
          exact (norm_sub_le _ _).trans (by linarith)
        have hinner : |⟪u, v j t⟫_ℝ| ≤ ((m + 1 : ℕ) : ℝ) * S := by
          calc |⟪u, v j t⟫_ℝ| ≤ ‖u‖ * ‖v j t‖ := abs_real_inner_le_norm _ _
            _ = ‖u‖ := by rw [hv_norm j t ht, mul_one]
            _ ≤ ((m + 1 : ℕ) : ℝ) * S := hu_norm
        have hu_ej : ‖u - ⟪u, v j t⟫_ℝ • EuclideanSpace.single j (1 : ℝ)‖ ≤ 3 := by
          have hdecomp : u - ⟪u, v j t⟫_ℝ • EuclideanSpace.single j (1 : ℝ) =
              (u - ⟪u, v j t⟫_ℝ • v j t) +
                ⟪u, v j t⟫_ℝ • (v j t - EuclideanSpace.single j (1 : ℝ)) := by
            rw [smul_sub]; abel
          rw [hdecomp]
          have hterm2 : ‖⟪u, v j t⟫_ℝ • (v j t - EuclideanSpace.single j (1 : ℝ))‖ ≤ 1 := by
            rw [norm_smul, Real.norm_eq_abs]
            have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) * S := by positivity
            calc |⟪u, v j t⟫_ℝ| * ‖v j t - EuclideanSpace.single j (1 : ℝ)‖
                ≤ (((m + 1 : ℕ) : ℝ) * S) * (1 / (4 * ((m + 1 : ℕ) : ℝ) * S)) :=
                  mul_le_mul hinner (hv_near j t ht) (norm_nonneg _) hpos.le
              _ = 1 / 4 := by field_simp
              _ ≤ 1 := by norm_num
          exact (norm_add_le _ _).trans (by linarith)
        have hcoord : |x (j.succAbove i) - x₀ (j.succAbove i)| ≤ 3 := by
          have hval : (u - ⟪u, v j t⟫_ℝ • EuclideanSpace.single j (1 : ℝ)) (j.succAbove i) =
              x (j.succAbove i) - x₀ (j.succAbove i) := by
            simp [u, PiLp.sub_apply, PiLp.smul_apply, EuclideanSpace.single, j.succAbove_ne i]
          rw [← hval]
          exact (PiLp.norm_apply_le _ (j.succAbove i)).trans hu_ej
        rw [abs_le] at hcoord
        exact ⟨by linarith, by linarith⟩
    · rw [indicator_of_notMem hxt]; exact zero_le
  let g : Fin (m + 1) → (Fin m → ℝ) → ℝ≥0∞ := fun j y ↦
    ∑ t ∈ s j, (w j t : ℝ≥0∞) * (projBox j t).indicator 1 y
  have hg_meas : ∀ j, Measurable (g j) := fun j ↦
    Finset.measurable_sum _ fun t _ ↦
      measurable_const.mul (measurable_const.indicator (hbox_meas j t))
  have h1 : ∫⁻ x in q,
      (∏ j : Fin (m + 1), tubeSum (s j) (a j) (v j) (w j) 1 x) ^ (1 / (m : ℝ)) ≤
      ∫⁻ x : EuclideanSpace ℝ (Fin (m + 1)),
        (∏ j : Fin (m + 1), g j (fun i ↦ x (j.succAbove i))) ^ (1 / (m : ℝ)) := by
    refine (setLIntegral_mono' (measurableSet_euclidCube c S) fun x hx ↦ ?_).trans
      (setLIntegral_le_lintegral _ _)
    simp only [tubeSum, g]
    gcongr with j _ t ht
    exact hbox_cover j t ht x hx
  refine h1.trans ((loomisWhitney_euclid hm g hg_meas).trans ?_)
  have hg_int : ∀ j, ∫⁻ y : Fin m → ℝ, g j y ≤
      ENNReal.ofReal ((6 : ℝ) ^ m) *
        ∑ t ∈ s j, ⨆ (_ : (kakeyaTube (a j t) (v j t) 1 ∩ q).Nonempty), (w j t : ℝ≥0∞) := by
    intro j
    have hsum_eq : ∫⁻ y : Fin m → ℝ, g j y =
        ∑ t ∈ s j, ∫⁻ y : Fin m → ℝ, (w j t : ℝ≥0∞) * (projBox j t).indicator 1 y :=
      lintegral_finsetSum (f := fun t y ↦ (w j t : ℝ≥0∞) * (projBox j t).indicator 1 y) (s j)
        fun t _ ↦ measurable_const.mul (measurable_const.indicator (hbox_meas j t))
    rw [hsum_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    have hind_meas :
        Measurable (fun y : Fin m → ℝ ↦ (projBox j t).indicator (1 : (Fin m → ℝ) → ℝ≥0∞) y) :=
      measurable_one.indicator (hbox_meas j t)
    rw [lintegral_const_mul _ hind_meas,
      lintegral_indicator (hbox_meas j t), show (fun a : Fin m → ℝ ↦ (1 : (Fin m → ℝ) → ℝ≥0∞) a) =
        fun _ ↦ 1 from rfl, lintegral_one, Measure.restrict_apply_univ]
    calc (w j t : ℝ≥0∞) * volume (projBox j t)
        ≤ (w j t : ℝ≥0∞) *
            ⨆ (_ : (kakeyaTube (a j t) (v j t) 1 ∩ q).Nonempty), ENNReal.ofReal ((6 : ℝ) ^ m) := by
          gcongr; exact hbox_vol j t
      _ = ENNReal.ofReal ((6 : ℝ) ^ m) *
            ⨆ (_ : (kakeyaTube (a j t) (v j t) 1 ∩ q).Nonempty), (w j t : ℝ≥0∞) := by
          by_cases hne : (kakeyaTube (a j t) (v j t) 1 ∩ q).Nonempty
          · simp [hne, mul_comm]
          · simp [hne]
  calc (∏ j : Fin (m + 1), ∫⁻ y : Fin m → ℝ, g j y) ^ (1 / (m : ℝ))
      ≤ (∏ j : Fin (m + 1), ENNReal.ofReal ((6 : ℝ) ^ m) *
          ∑ t ∈ s j, ⨆ (_ : (kakeyaTube (a j t) (v j t) 1 ∩ q).Nonempty),
            (w j t : ℝ≥0∞)) ^ (1 / (m : ℝ)) := by
        gcongr with j _; exact hg_int j
    _ = ENNReal.ofReal ((6 : ℝ) ^ (m + 1)) *
          (∏ j : Fin (m + 1),
            ∑ t ∈ s j, ⨆ (_ : (kakeyaTube (a j t) (v j t) 1 ∩ q).Nonempty),
              (w j t : ℝ≥0∞)) ^ (1 / (m : ℝ)) := by
        rw [Finset.prod_mul_distrib, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
        congr 1
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← ENNReal.ofReal_pow (by positivity), ← pow_mul,
          ENNReal.ofReal_rpow_of_pos (by positivity)]
        congr 1
        have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6)]
        push_cast
        rw [show (m : ℝ) * ((m : ℝ) + 1) * (1 / (m : ℝ)) = ((m + 1 : ℕ) : ℝ) by
          push_cast; field_simp]
        exact Real.rpow_natCast 6 (m + 1)

/-- Tiling a cube of side `K * S` by `K ^ n` disjoint cubes of side `S`. -/
private lemma lintegral_euclidCube_tile {n : ℕ} (c : EuclideanSpace ℝ (Fin n))
    {S : ℝ} (hS : 0 < S) (K : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    ∫⁻ x in euclidCube c ((K : ℝ) * S), f x =
      ∑ b : Fin n → Fin K,
        ∫⁻ x in euclidCube (c + WithLp.toLp 2 fun i ↦ ((b i : ℕ) : ℝ) * S) S, f x := by
  let subcube : (Fin n → Fin K) → Set (EuclideanSpace ℝ (Fin n)) := fun b ↦
    euclidCube (c + WithLp.toLp 2 fun i ↦ ((b i : ℕ) : ℝ) * S) S
  have hunion : euclidCube c ((K : ℝ) * S) = ⋃ b : Fin n → Fin K, subcube b := by
    ext x
    simp only [mem_iUnion, subcube, mem_euclidCube_iff, PiLp.add_apply]
    constructor
    · intro hx
      have hidx : ∀ i, ⌊(x i - c i) / S⌋₊ < K := fun i ↦ by
        rw [Nat.floor_lt (div_nonneg (sub_nonneg.2 (hx i).1) hS.le), div_lt_iff₀ hS]
        linarith [(hx i).2]
      refine ⟨fun i ↦ ⟨⌊(x i - c i) / S⌋₊, hidx i⟩, fun i ↦ ?_⟩
      have hnonneg : 0 ≤ (x i - c i) / S := div_nonneg (sub_nonneg.2 (hx i).1) hS.le
      have hfl := (le_div_iff₀ hS).1 (Nat.floor_le hnonneg)
      have hlt := (div_lt_iff₀ hS).1 (Nat.lt_floor_add_one ((x i - c i) / S))
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨b, hb⟩ i
      have hb_nonneg : (0 : ℝ) ≤ (b i : ℕ) := Nat.cast_nonneg _
      have hb_le : ((b i : ℕ) : ℝ) + 1 ≤ (K : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (b i).2
      exact ⟨by nlinarith [(hb i).1], by nlinarith [(hb i).2]⟩
  have hdisj : Pairwise (Function.onFun Disjoint subcube) := by
    intro b₁ b₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    apply hne; ext i
    have h1 := hx₁ i; have h2 := hx₂ i
    simp only [PiLp.add_apply] at h1 h2
    have hn1 : (b₁ i : ℕ) < (b₂ i : ℕ) + 1 := by exact_mod_cast (by nlinarith :
      ((b₁ i : ℕ) : ℝ) < ((b₂ i : ℕ) : ℝ) + 1)
    have hn2 : (b₂ i : ℕ) < (b₁ i : ℕ) + 1 := by exact_mod_cast (by nlinarith :
      ((b₂ i : ℕ) : ℝ) < ((b₁ i : ℕ) : ℝ) + 1)
    omega
  rw [hunion, lintegral_iUnion (fun b ↦ measurableSet_euclidCube _ _) hdisj, tsum_fintype]

/-- One-step Guth scale reduction from side `R` to side `R / S`. -/
private lemma nearCoord_scale_step {m : ℕ} (hm : 1 ≤ m) {ι : Type*}
    (s : Fin (m + 1) → Finset ι)
    (a v : Fin (m + 1) → ι → EuclideanSpace ℝ (Fin (m + 1)))
    (w : Fin (m + 1) → ι → ℝ≥0)
    (c : EuclideanSpace ℝ (Fin (m + 1))) {S R : ℝ} (hS : 1 ≤ S) (hSR : S ≤ R)
    (hv_norm : ∀ j, ∀ t ∈ s j, ‖v j t‖ = 1)
    (hv_near : ∀ j, ∀ t ∈ s j,
      ‖v j t - EuclideanSpace.single j 1‖ ≤ 1 / (4 * ((m + 1 : ℕ) : ℝ) * S)) :
    let lam := ((m + 2 : ℕ) : ℝ) * S
    ∫⁻ x in euclidCube c R,
        (∏ j : Fin (m + 1), tubeSum (s j) (a j) (v j) (w j) 1 x) ^ (1 / (m : ℝ)) ≤
      ENNReal.ofReal ((6 * ((m + 2 : ℕ) : ℝ)) ^ (m + 1)) *
        ∫⁻ y in euclidCube (lam⁻¹ • c) (R / S),
          (∏ j : Fin (m + 1), tubeSum (s j) (fun t ↦ lam⁻¹ • a j t) (v j) (w j) 1 y) ^
            (1 / (m : ℝ)) := by
  classical
  intro lam
  have hS_pos : 0 < S := by linarith
  have hlam_pos : 0 < lam := by positivity
  let K : ℕ := ⌈R / S⌉₊
  have hKS_ge : R ≤ (K : ℝ) * S := (div_le_iff₀ hS_pos).1 (Nat.le_ceil (R / S))
  let subc : (Fin (m + 1) → Fin K) → EuclideanSpace ℝ (Fin (m + 1)) := fun b ↦
    c + WithLp.toLp 2 fun i ↦ ((b i : ℕ) : ℝ) * S
  have hsub_bound : ∀ b : Fin (m + 1) → Fin K,
      ∫⁻ x in euclidCube (subc b) S,
        (∏ j : Fin (m + 1), tubeSum (s j) (a j) (v j) (w j) 1 x) ^ (1 / (m : ℝ)) ≤
      ENNReal.ofReal ((6 : ℝ) ^ (m + 1)) * ENNReal.ofReal (S ^ (m + 1))⁻¹ *
        ∫⁻ x in euclidCube (subc b) S,
          (∏ j : Fin (m + 1), tubeSum (s j) (a j) (v j) (w j) lam x) ^ (1 / (m : ℝ)) := by
    intro b
    refine (nearCoord_single_cube hm s a v w (subc b) hS hv_norm hv_near).trans ?_
    rw [mul_assoc]
    gcongr
    set Cval := (∏ j : Fin (m + 1),
      ∑ t ∈ s j, ⨆ (_ : (kakeyaTube (a j t) (v j t) 1 ∩ euclidCube (subc b) S).Nonempty),
        (w j t : ℝ≥0∞)) ^ (1 / (m : ℝ))
    have hS_pow_pos : (0 : ℝ) < S ^ (m + 1) := by positivity
    have hconst_eq : Cval = ENNReal.ofReal (S ^ (m + 1))⁻¹ *
        ∫⁻ _ in euclidCube (subc b) S, Cval := by
      rw [setLIntegral_const, volume_euclidCube (subc b) hS_pos.le, ← mul_assoc,
        mul_comm (ENNReal.ofReal (S ^ (m + 1))⁻¹), mul_assoc,
        ← ENNReal.ofReal_mul (inv_nonneg.2 hS_pow_pos.le), inv_mul_cancel₀ hS_pow_pos.ne',
        ENNReal.ofReal_one, mul_one]
    rw [hconst_eq]
    refine mul_le_mul_right (setLIntegral_mono' (measurableSet_euclidCube _ _) fun x hx ↦ ?_) _
    simp only [Cval, tubeSum]
    gcongr with j _ t ht
    refine iSup_le fun hne ↦ ?_
    obtain ⟨x₀, hx₀t, hx₀q⟩ := hne
    have hx_thick : x ∈ kakeyaTube (a j t) (v j t) lam := by
      simp only [kakeyaTube, mem_ofPred_eq] at hx₀t ⊢
      have hdecomp : (x - a j t) - ⟪x - a j t, v j t⟫_ℝ • v j t =
          ((x₀ - a j t) - ⟪x₀ - a j t, v j t⟫_ℝ • v j t) +
            ((x - x₀) - ⟪x - x₀, v j t⟫_ℝ • v j t) := by
        have : x - a j t = (x₀ - a j t) + (x - x₀) := by abel
        rw [this, inner_add_left, add_smul]; abel
      rw [hdecomp]
      have h1 : ‖(x - x₀) - ⟪x - x₀, v j t⟫_ℝ • v j t‖ ≤ ‖x - x₀‖ :=
        norm_sub_inner_smul_le_norm (x - x₀) (v j t) (hv_norm j t ht)
      have h2 : ‖x - x₀‖ ≤ ((m + 1 : ℕ) : ℝ) * S :=
        norm_le_dim_mul_of_mem_euclidCube hS_pos.le hx hx₀q
      have h3 : 1 + ((m + 1 : ℕ) : ℝ) * S ≤ lam := by
        simp only [lam]; push_cast; nlinarith
      exact (norm_add_le _ _).trans (by linarith)
    rw [indicator_of_mem hx_thick, Pi.one_apply, mul_one]
  have hstep2 : ∫⁻ x in euclidCube c R,
        (∏ j : Fin (m + 1), tubeSum (s j) (a j) (v j) (w j) 1 x) ^ (1 / (m : ℝ)) ≤
      ENNReal.ofReal ((6 : ℝ) ^ (m + 1)) * ENNReal.ofReal (S ^ (m + 1))⁻¹ *
        ∫⁻ x in euclidCube c ((K : ℝ) * S),
          (∏ j : Fin (m + 1), tubeSum (s j) (a j) (v j) (w j) lam x) ^ (1 / (m : ℝ)) := by
    calc ∫⁻ x in euclidCube c R,
            (∏ j : Fin (m + 1), tubeSum (s j) (a j) (v j) (w j) 1 x) ^ (1 / (m : ℝ))
        ≤ ∫⁻ x in euclidCube c ((K : ℝ) * S),
            (∏ j : Fin (m + 1), tubeSum (s j) (a j) (v j) (w j) 1 x) ^ (1 / (m : ℝ)) :=
          lintegral_mono_set (euclidCube_mono c hKS_ge)
      _ = ∑ b : Fin (m + 1) → Fin K,
            ∫⁻ x in euclidCube (subc b) S,
              (∏ j : Fin (m + 1), tubeSum (s j) (a j) (v j) (w j) 1 x) ^ (1 / (m : ℝ)) :=
          lintegral_euclidCube_tile c hS_pos K _
      _ ≤ ∑ b : Fin (m + 1) → Fin K,
            ENNReal.ofReal ((6 : ℝ) ^ (m + 1)) * ENNReal.ofReal (S ^ (m + 1))⁻¹ *
              ∫⁻ x in euclidCube (subc b) S,
                (∏ j : Fin (m + 1), tubeSum (s j) (a j) (v j) (w j) lam x) ^ (1 / (m : ℝ)) :=
          Finset.sum_le_sum fun b _ ↦ hsub_bound b
      _ = _ := by rw [← Finset.mul_sum, ← lintegral_euclidCube_tile c hS_pos K]
  let F : EuclideanSpace ℝ (Fin (m + 1)) → ℝ≥0∞ := fun x ↦
    (euclidCube c ((K : ℝ) * S)).indicator
      (fun x ↦ (∏ j : Fin (m + 1), tubeSum (s j) (a j) (v j) (w j) lam x) ^ (1 / (m : ℝ))) x
  have hF_meas : Measurable F :=
    ((Finset.measurable_prod _ fun j _ ↦
      measurable_tubeSum (s j) (a j) (v j) (w j) lam).pow_const _).indicator
      (measurableSet_euclidCube _ _)
  have hKS_div : (K : ℝ) * S / lam ≤ R / S := by
    have hRS : (1 : ℝ) ≤ R / S := (one_le_div hS_pos).2 hSR
    have hK_lt : (K : ℝ) < R / S + 1 := Nat.ceil_lt_add_one (by linarith)
    have h3 : (3 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ m + 2 by omega)
    rw [div_le_iff₀ hlam_pos]
    simp only [lam]; nlinarith
  have hF_le : ∀ y : EuclideanSpace ℝ (Fin (m + 1)),
      F (lam • y) ≤ (euclidCube (lam⁻¹ • c) (R / S)).indicator
        (fun y ↦ (∏ j : Fin (m + 1),
          tubeSum (s j) (fun t ↦ lam⁻¹ • a j t) (v j) (w j) 1 y) ^ (1 / (m : ℝ))) y := by
    intro y
    by_cases hy : lam • y ∈ euclidCube c ((K : ℝ) * S)
    · have hy' : y ∈ euclidCube (lam⁻¹ • c) (R / S) := by
        intro i
        have hi := hy i
        simp only [PiLp.smul_apply, smul_eq_mul] at hi ⊢
        refine ⟨(inv_mul_le_iff₀ hlam_pos).2 hi.1, ?_⟩
        calc y i < lam⁻¹ * (c i + (K : ℝ) * S) := (lt_inv_mul_iff₀ hlam_pos).2 hi.2
          _ = lam⁻¹ * c i + (K : ℝ) * S / lam := by ring
          _ ≤ lam⁻¹ * c i + R / S := by linarith
      rw [show F (lam • y) = _ from indicator_of_mem hy _, indicator_of_mem hy']
      simp only [tubeSum]
      gcongr with j _ t _
      have hmem : lam • y ∈ kakeyaTube (a j t) (v j t) lam ↔
          y ∈ kakeyaTube (lam⁻¹ • a j t) (v j t) 1 := by
        simpa [mul_one] using smul_mem_kakeyaTube_iff (a j t) (v j t) hlam_pos y (r := 1)
      by_cases h : y ∈ kakeyaTube (lam⁻¹ • a j t) (v j t) 1
      · rw [indicator_of_mem (hmem.2 h), indicator_of_mem h]; rfl
      · rw [indicator_of_notMem (fun hh ↦ h (hmem.1 hh)), indicator_of_notMem h]
    · rw [show F (lam • y) = 0 from indicator_of_notMem hy _]; exact zero_le
  refine hstep2.trans ?_
  rw [← lintegral_indicator (measurableSet_euclidCube _ _)]
  change ENNReal.ofReal ((6 : ℝ) ^ (m + 1)) * ENNReal.ofReal (S ^ (m + 1))⁻¹ * ∫⁻ x, F x ≤ _
  rw [lintegral_eq_smul_lintegral_comp hlam_pos hF_meas, ← mul_assoc,
    mul_assoc (ENNReal.ofReal ((6 : ℝ) ^ (m + 1)))]
  have hcoeff : ENNReal.ofReal ((6 : ℝ) ^ (m + 1)) *
      (ENNReal.ofReal (S ^ (m + 1))⁻¹ * ENNReal.ofReal (lam ^ (m + 1))) =
      ENNReal.ofReal ((6 * ((m + 2 : ℕ) : ℝ)) ^ (m + 1)) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; simp only [lam, mul_pow]
    have hS_pow : S ^ (m + 1) ≠ 0 := by positivity
    field_simp
  rw [hcoeff]
  refine mul_le_mul_right ?_ _
  rw [← lintegral_indicator (measurableSet_euclidCube _ _)]
  exact lintegral_mono hF_le

/-- Iterated Guth induction on scales: `R ≤ S ^ (k + 1)`. -/
private lemma nearCoord_multilinearKakeya_pow {m : ℕ} (hm : 1 ≤ m) {S : ℝ} (hS : 1 ≤ S) :
    ∀ (k : ℕ) {ι : Type*} (s : Fin (m + 1) → Finset ι)
      (a v : Fin (m + 1) → ι → EuclideanSpace ℝ (Fin (m + 1)))
      (w : Fin (m + 1) → ι → ℝ≥0)
      (c : EuclideanSpace ℝ (Fin (m + 1))) {R : ℝ},
      0 ≤ R → R ≤ S ^ (k + 1) →
      (∀ j, ∀ t ∈ s j, ‖v j t‖ = 1) →
      (∀ j, ∀ t ∈ s j,
        ‖v j t - EuclideanSpace.single j 1‖ ≤ 1 / (4 * ((m + 1 : ℕ) : ℝ) * S)) →
      ∫⁻ x in euclidCube c R,
          (∏ j : Fin (m + 1), tubeSum (s j) (a j) (v j) (w j) 1 x) ^ (1 / (m : ℝ)) ≤
        ENNReal.ofReal (((6 * ((m + 2 : ℕ) : ℝ)) ^ (m + 1)) ^ (k + 1)) *
          (∏ j : Fin (m + 1), ∑ t ∈ s j, (w j t : ℝ≥0∞)) ^ (1 / (m : ℝ))
  | 0, ι, s, a, v, w, c, R, _, hR, hv_norm, hv_near => by
    refine (lintegral_mono_set (euclidCube_mono c (by simpa using hR))).trans ?_
    refine (nearCoord_single_cube hm s a v w c hS hv_norm hv_near).trans ?_
    gcongr with j _ t _
    · rw [pow_one]
      refine pow_le_pow_left₀ (by norm_num) ?_ _
      have : (1 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m + 2 by omega)
      linarith
    · exact iSup_le fun _ ↦ le_rfl
  | k + 1, ι, s, a, v, w, c, R, hR0, hR, hv_norm, hv_near => by
    by_cases hRS : R ≤ S
    · have h0 := nearCoord_multilinearKakeya_pow hm hS 0 s a v w c hR0 (by simpa using hRS)
        hv_norm hv_near
      refine h0.trans ?_
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      have hbase : (1 : ℝ) ≤ (6 * ((m + 2 : ℕ) : ℝ)) ^ (m + 1) :=
        one_le_pow₀ (by
          have : (1 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m + 2 by omega)
          linarith)
      exact pow_le_pow_right₀ hbase (by omega)
    · push Not at hRS
      have hstep := nearCoord_scale_step hm s a v w c hS hRS.le hv_norm hv_near
      have hdiv_le : R / S ≤ S ^ (k + 1) := by
        rw [div_le_iff₀ (by linarith : 0 < S)]; simpa [pow_succ] using hR
      have hIH := nearCoord_multilinearKakeya_pow hm hS k s
        (fun j t ↦ (((m + 2 : ℕ) : ℝ) * S)⁻¹ • a j t) v w
        ((((m + 2 : ℕ) : ℝ) * S)⁻¹ • c) (div_nonneg hR0 (by linarith)) hdiv_le hv_norm hv_near
      calc _ ≤ ENNReal.ofReal ((6 * ((m + 2 : ℕ) : ℝ)) ^ (m + 1)) *
              (ENNReal.ofReal (((6 * ((m + 2 : ℕ) : ℝ)) ^ (m + 1)) ^ (k + 1)) *
                (∏ j : Fin (m + 1), ∑ t ∈ s j, (w j t : ℝ≥0∞)) ^ (1 / (m : ℝ))) :=
            hstep.trans (by gcongr)
        _ = _ := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            congr 2; ring

/-- Near-coordinate multilinear Kakeya with `R ^ ε` loss. -/
private lemma nearCoord_multilinearKakeya {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    let C₃ : ℝ := (6 * ((m + 2 : ℕ) : ℝ)) ^ (m + 1)
    let S : ℝ := max 2 (C₃ ^ (1 / ε))
    ∀ {ι : Type*} (s : Fin (m + 1) → Finset ι)
      (a v : Fin (m + 1) → ι → EuclideanSpace ℝ (Fin (m + 1)))
      (w : Fin (m + 1) → ι → ℝ≥0)
      (c : EuclideanSpace ℝ (Fin (m + 1))) {R : ℝ},
      1 ≤ R →
      (∀ j, ∀ t ∈ s j, ‖v j t‖ = 1) →
      (∀ j, ∀ t ∈ s j,
        ‖v j t - EuclideanSpace.single j 1‖ ≤ 1 / (4 * ((m + 1 : ℕ) : ℝ) * S)) →
      ∫⁻ x in euclidCube c R,
          (∏ j : Fin (m + 1), tubeSum (s j) (a j) (v j) (w j) 1 x) ^ (1 / (m : ℝ)) ≤
        ENNReal.ofReal C₃ * ENNReal.ofReal (R ^ ε) *
          (∏ j : Fin (m + 1), ∑ t ∈ s j, (w j t : ℝ≥0∞)) ^ (1 / (m : ℝ)) := by
  intro C₃ S ι s a v w c R hR hv_norm hv_near
  have hC₃_pos : 0 < C₃ := by positivity
  have hS_ge2 : (2 : ℝ) ≤ S := le_max_left _ _
  have hS_ge1 : (1 : ℝ) ≤ S := by linarith
  have hlogS : 0 < Real.log S := Real.log_pos (by linarith)
  have hlogR : 0 ≤ Real.log R := Real.log_nonneg hR
  let k : ℕ := ⌊Real.log R / Real.log S⌋₊
  have hSk_le : S ^ k ≤ R :=
    (Real.log_le_log_iff (by positivity) (by linarith)).1 <| by
      rw [Real.log_pow]; exact (le_div_iff₀ hlogS).1 (Nat.floor_le (div_nonneg hlogR hlogS.le))
  have hR_le : R ≤ S ^ (k + 1) :=
    (Real.log_le_log_iff (by linarith) (by positivity)).1 <| by
      rw [Real.log_pow]; push_cast
      exact ((div_lt_iff₀ hlogS).1 (Nat.lt_floor_add_one (Real.log R / Real.log S))).le
  have hC₃_le_Sε : C₃ ≤ S ^ ε := by
    have hpow := Real.rpow_le_rpow (by positivity) (le_max_right (2 : ℝ) (C₃ ^ (1 / ε))) hε.le
    rwa [← Real.rpow_mul hC₃_pos.le, one_div_mul_cancel hε.ne', Real.rpow_one] at hpow
  have hpow_le : C₃ ^ (k + 1) ≤ C₃ * R ^ ε := by
    rw [pow_succ']
    refine mul_le_mul_of_nonneg_left ?_ hC₃_pos.le
    calc C₃ ^ k ≤ (S ^ ε) ^ k := pow_le_pow_left₀ hC₃_pos.le hC₃_le_Sε k
      _ = (S ^ k) ^ ε := by
        rw [← Real.rpow_natCast (S ^ ε), ← Real.rpow_mul (by linarith), mul_comm,
          Real.rpow_mul (by linarith), Real.rpow_natCast]
      _ ≤ R ^ ε := Real.rpow_le_rpow (by positivity) hSk_le hε.le
  refine (nearCoord_multilinearKakeya_pow hm hS_ge1 k s a v w c (by linarith) hR_le
    hv_norm hv_near).trans ?_
  rw [← ENNReal.ofReal_mul hC₃_pos.le]
  gcongr

/-! ### Explicit Adjugate Inverse Bound and Arbitrary Transverse Directions -/

private lemma det_abs_le_factorial {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : ∀ i j, |M i j| ≤ 1) :
    |M.det| ≤ (Nat.factorial n : ℝ) := by
  rw [Matrix.det_apply']
  calc |∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin n, M (σ i) i|
      ≤ ∑ σ : Equiv.Perm (Fin n), |(Equiv.Perm.sign σ : ℝ) * ∏ i : Fin n, M (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), (1 : ℝ) := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        have hsign : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [abs_mul, hsign, one_mul, Finset.abs_prod]
        calc ∏ i : Fin n, |M (σ i) i| ≤ ∏ _i : Fin n, (1 : ℝ) := by
              gcongr with i _; exact hM (σ i) i
          _ = 1 := Finset.prod_const_one
    _ = (Nat.factorial n : ℝ) := by simp [Fintype.card_perm, Fintype.card_fin]

private lemma adjugate_abs_le_factorial {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : ∀ i j, |M i j| ≤ 1) (i j : Fin n) :
    |M.adjugate i j| ≤ (Nat.factorial n : ℝ) := by
  rw [Matrix.adjugate_apply]
  refine det_abs_le_factorial _ fun a b ↦ ?_
  by_cases ha : a = j
  · subst ha; rw [Matrix.updateRow_self]
    by_cases hb : b = i
    · subst hb; simp
    · simp [Pi.single_eq_of_ne hb]
  · rw [Matrix.updateRow_ne ha]; exact hM a b

private noncomputable def smulCLE (n : ℕ) {r : ℝ} (hr : r ≠ 0) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦ r • x
      invFun := fun x ↦ r⁻¹ • x
      map_add' := fun x y ↦ smul_add r x y
      map_smul' := fun s x ↦ smul_comm r s x
      left_inv := fun x ↦ inv_smul_smul₀ hr x
      right_inv := fun x ↦ smul_inv_smul₀ hr x }

private lemma exists_cle_of_transverse {n : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin n))
    {ν : ℝ} (hν : 0 < ν) (hu : ∀ j, ‖u j‖ ≤ 1)
    (hdet : ν ≤ |Matrix.det (fun i j ↦ u j i)|) :
    ∃ A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      (∀ j, A (EuclideanSpace.single j 1) = u j) ∧
      |A.toLinearEquiv.toLinearMap.det| ≤ (Nat.factorial n : ℝ) ∧
      ∀ x, ‖A.symm x‖ ≤ max 1 ((n : ℝ) ^ 2 * (Nat.factorial n : ℝ) / ν) * ‖x‖ := by
  let M : Matrix (Fin n) (Fin n) ℝ := fun i j ↦ u j i
  have hM_le : ∀ i j, |M i j| ≤ 1 := fun i j ↦ (PiLp.norm_apply_le (u j) i).trans (hu j)
  have hdet_ne : M.det ≠ 0 := by intro h0; rw [h0, abs_zero] at hdet; linarith
  let Minv : Matrix (Fin n) (Fin n) ℝ := M.det⁻¹ • M.adjugate
  have hmul1 : M * Minv = 1 := by
    simp [Minv, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hdet_ne]
  have hmul2 : Minv * M = 1 := by
    simp [Minv, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hdet_ne]
  let eLp : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm
  let Llin : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := M.mulVec, map_add' := M.mulVec_add,
      map_smul' := fun r x ↦ by simp [Matrix.mulVec_smul],
      invFun := Minv.mulVec,
      left_inv := fun x ↦ by rw [Matrix.mulVec_mulVec, hmul2, Matrix.one_mulVec],
      right_inv := fun x ↦ by rw [Matrix.mulVec_mulVec, hmul1, Matrix.one_mulVec] }
  let A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    eLp.symm.trans (Llin.toContinuousLinearEquiv.trans eLp)
  refine ⟨A, ?_, ?_, ?_⟩
  · intro j; ext i
    change (M.mulVec (fun k ↦ (EuclideanSpace.single j (1 : ℝ)) k)) i = u j i
    simp [Matrix.mulVec, dotProduct, EuclideanSpace.single, PiLp.single_apply, M]
  · have hA_det : A.toLinearEquiv.toLinearMap.det = M.det := by
      have hconj : A.toLinearEquiv.toLinearMap =
          eLp.toLinearEquiv.toLinearMap ∘ₗ Llin.toLinearMap ∘ₗ
            eLp.toLinearEquiv.symm.toLinearMap := rfl
      rw [hconj, LinearMap.det_conj Llin.toLinearMap eLp.toLinearEquiv]
      exact LinearMap.det_toLin' M
    rw [hA_det]; exact det_abs_le_factorial M hM_le
  · intro x
    have hcoord : ∀ j : Fin n, |(A.symm x) j| ≤
        (n : ℝ) * ((Nat.factorial n : ℝ) / ν) * ‖x‖ := fun j ↦ by
      have hval : (A.symm x) j = ∑ k : Fin n, Minv j k * x k := by
        change (Minv.mulVec (fun k ↦ x k)) j = _; simp [Matrix.mulVec, dotProduct]
      rw [hval]
      calc |∑ k : Fin n, Minv j k * x k|
          ≤ ∑ k : Fin n, |Minv j k * x k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin n, ((Nat.factorial n : ℝ) / ν) * ‖x‖ := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [abs_mul]
            have hMinv : |Minv j k| ≤ (Nat.factorial n : ℝ) / ν := by
              simp only [Minv, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_inv, div_eq_inv_mul]
              exact mul_le_mul (inv_anti₀ hν hdet) (adjugate_abs_le_factorial M hM_le j k)
                (abs_nonneg _) (inv_nonneg.2 hν.le)
            exact mul_le_mul hMinv (PiLp.norm_apply_le x k) (abs_nonneg _) (by positivity)
        _ = (n : ℝ) * ((Nat.factorial n : ℝ) / ν) * ‖x‖ := by simp [mul_assoc]
    have hle := norm_le_dim_mul_of_coord_le (A.symm x) (by positivity) hcoord
    refine hle.trans ?_
    rw [show (n : ℝ) * ((n : ℝ) * ((Nat.factorial n : ℝ) / ν) * ‖x‖) =
        ((n : ℝ) ^ 2 * (Nat.factorial n : ℝ) / ν) * ‖x‖ by ring]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg x)

/-- Explicit grid index assigning every vector with `‖v‖ ≤ 1` to one of `(2 * M + 1) ^ n` cells. -/
private noncomputable def dirGrid {n : ℕ} (M : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    Fin n → Fin (2 * M + 1) :=
  fun i ↦
    if h : ⌊(v i + 1) * (M : ℝ)⌋₊ < 2 * M + 1 then ⟨⌊(v i + 1) * (M : ℝ)⌋₊, h⟩
    else ⟨0, Nat.succ_pos _⟩

private lemma dirGrid_dist_le {n : ℕ} {M : ℕ} (hM : 1 ≤ M)
    {v₁ v₂ : EuclideanSpace ℝ (Fin n)} (hv₁ : ‖v₁‖ ≤ 1) (hv₂ : ‖v₂‖ ≤ 1)
    (heq : dirGrid M v₁ = dirGrid M v₂) :
    ‖v₁ - v₂‖ ≤ (n : ℝ) / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hbound : ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ ≤ 1 → ∀ i : Fin n,
      ⌊(v i + 1) * (M : ℝ)⌋₊ < 2 * M + 1 := fun v hv i ↦ by
    have hvi := abs_le.1 ((PiLp.norm_apply_le v i).trans hv)
    rw [Nat.floor_lt (mul_nonneg (by linarith) hM_pos.le)]; push_cast; nlinarith
  have hcoord : ∀ i : Fin n, |(v₁ - v₂) i| ≤ 1 / (M : ℝ) := fun i ↦ by
    have h1 := hbound v₁ hv₁ i
    have h2 := hbound v₂ hv₂ i
    have hfeq : ⌊(v₁ i + 1) * (M : ℝ)⌋₊ = ⌊(v₂ i + 1) * (M : ℝ)⌋₊ := by
      have hi := congrFun heq i
      simp only [dirGrid, dite_eq_left h1, dite_eq_left h2, Fin.mk.injEq] at hi
      exact hi
    have hv1_nonneg : 0 ≤ (v₁ i + 1) * (M : ℝ) := by
      have := (abs_le.1 ((PiLp.norm_apply_le v₁ i).trans hv₁)).1; nlinarith
    have hv2_nonneg : 0 ≤ (v₂ i + 1) * (M : ℝ) := by
      have := (abs_le.1 ((PiLp.norm_apply_le v₂ i).trans hv₂)).1; nlinarith
    have hfl1 := Nat.floor_le hv1_nonneg
    have hlt1 := Nat.lt_floor_add_one ((v₁ i + 1) * (M : ℝ))
    have hfl2 := Nat.floor_le hv2_nonneg
    have hlt2 := Nat.lt_floor_add_one ((v₂ i + 1) * (M : ℝ))
    rw [hfeq] at hfl1 hlt1
    rw [PiLp.sub_apply, abs_le]
    constructor
    · rw [neg_le, ← mul_le_mul_iff_left₀ hM_pos, one_div_mul_cancel hM_pos.ne']; nlinarith
    · rw [le_div_iff₀ hM_pos]; nlinarith
  have hle := norm_le_dim_mul_of_coord_le (v₁ - v₂) (by positivity) hcoord
  rwa [mul_one_div] at hle

private lemma norm_normalize_sub_le {n : ℕ} {w e : EuclideanSpace ℝ (Fin n)}
    (he : ‖e‖ = 1) (hw : ‖w - e‖ ≤ 1 / 2) :
    ‖‖w‖⁻¹ • w - e‖ ≤ 2 * ‖w - e‖ := by
  have hw_pos : 0 < ‖w‖ := by
    have := norm_sub_norm_le e w; rw [norm_sub_rev, he] at this; linarith
  have h1 : ‖‖w‖⁻¹ • w - w‖ = |1 - ‖w‖| := by
    rw [show ‖w‖⁻¹ • w - w = (‖w‖⁻¹ - 1) • w by rw [sub_smul, one_smul], norm_smul,
      Real.norm_eq_abs, ← abs_of_pos hw_pos, ← abs_mul, abs_of_pos hw_pos]
    congr 1; field_simp
  have h2 : |1 - ‖w‖| ≤ ‖w - e‖ := by rw [← he, abs_sub_comm]; exact abs_norm_sub_norm_le w e
  calc ‖‖w‖⁻¹ • w - e‖ = ‖(‖w‖⁻¹ • w - w) + (w - e)‖ := by abel_nf
    _ ≤ ‖‖w‖⁻¹ • w - w‖ + ‖w - e‖ := norm_add_le _ _
    _ = |1 - ‖w‖| + ‖w - e‖ := by rw [h1]
    _ ≤ 2 * ‖w - e‖ := by linarith

/-- Explicit constant for the transverse multilinear Kakeya inequality in `ℝ^{m + 1}`. -/
public noncomputable def multilinearKakeyaConst (m : ℕ) (ν ε : ℝ) : ℝ≥0 :=
  let C₃ : ℝ := (6 * ((m + 2 : ℕ) : ℝ)) ^ (m + 1)
  let S : ℝ := max 2 (C₃ ^ (1 / ε))
  let δ₀ : ℝ := 1 / (4 * ((m + 1 : ℕ) : ℝ) * S)
  let B : ℝ := max 1 (((m + 1 : ℕ) : ℝ) ^ 2 * (Nat.factorial (m + 1) : ℝ) / ν)
  let M : ℕ := ⌈4 * ((m + 1 : ℕ) : ℝ) * B / δ₀⌉₊ + 1
  Real.toNNReal ((((2 * M + 1 : ℕ) : ℝ) ^ ((m + 1) * (m + 1))) *
    (Nat.factorial (m + 1) : ℝ) * B ^ (m + 1) * C₃ * (3 * ((m + 1 : ℕ) : ℝ)) ^ ε)

/-- Transverse multilinear Kakeya inequality for unit-radius tubes on a cube of side `R ≥ 1`. -/
public theorem multilinearKakeya_unit {m : ℕ} (hm : 1 ≤ m) {ν ε : ℝ} (hν : 0 < ν) (hε : 0 < ε)
    {ι : Type*} (s : Fin (m + 1) → Finset ι)
    (a v : Fin (m + 1) → ι → EuclideanSpace ℝ (Fin (m + 1)))
    (w : Fin (m + 1) → ι → ℝ≥0)
    (c : EuclideanSpace ℝ (Fin (m + 1))) {R : ℝ} (hR : 1 ≤ R)
    (hv_norm : ∀ j, ∀ t ∈ s j, ‖v j t‖ = 1)
    (htrans : ∀ t : Fin (m + 1) → ι, (∀ j, t j ∈ s j) →
      ν ≤ |Matrix.det (fun i j ↦ v j (t j) i)|) :
    ∫⁻ x in euclidCube c R,
        (∏ j : Fin (m + 1), tubeSum (s j) (a j) (v j) (w j) 1 x) ^ (1 / (m : ℝ)) ≤
      (multilinearKakeyaConst m ν ε : ℝ≥0∞) * ENNReal.ofReal (R ^ ε) *
        (∏ j : Fin (m + 1), ∑ t ∈ s j, (w j t : ℝ≥0∞)) ^ (1 / (m : ℝ)) := by
  classical
  let C₃ : ℝ := (6 * ((m + 2 : ℕ) : ℝ)) ^ (m + 1)
  let S : ℝ := max 2 (C₃ ^ (1 / ε))
  let δ₀ : ℝ := 1 / (4 * ((m + 1 : ℕ) : ℝ) * S)
  let B : ℝ := max 1 (((m + 1 : ℕ) : ℝ) ^ 2 * (Nat.factorial (m + 1) : ℝ) / ν)
  let M : ℕ := ⌈4 * ((m + 1 : ℕ) : ℝ) * B / δ₀⌉₊ + 1
  have hC₃_pos : 0 < C₃ := by positivity
  have hS_ge2 : (2 : ℝ) ≤ S := le_max_left _ _
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hB_ge1 : (1 : ℝ) ≤ B := le_max_left _ _
  have hB_pos : 0 < B := by linarith
  have hM_ge1 : 1 ≤ M := Nat.succ_le_succ (Nat.zero_le _)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hmesh : ((m + 1 : ℕ) : ℝ) / (M : ℝ) ≤ δ₀ / (4 * B) := by
    have hceil : 4 * ((m + 1 : ℕ) : ℝ) * B / δ₀ ≤ (M : ℝ) := by
      have h1 := Nat.le_ceil (4 * ((m + 1 : ℕ) : ℝ) * B / δ₀)
      have h2 : (⌈4 * ((m + 1 : ℕ) : ℝ) * B / δ₀⌉₊ : ℝ) ≤ (M : ℝ) :=
        Nat.cast_le.2 (Nat.le_succ _)
      exact h1.trans h2
    rw [div_le_iff₀ hM_pos]
    have h1 := (div_le_iff₀ hδ₀_pos).1 hceil
    have h4B : (0 : ℝ) < 4 * B := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ h4B]; linarith
  let Grid := Fin (m + 1) → Fin (2 * M + 1)
  let sub : Fin (m + 1) → Grid → Finset ι := fun j g ↦
    (s j).filter fun t ↦ dirGrid M (v j t) = g
  have hsplit : ∀ j x, tubeSum (s j) (a j) (v j) (w j) 1 x =
      ∑ g : Grid, tubeSum (sub j g) (a j) (v j) (w j) 1 x := fun j x ↦ by
    simp only [tubeSum, sub]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun t ↦ dirGrid M (v j t))
      (fun _ _ ↦ Finset.mem_univ _)]
  have hprod_split : ∀ x,
      (∏ j : Fin (m + 1), tubeSum (s j) (a j) (v j) (w j) 1 x) ^ (1 / (m : ℝ)) ≤
        ∑ G : Fin (m + 1) → Grid,
          (∏ j : Fin (m + 1), tubeSum (sub j (G j)) (a j) (v j) (w j) 1 x) ^ (1 / (m : ℝ)) := by
    intro x
    simp_rw [hsplit]
    rw [Fintype.prod_sum]
    have hm1 : 1 / (m : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hm) (Nat.cast_nonneg m)
    exact rpow_sum_le_sum_rpow Finset.univ _ (by positivity) hm1
  have hcell_bound : ∀ G : Fin (m + 1) → Grid,
      ∫⁻ x in euclidCube c R,
        (∏ j : Fin (m + 1), tubeSum (sub j (G j)) (a j) (v j) (w j) 1 x) ^ (1 / (m : ℝ)) ≤
      ENNReal.ofReal ((Nat.factorial (m + 1) : ℝ) * B ^ (m + 1) * C₃ *
          (3 * ((m + 1 : ℕ) : ℝ)) ^ ε) *
        ENNReal.ofReal (R ^ ε) *
        (∏ j : Fin (m + 1), ∑ t ∈ s j, (w j t : ℝ≥0∞)) ^ (1 / (m : ℝ)) := by
    intro G
    by_cases hall : ∀ j : Fin (m + 1), (sub j (G j)).Nonempty
    · choose t₀ ht₀ using hall
      let u : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) := fun j ↦ v j (t₀ j)
      have hu_mem : ∀ j, t₀ j ∈ s j := fun j ↦ (Finset.mem_filter.1 (ht₀ j)).1
      have hu_norm : ∀ j, ‖u j‖ ≤ 1 := fun j ↦ (hv_norm j (t₀ j) (hu_mem j)).le
      obtain ⟨A, hA_basis, hA_det, hA_inv⟩ :=
        exists_cle_of_transverse u hν hu_norm (htrans t₀ hu_mem)
      let v' : Fin (m + 1) → ι → EuclideanSpace ℝ (Fin (m + 1)) := fun j t ↦
        ‖A.symm (v j t)‖⁻¹ • A.symm (v j t)
      let a' : Fin (m + 1) → ι → EuclideanSpace ℝ (Fin (m + 1)) := fun j t ↦
        B⁻¹ • A.symm (a j t)
      have hdiff_le : ∀ j, ∀ t ∈ sub j (G j),
          ‖A.symm (v j t) - EuclideanSpace.single j (1 : ℝ)‖ ≤ δ₀ / 4 := fun j t ht ↦ by
        have ht_s : t ∈ s j := (Finset.mem_filter.1 ht).1
        have hgrid : dirGrid M (v j t) = dirGrid M (u j) :=
          (Finset.mem_filter.1 ht).2.trans (Finset.mem_filter.1 (ht₀ j)).2.symm
        have hdist : ‖v j t - u j‖ ≤ ((m + 1 : ℕ) : ℝ) / (M : ℝ) :=
          dirGrid_dist_le hM_ge1 (hv_norm j t ht_s).le (hu_norm j) hgrid
        have hsymm_u : A.symm (u j) = EuclideanSpace.single j (1 : ℝ) := by
          rw [← hA_basis j, ContinuousLinearEquiv.symm_apply_apply]
        rw [← hsymm_u, ← map_sub]
        calc ‖A.symm (v j t - u j)‖ ≤ B * ‖v j t - u j‖ := hA_inv _
          _ ≤ B * (((m + 1 : ℕ) : ℝ) / (M : ℝ)) := mul_le_mul_of_nonneg_left hdist hB_pos.le
          _ ≤ B * (δ₀ / (4 * B)) := mul_le_mul_of_nonneg_left hmesh hB_pos.le
          _ = δ₀ / 4 := by field_simp
      have hδ₀_le : δ₀ ≤ 1 / 4 := by
        simp only [δ₀]
        have : (4 : ℝ) ≤ 4 * ((m + 1 : ℕ) : ℝ) * S := by
          have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m + 1 by omega)
          nlinarith
        exact one_div_le_one_div_of_le (by norm_num) this
      have hv'_pos : ∀ j, ∀ t ∈ sub j (G j), 0 < ‖A.symm (v j t)‖ := fun j t ht ↦ by
        have hnorm_e : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by
          simp [EuclideanSpace.single, PiLp.norm_single]
        have := norm_sub_norm_le (EuclideanSpace.single j (1 : ℝ)) (A.symm (v j t))
        rw [norm_sub_rev, hnorm_e] at this
        linarith [hdiff_le j t ht]
      have hv'_norm : ∀ j, ∀ t ∈ sub j (G j), ‖v' j t‖ = 1 := fun j t ht ↦ by
        simp only [v', norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hv'_pos j t ht)]
        exact inv_mul_cancel₀ (hv'_pos j t ht).ne'
      have hv'_near : ∀ j, ∀ t ∈ sub j (G j),
          ‖v' j t - EuclideanSpace.single j 1‖ ≤ δ₀ := fun j t ht ↦ by
        have hnorm_e : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by
          simp [EuclideanSpace.single, PiLp.norm_single]
        exact (norm_normalize_sub_le hnorm_e (by linarith [hdiff_le j t ht])).trans
          (by linarith [hdiff_le j t ht])
      let T : EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
        (smulCLE (m + 1) hB_pos.ne').trans A
      have hT_symm : ∀ x, T.symm x = B⁻¹ • A.symm x := fun x ↦ by simp [T, smulCLE]
      have hT_det : |T.toLinearEquiv.toLinearMap.det| ≤
          (Nat.factorial (m + 1) : ℝ) * B ^ (m + 1) := by
        have hcomp : T.toLinearEquiv.toLinearMap =
            A.toLinearEquiv.toLinearMap ∘ₗ
              (smulCLE (m + 1) hB_pos.ne').toLinearEquiv.toLinearMap := rfl
        rw [hcomp, LinearMap.det_comp, abs_mul]
        have hsmul_det : ((smulCLE (m + 1) hB_pos.ne').toLinearEquiv.toLinearMap).det =
            B ^ (m + 1) := by
          have : (smulCLE (m + 1) hB_pos.ne').toLinearEquiv.toLinearMap =
              B • (LinearMap.id : EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ] _) := by
            ext x; simp [smulCLE]
          rw [this, LinearMap.det_smul, LinearMap.det_id, mul_one]
          have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1 := by simp
          rw [hdim]
        rw [hsmul_det, abs_of_pos (pow_pos hB_pos (m + 1))]
        exact mul_le_mul_of_nonneg_right hA_det (pow_pos hB_pos (m + 1)).le
      let c' : EuclideanSpace ℝ (Fin (m + 1)) :=
        B⁻¹ • A.symm c - WithLp.toLp 2 (fun _ ↦ ((m + 1 : ℕ) : ℝ) * R)
      let R' : ℝ := 3 * ((m + 1 : ℕ) : ℝ) * R
      have hR'_ge1 : 1 ≤ R' := by
        have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m + 1 by omega)
        simp only [R']; nlinarith
      have hcube_img : ∀ z, T z ∈ euclidCube c R → z ∈ euclidCube c' R' := fun z hz ↦ by
        have hcx : c ∈ euclidCube c R := fun i ↦ ⟨le_rfl, by linarith⟩
        have hnorm_diff : ‖T z - c‖ ≤ ((m + 1 : ℕ) : ℝ) * R :=
          norm_le_dim_mul_of_mem_euclidCube (by linarith) hz hcx
        have hz_diff : ‖z - B⁻¹ • A.symm c‖ ≤ ((m + 1 : ℕ) : ℝ) * R := by
          have heq : z - B⁻¹ • A.symm c = B⁻¹ • A.symm (T z - c) := by
            rw [map_sub, smul_sub, ← hT_symm (T z), ContinuousLinearEquiv.symm_apply_apply]
          rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hB_pos)]
          calc B⁻¹ * ‖A.symm (T z - c)‖ ≤ B⁻¹ * (B * ‖T z - c‖) :=
                mul_le_mul_of_nonneg_left (hA_inv _) (inv_nonneg.2 hB_pos.le)
            _ = ‖T z - c‖ := by field_simp
            _ ≤ ((m + 1 : ℕ) : ℝ) * R := hnorm_diff
        intro i
        have hi := abs_le.1 ((PiLp.norm_apply_le _ i).trans hz_diff)
        simp only [PiLp.sub_apply] at hi
        simp only [c', R', PiLp.sub_apply]
        have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) * R := by positivity
        exact ⟨by linarith, by linarith⟩
      have htube_img : ∀ j, ∀ t ∈ sub j (G j), ∀ z,
          T z ∈ kakeyaTube (a j t) (v j t) 1 → z ∈ kakeyaTube (a' j t) (v' j t) 1 := by
        intro j t ht z htz
        simp only [kakeyaTube, mem_ofPred_eq] at htz ⊢
        have hpos_v : 0 < ‖A.symm (v j t)‖ := hv'_pos j t ht
        set s_sc := B⁻¹ * ⟪T z - a j t, v j t⟫_ℝ * ‖A.symm (v j t)‖
        have h1 := norm_sub_inner_smul_le_of_unit (z - a' j t) (v' j t) (hv'_norm j t ht) s_sc
        have h2 : (z - a' j t) - s_sc • v' j t =
            B⁻¹ • A.symm ((T z - a j t) - ⟪T z - a j t, v j t⟫_ℝ • v j t) := by
          have hz_eq : z - a' j t = B⁻¹ • A.symm (T z - a j t) := by
            rw [map_sub, smul_sub, ← hT_symm (T z), ContinuousLinearEquiv.symm_apply_apply]
          have hs_eq : s_sc • v' j t = B⁻¹ • A.symm (⟪T z - a j t, v j t⟫_ℝ • v j t) := by
            simp only [s_sc, v', map_smul, smul_smul]; congr 1
            have : ‖A.symm (v j t)‖ ≠ 0 := hpos_v.ne'; field_simp
          rw [hz_eq, hs_eq, ← smul_sub, ← map_sub]
        refine h1.trans ?_
        rw [h2, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hB_pos)]
        calc B⁻¹ * ‖A.symm ((T z - a j t) - ⟪T z - a j t, v j t⟫_ℝ • v j t)‖
            ≤ B⁻¹ * (B * ‖(T z - a j t) - ⟪T z - a j t, v j t⟫_ℝ • v j t‖) :=
              mul_le_mul_of_nonneg_left (hA_inv _) (inv_nonneg.2 hB_pos.le)
          _ = ‖(T z - a j t) - ⟪T z - a j t, v j t⟫_ℝ • v j t‖ := by field_simp
          _ ≤ 1 := htz
      let Φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ≥0∞ := fun x ↦
        (euclidCube c R).indicator
          (fun x ↦ (∏ j : Fin (m + 1), tubeSum (sub j (G j)) (a j) (v j) (w j) 1 x) ^
            (1 / (m : ℝ))) x
      have hΦ_meas : Measurable Φ :=
        ((Finset.measurable_prod _ fun j _ ↦
          measurable_tubeSum (sub j (G j)) (a j) (v j) (w j) 1).pow_const _).indicator
          (measurableSet_euclidCube _ _)
      have hT_det_ne : T.toLinearEquiv.toLinearMap.det ≠ 0 :=
        T.toLinearEquiv.isUnit_det'.ne_zero
      have hmapT : Measure.map (⇑T) (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) =
          ENNReal.ofReal |T.toLinearEquiv.toLinearMap.det|⁻¹ • volume := by
        simpa using Measure.map_linearMap_addHaar_eq_smul_addHaar
          (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) hT_det_ne
      have hch : ∫⁻ x in euclidCube c R,
            (∏ j : Fin (m + 1), tubeSum (sub j (G j)) (a j) (v j) (w j) 1 x) ^ (1 / (m : ℝ)) =
          ENNReal.ofReal |T.toLinearEquiv.toLinearMap.det| * ∫⁻ z, Φ (T z) := by
        rw [← lintegral_indicator (measurableSet_euclidCube _ _)]
        change ∫⁻ x, Φ x = _
        have h := lintegral_map (μ := volume) hΦ_meas T.continuous.measurable
        rw [hmapT, lintegral_smul_measure, smul_eq_mul] at h
        rw [← h, ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _),
          mul_inv_cancel₀ (abs_ne_zero.2 hT_det_ne), ENNReal.ofReal_one, one_mul]
      have hΦ_le : ∀ z, Φ (T z) ≤ (euclidCube c' R').indicator
          (fun z ↦ (∏ j : Fin (m + 1),
            tubeSum (sub j (G j)) (a' j) (v' j) (w j) 1 z) ^ (1 / (m : ℝ))) z := fun z ↦ by
        by_cases hz : T z ∈ euclidCube c R
        · rw [show Φ (T z) = _ from indicator_of_mem hz _, indicator_of_mem (hcube_img z hz)]
          simp only [tubeSum]
          gcongr with j _ t ht
          by_cases htz : T z ∈ kakeyaTube (a j t) (v j t) 1
          · rw [indicator_of_mem htz, indicator_of_mem (htube_img j t ht z htz)]; rfl
          · rw [indicator_of_notMem htz]; exact zero_le
        · rw [show Φ (T z) = 0 from indicator_of_notMem hz _]; exact zero_le
      rw [hch]
      have hint_le : ∫⁻ z, Φ (T z) ≤
          ENNReal.ofReal C₃ * ENNReal.ofReal (R' ^ ε) *
            (∏ j : Fin (m + 1), ∑ t ∈ s j, (w j t : ℝ≥0∞)) ^ (1 / (m : ℝ)) := by
        refine (lintegral_mono hΦ_le).trans ?_
        rw [lintegral_indicator (measurableSet_euclidCube _ _)]
        refine (nearCoord_multilinearKakeya hm hε (fun j ↦ sub j (G j)) a' v' w c' hR'_ge1
          hv'_norm hv'_near).trans ?_
        gcongr with j _
        exact Finset.filter_subset _ _
      calc ENNReal.ofReal |T.toLinearEquiv.toLinearMap.det| * ∫⁻ z, Φ (T z)
          ≤ ENNReal.ofReal ((Nat.factorial (m + 1) : ℝ) * B ^ (m + 1)) *
              (ENNReal.ofReal C₃ * ENNReal.ofReal (R' ^ ε) *
                (∏ j : Fin (m + 1), ∑ t ∈ s j, (w j t : ℝ≥0∞)) ^ (1 / (m : ℝ))) := by gcongr
        _ = ENNReal.ofReal ((Nat.factorial (m + 1) : ℝ) * B ^ (m + 1) * C₃ *
              (3 * ((m + 1 : ℕ) : ℝ)) ^ ε) * ENNReal.ofReal (R ^ ε) *
            (∏ j : Fin (m + 1), ∑ t ∈ s j, (w j t : ℝ≥0∞)) ^ (1 / (m : ℝ)) := by
            have hR'_pow : R' ^ ε = (3 * ((m + 1 : ℕ) : ℝ)) ^ ε * R ^ ε :=
              Real.mul_rpow (by positivity) (by linarith)
            rw [hR'_pow, ENNReal.ofReal_mul (by positivity : 0 ≤ (3 * ((m + 1 : ℕ) : ℝ)) ^ ε)]
            simp only [← mul_assoc]
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    · push Not at hall
      obtain ⟨j₀, hj₀⟩ := hall
      have hzero : ∀ x,
          (∏ j : Fin (m + 1), tubeSum (sub j (G j)) (a j) (v j) (w j) 1 x) ^ (1 / (m : ℝ)) = 0 := by
        intro x
        have h0 : tubeSum (sub j₀ (G j₀)) (a j₀) (v j₀) (w j₀) 1 x = 0 := by
          simp [tubeSum, hj₀]
        rw [Finset.prod_eq_zero (Finset.mem_univ j₀) h0]
        exact ENNReal.zero_rpow_of_pos (by positivity)
      simp_rw [hzero]; simp
  calc ∫⁻ x in euclidCube c R,
        (∏ j : Fin (m + 1), tubeSum (s j) (a j) (v j) (w j) 1 x) ^ (1 / (m : ℝ))
      ≤ ∫⁻ x in euclidCube c R,
          ∑ G : Fin (m + 1) → Grid,
            (∏ j : Fin (m + 1), tubeSum (sub j (G j)) (a j) (v j) (w j) 1 x) ^ (1 / (m : ℝ)) :=
        lintegral_mono hprod_split
    _ = ∑ G : Fin (m + 1) → Grid,
          ∫⁻ x in euclidCube c R,
            (∏ j : Fin (m + 1), tubeSum (sub j (G j)) (a j) (v j) (w j) 1 x) ^ (1 / (m : ℝ)) :=
        lintegral_finsetSum _ fun G _ ↦
          (Finset.measurable_prod _ fun j _ ↦
            measurable_tubeSum (sub j (G j)) (a j) (v j) (w j) 1).pow_const _
    _ ≤ ∑ _G : Fin (m + 1) → Grid,
          ENNReal.ofReal ((Nat.factorial (m + 1) : ℝ) * B ^ (m + 1) * C₃ *
              (3 * ((m + 1 : ℕ) : ℝ)) ^ ε) * ENNReal.ofReal (R ^ ε) *
            (∏ j : Fin (m + 1), ∑ t ∈ s j, (w j t : ℝ≥0∞)) ^ (1 / (m : ℝ)) :=
        Finset.sum_le_sum fun G _ ↦ hcell_bound G
    _ = (multilinearKakeyaConst m ν ε : ℝ≥0∞) * ENNReal.ofReal (R ^ ε) *
          (∏ j : Fin (m + 1), ∑ t ∈ s j, (w j t : ℝ≥0∞)) ^ (1 / (m : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, ← mul_assoc]
        congr 2
        have hcard : (Fintype.card (Fin (m + 1) → Grid) : ℝ≥0∞) =
            ENNReal.ofReal (((2 * M + 1 : ℕ) : ℝ) ^ ((m + 1) * (m + 1))) := by
          simp only [Grid, Fintype.card_pi, Fintype.card_fin, Finset.prod_const,
            Finset.card_univ, ← pow_mul]
          rw [← ENNReal.ofReal_natCast, Nat.cast_pow]
        rw [hcard, ← ENNReal.ofReal_mul (by positivity), multilinearKakeyaConst,
          ← ENNReal.ofReal]
        congr 1; ring

/-- Transverse multilinear Kakeya inequality for tubes of arbitrary radius `r > 0` on a cube
of side `R ≥ r`. -/
public theorem multilinearKakeya_radius {m : ℕ} (hm : 1 ≤ m) {ν ε : ℝ} (hν : 0 < ν) (hε : 0 < ε)
    {ι : Type*} (s : Fin (m + 1) → Finset ι)
    (a v : Fin (m + 1) → ι → EuclideanSpace ℝ (Fin (m + 1)))
    (w : Fin (m + 1) → ι → ℝ≥0)
    (c : EuclideanSpace ℝ (Fin (m + 1))) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hv_norm : ∀ j, ∀ t ∈ s j, ‖v j t‖ = 1)
    (htrans : ∀ t : Fin (m + 1) → ι, (∀ j, t j ∈ s j) →
      ν ≤ |Matrix.det (fun i j ↦ v j (t j) i)|) :
    ∫⁻ x in euclidCube c R,
        (∏ j : Fin (m + 1), tubeSum (s j) (a j) (v j) (w j) r x) ^ (1 / (m : ℝ)) ≤
      (multilinearKakeyaConst m ν ε : ℝ≥0∞) * ENNReal.ofReal ((R / r) ^ ε) *
        ENNReal.ofReal (r ^ (m + 1)) *
        (∏ j : Fin (m + 1), ∑ t ∈ s j, (w j t : ℝ≥0∞)) ^ (1 / (m : ℝ)) := by
  let Φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ≥0∞ := fun x ↦
    (euclidCube c R).indicator
      (fun x ↦ (∏ j : Fin (m + 1), tubeSum (s j) (a j) (v j) (w j) r x) ^ (1 / (m : ℝ))) x
  have hΦ_meas : Measurable Φ :=
    ((Finset.measurable_prod _ fun j _ ↦
      measurable_tubeSum (s j) (a j) (v j) (w j) r).pow_const _).indicator
      (measurableSet_euclidCube _ _)
  have hΦ_eq : ∀ y, Φ (r • y) = (euclidCube (r⁻¹ • c) (R / r)).indicator
      (fun y ↦ (∏ j : Fin (m + 1),
        tubeSum (s j) (fun t ↦ r⁻¹ • a j t) (v j) (w j) 1 y) ^ (1 / (m : ℝ))) y := fun y ↦ by
    have hcube_iff : r • y ∈ euclidCube c R ↔ y ∈ euclidCube (r⁻¹ • c) (R / r) := by
      simp only [mem_euclidCube_iff, PiLp.smul_apply, smul_eq_mul]
      refine forall_congr' fun i ↦ and_congr (inv_mul_le_iff₀ hr).symm ?_
      constructor
      · intro h
        have h' := (lt_inv_mul_iff₀ hr).2 h
        linarith [show r⁻¹ * (c i + R) = r⁻¹ * c i + R / r by ring]
      · intro h; have h' : r * y i < r * (r⁻¹ * c i + R / r) := mul_lt_mul_of_pos_left h hr
        have heq : r * (r⁻¹ * c i + R / r) = c i + R := by field_simp
        linarith
    by_cases hy : y ∈ euclidCube (r⁻¹ • c) (R / r)
    · rw [show Φ (r • y) = _ from indicator_of_mem (hcube_iff.2 hy) _, indicator_of_mem hy]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
      congr 1
      have ht_iff : r • y ∈ kakeyaTube (a j t) (v j t) r ↔
          y ∈ kakeyaTube (r⁻¹ • a j t) (v j t) 1 := by
        simpa [mul_one] using smul_mem_kakeyaTube_iff (a j t) (v j t) hr y (r := 1)
      by_cases h : y ∈ kakeyaTube (r⁻¹ • a j t) (v j t) 1
      · rw [indicator_of_mem (ht_iff.2 h), indicator_of_mem h]; rfl
      · rw [indicator_of_notMem (fun hh ↦ h (ht_iff.1 hh)), indicator_of_notMem h]
    · rw [show Φ (r • y) = 0 from indicator_of_notMem (fun hh ↦ hy (hcube_iff.1 hh)) _,
        indicator_of_notMem hy]
  rw [← lintegral_indicator (measurableSet_euclidCube _ _)]
  change ∫⁻ x, Φ x ≤ _
  rw [lintegral_eq_smul_lintegral_comp hr hΦ_meas]
  simp_rw [hΦ_eq]
  rw [lintegral_indicator (measurableSet_euclidCube _ _)]
  have hunit := multilinearKakeya_unit hm hν hε s (fun j t ↦ r⁻¹ • a j t) v w (r⁻¹ • c)
    ((one_le_div hr).2 hrR) hv_norm htrans
  calc ENNReal.ofReal (r ^ (m + 1)) *
        ∫⁻ y in euclidCube (r⁻¹ • c) (R / r),
          (∏ j : Fin (m + 1),
            tubeSum (s j) (fun t ↦ r⁻¹ • a j t) (v j) (w j) 1 y) ^ (1 / (m : ℝ))
      ≤ ENNReal.ofReal (r ^ (m + 1)) *
          ((multilinearKakeyaConst m ν ε : ℝ≥0∞) * ENNReal.ofReal ((R / r) ^ ε) *
            (∏ j : Fin (m + 1), ∑ t ∈ s j, (w j t : ℝ≥0∞)) ^ (1 / (m : ℝ))) := by gcongr
    _ = _ := by ring

end MeasureTheory
