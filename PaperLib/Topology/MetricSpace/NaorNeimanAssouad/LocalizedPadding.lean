module

public import PaperLib.Topology.MetricSpace.BiLipschitzDistortion
public import PaperLib.Topology.MetricSpace.NaorNeimanAssouad.WeightedLocalLemma
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Maximal Separated Nets and Discrete Localized Ball-Cut Padded Partitions

This module constructs maximal `r`-separated covering nets on finite metric spaces and discretizes
the localized `s`-bounded ball-cut random partitions of Naor and Neiman (*Rev. Mat. Iberoam.* **28**
(2012), Lemmas 2.1–2.2) onto finite geometric probability spaces, proving the quantitative padding
bound `P(isBallPadded) ≥ K ^ (-306 * β)` and linearized failure bound `≤ 306 * β * log K`.

## Main declarations

- `Metric.NaorNeiman.exists_maximal_separated_finset`,
  `Metric.NaorNeiman.exists_indexed_separated_net`: maximal `r`-separated covering nets and
  quantitative doubling ball-packing bounds.
- `Metric.NaorNeiman.padBase`, `Metric.NaorNeiman.padRadius`, `Metric.NaorNeiman.padWeight`,
  `Metric.NaorNeiman.padWeight_nonneg_and_sum_eq_one`: discrete candidate radii in `(s / 4, s / 2]`
  and truncated geometric probability weights on `Fin (2 * M)`.
- `Metric.NaorNeiman.ballCutIdx`, `Metric.NaorNeiman.dist_le_of_ballCutIdx_eq`,
  `Metric.NaorNeiman.ballCutIdx_congr_of_dist_le`: first-hit ball-cut cluster index, diameter bound
  `≤ s`, and strict `s`-locality.
- `Metric.NaorNeiman.isBallPadded`, `Metric.NaorNeiman.weightedPiProb_isBallPadded_ge`,
  `Metric.NaorNeiman.weightedPiProb_not_isBallPadded_le`: localized padding event and probability
  bounds.
-/

@[expose] public section

open Set
open scoped BigOperators

namespace Metric.NaorNeiman

section MaximalNet

/-- Every finite metric space admits, for any `r > 0`, a finite subset `N` with pairwise distances
strictly greater than `r` whose closed `r`-balls cover the entire space. -/
theorem exists_maximal_separated_finset {X : Type*} [MetricSpace X] [Finite X] {r : ℝ}
    (hr : 0 < r) :
    ∃ N : Finset X,
      (∀ a ∈ N, ∀ b ∈ N, a ≠ b → r < dist a b) ∧
      ∀ x : X, ∃ c ∈ N, dist x c ≤ r := by
  classical
  cases nonempty_fintype X
  let sepFam : Finset (Finset X) :=
    (Finset.univ : Finset X).powerset.filter fun S ↦ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → r < dist a b
  have hempty : ∅ ∈ sepFam := by simp [sepFam]
  obtain ⟨N, hN_mem, hN_max⟩ := Finset.exists_max_image sepFam Finset.card ⟨∅, hempty⟩
  have hN_sep : ∀ a ∈ N, ∀ b ∈ N, a ≠ b → r < dist a b := (Finset.mem_filter.mp hN_mem).2
  refine ⟨N, hN_sep, fun x ↦ ?_⟩
  by_contra hno
  push Not at hno
  have hxN : x ∉ N := fun hx ↦ by
    have hlt := hno x hx
    simp [hr.not_gt] at hlt
  have hins_mem : insert x N ∈ sepFam := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
    intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with rfl | haN
    · rcases Finset.mem_insert.mp hb with rfl | hbN
      · exact absurd rfl hab
      · exact hno b hbN
    · rcases Finset.mem_insert.mp hb with rfl | hbN
      · rw [dist_comm]
        exact hno a haN
      · exact hN_sep a haN b hbN hab
  have hle := hN_max (insert x N) hins_mem
  rw [Finset.card_insert_of_notMem hxN] at hle
  omega

/-- Indexed enumeration of a maximal `r`-separated net, together with the quantitative doubling
packing bound inside closed balls. -/
theorem exists_indexed_separated_net {X : Type*} [MetricSpace X] [Finite X] {r : ℝ} (hr : 0 < r) :
    ∃ (n : ℕ) (centers : Fin n → X),
      Function.Injective centers ∧
      (∀ i j : Fin n, i ≠ j → r < dist (centers i) (centers j)) ∧
      (∀ x : X, ∃ j : Fin n, dist x (centers j) ≤ r) ∧
      ∀ {K k : ℕ}, IsDoublingWith K X → ∀ (x : X) {R : ℝ}, 0 ≤ R → R ≤ (2 : ℝ) ^ k * r →
        (Finset.univ.filter fun j : Fin n ↦ dist x (centers j) ≤ R).card ≤ K ^ (k + 1) := by
  classical
  obtain ⟨N, hN_sep, hN_cov⟩ := exists_maximal_separated_finset (X := X) hr
  let e : Fin N.card ≃ ↥N := N.equivFin.symm
  let centers : Fin N.card → X := fun j ↦ (e j).1
  have hinj : Function.Injective centers := fun i j hij ↦ e.injective (Subtype.ext hij)
  refine ⟨N.card, centers, hinj, ?_, ?_, ?_⟩
  · intro i j hij
    exact hN_sep _ (e i).2 _ (e j).2 (hinj.ne hij)
  · intro x
    obtain ⟨c, hc, hdist⟩ := hN_cov x
    exact ⟨e.symm ⟨c, hc⟩, by simpa [centers] using hdist⟩
  · intro K k hK x R hR hRr
    let Sidx : Finset (Fin N.card) := Finset.univ.filter fun j ↦ dist x (centers j) ≤ R
    let S : Finset X := Sidx.image centers
    have hcard_eq : S.card = Sidx.card := Finset.card_image_of_injective Sidx hinj
    rw [← hcard_eq]
    refine hK.card_le_pow_of_lt_dist (x := x) hR hr hRr ?_ ?_
    · rintro y hy
      rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
      rw [mem_closedBall, dist_comm]
      exact (Finset.mem_filter.mp hj).2
    · intro a ha b hb hab
      rcases Finset.mem_image.mp ha with ⟨i, -, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨j, -, rfl⟩
      exact hN_sep _ (e i).2 _ (e j).2 hab

end MaximalNet

section DiscreteRadiiAndWeights

/-- Geometric decay base `K ^ (-5 / M)` for the discrete localized ball-cut radii. -/
noncomputable def padBase (K M : ℕ) : ℝ :=
  (K : ℝ) ^ (-(5 : ℝ) / (M : ℝ))

/-- The `2 * M` discrete candidate radii `s / 4 + (m + 1) * s / (8 * M)` in `(s / 4, s / 2]`. -/
noncomputable def padRadius (s : ℝ) (M : ℕ) (m : Fin (2 * M)) : ℝ :=
  s / 4 + ((m.1 : ℝ) + 1) * (s / (8 * (M : ℝ)))

/-- Truncated geometric probability mass on `Fin (2 * M)` with parameter `padBase K M`. -/
noncomputable def padWeight (K M : ℕ) (m : Fin (2 * M)) : ℝ :=
  (1 - padBase K M) * padBase K M ^ m.1 / (1 - padBase K M ^ (2 * M))

lemma one_sub_mul_sum_range_pow (q : ℝ) (N : ℕ) :
    (1 - q) * (∑ m ∈ Finset.range N, q ^ m) = 1 - q ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

lemma padBase_pos {K : ℕ} (hK : 2 ≤ K) (M : ℕ) : 0 < padBase K M := by
  unfold padBase
  have hKpos : (0 : ℝ) < K := by positivity
  exact Real.rpow_pos_of_pos hKpos _

lemma padBase_lt_one {K M : ℕ} (hK : 2 ≤ K) (hM : 1 ≤ M) : padBase K M < 1 := by
  unfold padBase
  have hK1 : (1 : ℝ) < K := by exact_mod_cast (show 1 < K by omega)
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  exact Real.rpow_lt_one_of_one_lt_of_neg hK1 (div_neg_of_neg_of_pos (by norm_num) hMpos)

lemma padBase_pow_M {K M : ℕ} (hK : 2 ≤ K) (hM : 1 ≤ M) :
    padBase K M ^ M = ((K : ℝ) ^ 5)⁻¹ := by
  unfold padBase
  have hKpos : (0 : ℝ) < K := by positivity
  have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hKpos.le]
  have hexp : -(5 : ℝ) / (M : ℝ) * (M : ℝ) = -(5 : ℝ) := by field_simp
  rw [hexp, Real.rpow_neg hKpos.le]
  norm_num

lemma padBase_pow_two_mul_M {K M : ℕ} (hK : 2 ≤ K) (hM : 1 ≤ M) :
    padBase K M ^ (2 * M) = ((K : ℝ) ^ 10)⁻¹ := by
  have hpow : padBase K M ^ (2 * M) = (padBase K M ^ M) ^ 2 := by
    rw [mul_comm, pow_mul]
  rw [hpow, padBase_pow_M hK hM, inv_pow, ← pow_mul]

lemma padBase_inv_le {K M : ℕ} (hK : 2 ≤ K) (hM : 5 ≤ M) :
    (padBase K M)⁻¹ ≤ (K : ℝ) := by
  unfold padBase
  have hKpos : (0 : ℝ) < K := by positivity
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  have hM5 : (5 : ℝ) ≤ M := by exact_mod_cast hM
  rw [← Real.rpow_neg hKpos.le]
  have hneg : -(-(5 : ℝ) / (M : ℝ)) = 5 / (M : ℝ) := by ring
  rw [hneg]
  have hle1 : 5 / (M : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hM5
  simpa using Real.rpow_le_rpow_of_exponent_le hK1 hle1

/-- Every `padWeight K M` is nonnegative and sums to `1` over `Fin (2 * M)`. -/
theorem padWeight_nonneg_and_sum_eq_one {K M : ℕ} (hK : 2 ≤ K) (hM : 1 ≤ M) :
    (∀ m : Fin (2 * M), 0 ≤ padWeight K M m) ∧ ∑ m : Fin (2 * M), padWeight K M m = 1 := by
  have hq0 : 0 < padBase K M := padBase_pos hK M
  have hq1 : padBase K M < 1 := padBase_lt_one hK hM
  have hq2M : padBase K M ^ (2 * M) < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
  have hden : 0 < 1 - padBase K M ^ (2 * M) := sub_pos.mpr hq2M
  refine ⟨fun m ↦ ?_, ?_⟩
  · unfold padWeight
    have hnum : 0 ≤ (1 - padBase K M) * padBase K M ^ m.1 :=
      mul_nonneg (sub_nonneg.mpr hq1.le) (pow_nonneg hq0.le _)
    exact div_nonneg hnum hden.le
  · unfold padWeight
    rw [← Finset.sum_div, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range,
      one_sub_mul_sum_range_pow, div_self hden.ne']

lemma padRadius_gt_quarter {s : ℝ} (hs : 0 < s) {M : ℕ} (hM : 1 ≤ M) (m : Fin (2 * M)) :
    s / 4 < padRadius s M m := by
  unfold padRadius
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hpos : 0 < ((m.1 : ℝ) + 1) * (s / (8 * (M : ℝ))) := by positivity
  linarith

lemma padRadius_le_half {s : ℝ} (hs : 0 < s) {M : ℕ} (hM : 1 ≤ M) (m : Fin (2 * M)) :
    padRadius s M m ≤ s / 2 := by
  unfold padRadius
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hm_le : (m.1 : ℝ) + 1 ≤ 2 * (M : ℝ) := by
    have : m.1 + 1 ≤ 2 * M := m.isLt
    exact_mod_cast this
  have hterm : ((m.1 : ℝ) + 1) * (s / (8 * (M : ℝ))) ≤ 2 * (M : ℝ) * (s / (8 * (M : ℝ))) :=
    mul_le_mul_of_nonneg_right hm_le (by positivity)
  have hsimp : 2 * (M : ℝ) * (s / (8 * (M : ℝ))) = s / 4 := by field_simp; ring
  linarith

lemma padRadius_step_le {s : ℝ} (hs : 0 < s) {M : ℕ} (hM : 1 ≤ M) {m₁ m₂ : Fin (2 * M)}
    (hlt : m₁ < m₂) :
    padRadius s M m₁ + s / (8 * (M : ℝ)) ≤ padRadius s M m₂ := by
  unfold padRadius
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hm : (m₁.1 : ℝ) + 1 ≤ (m₂.1 : ℝ) := by
    have : m₁.1 + 1 ≤ m₂.1 := hlt
    exact_mod_cast this
  have hmul : ((m₁.1 : ℝ) + 2) * (s / (8 * (M : ℝ))) ≤ ((m₂.1 : ℝ) + 1) * (s / (8 * (M : ℝ))) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith

end DiscreteRadiiAndWeights

section BallCutPartition

variable {X : Type*} [MetricSpace X]

/-- Finite set of net center indices whose ball-cut radius covers `x`. -/
noncomputable def hitSet (s : ℝ) (M : ℕ) {n : ℕ} (centers : Fin n → X)
    (rad : Fin n → Fin (2 * M)) (x : X) : Finset (Fin n) :=
  by classical exact Finset.univ.filter fun j : Fin n ↦ dist x (centers j) ≤ padRadius s M (rad j)

@[simp]
lemma mem_hitSet_iff {s : ℝ} {M n : ℕ} {centers : Fin n → X} {rad : Fin n → Fin (2 * M)}
    {x : X} {j : Fin n} :
    j ∈ hitSet s M centers rad x ↔ dist x (centers j) ≤ padRadius s M (rad j) := by
  classical
  unfold hitSet
  simp

lemma hitSet_nonempty {s : ℝ} (hs : 0 < s) {M : ℕ} (hM : 1 ≤ M) {n : ℕ}
    (centers : Fin n → X) (hcov : ∀ x : X, ∃ j : Fin n, dist x (centers j) ≤ s / 4)
    (rad : Fin n → Fin (2 * M)) (x : X) :
    (hitSet s M centers rad x).Nonempty := by
  obtain ⟨j₀, hj₀⟩ := hcov x
  exact ⟨j₀, mem_hitSet_iff.mpr (hj₀.trans (padRadius_gt_quarter hs hM (rad j₀)).le)⟩

/-- First-hit ball-cut cluster index `π(x) ∈ Fin n`: the minimum index `j` such that
`dist x (centers j) ≤ padRadius s M (rad j)`. -/
noncomputable def ballCutIdx {s : ℝ} (hs : 0 < s) {M : ℕ} (hM : 1 ≤ M) {n : ℕ}
    (centers : Fin n → X) (hcov : ∀ x : X, ∃ j : Fin n, dist x (centers j) ≤ s / 4)
    (rad : Fin n → Fin (2 * M)) (x : X) : Fin n :=
  (hitSet s M centers rad x).min' (hitSet_nonempty hs hM centers hcov rad x)

/-- Explicit equational unfolding of `ballCutIdx` in terms of `hitSet`. -/
lemma ballCutIdx_apply {s : ℝ} (hs : 0 < s) {M : ℕ} (hM : 1 ≤ M) {n : ℕ}
    (centers : Fin n → X) (hcov : ∀ x : X, ∃ j : Fin n, dist x (centers j) ≤ s / 4)
    (rad : Fin n → Fin (2 * M)) (x : X) :
    ballCutIdx hs hM centers hcov rad x =
      (hitSet s M centers rad x).min' (hitSet_nonempty hs hM centers hcov rad x) :=
  rfl

lemma dist_center_ballCutIdx_le {s : ℝ} (hs : 0 < s) {M : ℕ} (hM : 1 ≤ M) {n : ℕ}
    (centers : Fin n → X) (hcov : ∀ x : X, ∃ j : Fin n, dist x (centers j) ≤ s / 4)
    (rad : Fin n → Fin (2 * M)) (x : X) :
    dist x (centers (ballCutIdx hs hM centers hcov rad x)) ≤
      padRadius s M (rad (ballCutIdx hs hM centers hcov rad x)) :=
  mem_hitSet_iff.mp (Finset.min'_mem _ _)

/-- Every cluster of `ballCutIdx` has diameter at most `s`. -/
theorem dist_le_of_ballCutIdx_eq {s : ℝ} (hs : 0 < s) {M : ℕ} (hM : 1 ≤ M) {n : ℕ}
    (centers : Fin n → X) (hcov : ∀ x : X, ∃ j : Fin n, dist x (centers j) ≤ s / 4)
    (rad : Fin n → Fin (2 * M)) {x y : X}
    (heq : ballCutIdx hs hM centers hcov rad x = ballCutIdx hs hM centers hcov rad y) :
    dist x y ≤ s := by
  let j := ballCutIdx hs hM centers hcov rad x
  have hx : dist x (centers j) ≤ s / 2 :=
    (dist_center_ballCutIdx_le hs hM centers hcov rad x).trans (padRadius_le_half hs hM _)
  have hy : dist y (centers j) ≤ s / 2 := by
    have h1 := dist_center_ballCutIdx_le hs hM centers hcov rad y
    rw [← heq] at h1
    exact h1.trans (padRadius_le_half hs hM _)
  linarith [dist_triangle_right x y (centers j)]

/-- Strict `s`-locality of `ballCutIdx`: on `closedBall x (β * s)` (`β ≤ 1 / 2`), `ballCutIdx`
depends only on `rad j` for centers within distance `s` of `x`. -/
theorem ballCutIdx_congr_of_dist_le {s β : ℝ} (hs : 0 < s) (hβ : β ≤ 1 / 2) {M : ℕ} (hM : 1 ≤ M)
    {n : ℕ} (centers : Fin n → X) (hcov : ∀ x : X, ∃ j : Fin n, dist x (centers j) ≤ s / 4)
    {rad₁ rad₂ : Fin n → Fin (2 * M)} {x y : X} (hxy : dist x y ≤ β * s)
    (hloc : ∀ j : Fin n, dist x (centers j) ≤ s → rad₁ j = rad₂ j) :
    ballCutIdx hs hM centers hcov rad₁ y = ballCutIdx hs hM centers hcov rad₂ y := by
  have hset : hitSet s M centers rad₁ y = hitSet s M centers rad₂ y := by
    ext j
    simp only [mem_hitSet_iff]
    constructor <;> intro hj
    · have hyj : dist y (centers j) ≤ s / 2 := hj.trans (padRadius_le_half hs hM _)
      have hxj : dist x (centers j) ≤ s := by
        have htri : dist x (centers j) ≤ dist x y + dist y (centers j) := dist_triangle _ _ _
        nlinarith
      rwa [← hloc j hxj]
    · have hyj : dist y (centers j) ≤ s / 2 := hj.trans (padRadius_le_half hs hM _)
      have hxj : dist x (centers j) ≤ s := by
        have htri : dist x (centers j) ≤ dist x y + dist y (centers j) := dist_triangle _ _ _
        nlinarith
      rwa [hloc j hxj]
  unfold ballCutIdx
  simp_rw [hset]

/-- Padding event at `x`: every `y` within distance `β * s` of `x` lies in the same ball-cut
cluster as `x`. -/
def isBallPadded {s : ℝ} (hs : 0 < s) {M : ℕ} (hM : 1 ≤ M) (β : ℝ) {n : ℕ}
    (centers : Fin n → X) (hcov : ∀ x : X, ∃ j : Fin n, dist x (centers j) ≤ s / 4)
    (rad : Fin n → Fin (2 * M)) (x : X) : Prop :=
  ∀ y : X, dist x y ≤ β * s →
    ballCutIdx hs hM centers hcov rad y = ballCutIdx hs hM centers hcov rad x

private lemma one_sub_high_cut_pow_ge {K M c : ℕ} (hK : 2 ≤ K) (hM : 5 ≤ M) (hc : c ≤ K ^ 3) :
    padBase K M ≤ (1 - ((padBase K M)⁻¹ - 1) / ((K : ℝ) ^ 5 - 1)) ^ c := by
  let q := padBase K M
  have hq0 : 0 < q := padBase_pos hK M
  have hq1 : q < 1 := padBase_lt_one hK (by omega)
  have hqinv_le_K : q⁻¹ ≤ (K : ℝ) := padBase_inv_le hK hM
  have hK_real : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK5_ge : (32 : ℝ) ≤ (K : ℝ) ^ 5 := by
    calc (32 : ℝ) = (2 : ℝ) ^ 5 := by norm_num
      _ ≤ (K : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hK_real 5
  have hK5_pos : 0 < (K : ℝ) ^ 5 - 1 := by linarith
  let t : ℝ := (q⁻¹ - 1) / ((K : ℝ) ^ 5 - 1)
  have hqinv_gt1 : 1 < q⁻¹ := one_lt_inv₀ hq0 |>.mpr hq1
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hK5_pos.le
  have ht_lt1 : t < 1 := by
    rw [div_lt_one hK5_pos]
    have hK_lt_K5 : (K : ℝ) < (K : ℝ) ^ 5 := by
      calc (K : ℝ) = (K : ℝ) ^ 1 := (pow_one _).symm
        _ < (K : ℝ) ^ 5 := pow_lt_pow_right₀ (by linarith) (by omega)
    linarith
  have hpow_mono : (1 - t) ^ (K ^ 3) ≤ (1 - t) ^ c :=
    pow_le_pow_of_le_one (by linarith) (by linarith) hc
  suffices hgoal : q ≤ (1 - t) ^ (K ^ 3) from hgoal.trans hpow_mono
  have hbern : 1 - ((K ^ 3 : ℕ) : ℝ) * t ≤ (1 - t) ^ (K ^ 3) := by
    induction (K ^ 3) with
    | zero => simp
    | succ d ih =>
      rw [pow_succ, Nat.cast_add, Nat.cast_one]
      have hmul : (1 - (d : ℝ) * t) * (1 - t) ≤ (1 - t) ^ d * (1 - t) :=
        mul_le_mul_of_nonneg_right ih (by linarith)
      have hexp : (1 - (d : ℝ) * t) * (1 - t) = 1 - ((d : ℝ) + 1) * t + (d : ℝ) * t ^ 2 := by
        ring
      have hdt2 : 0 ≤ (d : ℝ) * t ^ 2 := by positivity
      linarith
  push_cast at hbern
  have hK3_ge : (8 : ℝ) ≤ (K : ℝ) ^ 3 := by
    calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
      _ ≤ (K : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hK_real 3
  have hK2_ge : (4 : ℝ) ≤ (K : ℝ) ^ 2 := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (K : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hK_real 2
  by_cases hq2 : q⁻¹ ≤ 2
  · have hq_ge_half : (1 : ℝ) / 2 ≤ q := by
      have h1 : (2 : ℝ)⁻¹ ≤ (q⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr hq0) hq2
      simpa using h1
    have hnum_le : q⁻¹ - 1 ≤ 2 * (1 - q) := by
      have hmul : q * (q⁻¹ - 1) = 1 - q := by field_simp
      nlinarith
    have hK5_ge_2K3 : 2 * (K : ℝ) ^ 3 ≤ (K : ℝ) ^ 5 - 1 := by
      nlinarith [show (K : ℝ) ^ 5 = (K : ℝ) ^ 3 * (K : ℝ) ^ 2 by ring]
    have ht_le : (K : ℝ) ^ 3 * t ≤ 1 - q := by
      dsimp [t]
      rw [mul_div_assoc', div_le_iff₀ hK5_pos]
      calc (K : ℝ) ^ 3 * (q⁻¹ - 1)
          ≤ (K : ℝ) ^ 3 * (2 * (1 - q)) := mul_le_mul_of_nonneg_left hnum_le (by positivity)
        _ = (1 - q) * (2 * (K : ℝ) ^ 3) := by ring
        _ ≤ (1 - q) * ((K : ℝ) ^ 5 - 1) := mul_le_mul_of_nonneg_left hK5_ge_2K3 (by linarith)
    linarith
  · push Not at hq2
    have hq_lt_half : q < 1 / 2 := by
      have h1 : (q⁻¹)⁻¹ < (2 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) hq2
      simpa using h1
    have ht_le_half : (K : ℝ) ^ 3 * t ≤ 1 / 2 := by
      dsimp [t]
      rw [mul_div_assoc', div_le_iff₀ hK5_pos]
      have h1 : (K : ℝ) ^ 3 * (q⁻¹ - 1) ≤ (K : ℝ) ^ 3 * ((K : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h2 : 2 * ((K : ℝ) ^ 3 * ((K : ℝ) - 1)) ≤ (K : ℝ) ^ 5 - 1 := by
        nlinarith [show (K : ℝ) ^ 5 = (K : ℝ) ^ 3 * (K : ℝ) ^ 2 by ring]
      linarith
    linarith

/-- **Discrete Localized Padding Theorem** (discretized Naor–Neiman Lemma 2.2):
for `2 ≤ K`, `0 < s`, `0 < β ≤ 1 / 90`, `M = ⌊1 / (17 * β)⌋₊`, and any `(s / 4)`-covering net
`centers : Fin n → X` satisfying the `K ^ 3` ball-packing bound at radius `s`, the product
probability under `padWeight K M` that `isBallPadded` holds at `x` is at least
`(K : ℝ) ^ (-306 * β)`. -/
theorem weightedPiProb_isBallPadded_ge {K : ℕ} (hK : 2 ≤ K) {s β : ℝ} (hs : 0 < s)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 90) {n : ℕ} (centers : Fin n → X)
    (hcov : ∀ z : X, ∃ j : Fin n, dist z (centers j) ≤ s / 4)
    (hpack : ∀ z : X, (Finset.univ.filter fun j : Fin n ↦ dist z (centers j) ≤ s).card ≤ K ^ 3)
    (x : X) :
    let M := Nat.floor (1 / (17 * β))
    have hM1 : 1 ≤ M := by
      have : (5 : ℝ) ≤ 1 / (17 * β) := by rw [le_div_iff₀ (by positivity)]; linarith
      exact le_trans (by decide : 1 ≤ 5) (Nat.le_floor this)
    (K : ℝ) ^ (-306 * β) ≤
      weightedPiProb (fun _ : Fin n ↦ padWeight K M)
        (fun rad ↦ isBallPadded hs hM1 β centers hcov rad x) := by
  classical
  intro M hM1
  have h5_le_div : (5 : ℝ) ≤ 1 / (17 * β) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hM5 : 5 ≤ M := Nat.le_floor h5_le_div
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hM_le : (M : ℝ) ≤ 1 / (17 * β) := Nat.floor_le (by positivity)
  have hβs_le : β * s ≤ s / 90 := by nlinarith
  have hstep_gt : 2 * β * s < s / (8 * (M : ℝ)) := by
    have h17 : 17 * β * (M : ℝ) ≤ 1 := (le_div_iff₀' (by positivity)).mp hM_le
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  let w : ∀ _ : Fin n, Fin (2 * M) → ℝ := fun _ ↦ padWeight K M
  have hw : IsProbWeight w := by
    obtain ⟨h1, h2⟩ := padWeight_nonneg_and_sum_eq_one hK hM1
    exact ⟨fun _ ↦ h1, fun _ ↦ h2⟩
  let q : ℝ := padBase K M
  have hq0 : 0 < q := padBase_pos hK M
  have hq1 : q < 1 := padBase_lt_one hK hM1
  let captures : Fin n → Fin (2 * M) → Prop := fun j m ↦
    ∀ y : X, dist x y ≤ β * s → dist y (centers j) ≤ padRadius s M m
  let misses : Fin n → Fin (2 * M) → Prop := fun j m ↦
    ∀ y : X, dist x y ≤ β * s → padRadius s M m < dist y (centers j)
  let cuts : Fin n → Fin (2 * M) → Prop := fun j m ↦ ¬ captures j m ∧ ¬ misses j m
  have hcap_not_miss : ∀ j m, captures j m → ¬ misses j m := fun j m hcap hmiss ↦ by
    have h1 := hcap x (by rw [dist_self]; positivity)
    have h2 := hmiss x (by rw [dist_self]; positivity)
    linarith
  have hcut_bounds : ∀ j m, cuts j m →
      dist x (centers j) - β * s ≤ padRadius s M m ∧
        padRadius s M m < dist x (centers j) + β * s := by
    intro j m ⟨hncap, hnmiss⟩
    dsimp only [captures, misses] at hncap hnmiss
    push Not at hncap hnmiss
    obtain ⟨y₁, hy₁_bx, hy₁_gt⟩ := hncap
    obtain ⟨y₂, hy₂_bx, hy₂_le⟩ := hnmiss
    refine ⟨?_, ?_⟩
    · linarith [dist_triangle x y₂ (centers j)]
    · linarith [dist_triangle y₁ x (centers j), dist_comm y₁ x]
  have hcut_subsingleton : ∀ j m₁ m₂, cuts j m₁ → cuts j m₂ → m₁ = m₂ := by
    intro j m₁ m₂ hc₁ hc₂
    obtain ⟨hlo₁, hhi₁⟩ := hcut_bounds j m₁ hc₁
    obtain ⟨hlo₂, hhi₂⟩ := hcut_bounds j m₂ hc₂
    rcases lt_trichotomy m₁ m₂ with hlt | heq | hgt
    · have hst := padRadius_step_le hs hM1 hlt
      linarith
    · exact heq
    · have hst := padRadius_step_le hs hM1 hgt
      linarith
  let J_touch : Finset (Fin n) := Finset.univ.filter fun j ↦ dist x (centers j) ≤ s
  have hout_miss : ∀ j ∉ J_touch, ∀ m, misses j m := by
    intro j hj m y hy
    have hgt : s < dist x (centers j) := by simpa [J_touch] using hj
    have hrad : padRadius s M m ≤ s / 2 := padRadius_le_half hs hM1 m
    have htri : dist x (centers j) ≤ dist x y + dist y (centers j) := dist_triangle _ _ _
    linarith
  let J_high : Finset (Fin n) :=
    J_touch.filter fun j ↦ 3 * s / 8 < dist x (centers j) + β * s
  let J_low : Finset (Fin n) :=
    J_touch.filter fun j ↦ dist x (centers j) + β * s ≤ 3 * s / 8
  have hdisj_hl : Disjoint J_high J_low := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    have h1 := (Finset.mem_filter.mp hj1).2
    have h2 := (Finset.mem_filter.mp hj2).2
    linarith
  obtain ⟨j₀, hj₀_dist⟩ := hcov x
  have hj₀_cap : ∀ m, captures j₀ m := by
    intro m y hy
    have hr0 : padRadius s M ⟨0, by omega⟩ ≤ padRadius s M m := by
      rcases Nat.eq_zero_or_pos m.1 with hm0 | hmpos
      · have hmeq : m = ⟨0, by omega⟩ := Fin.ext hm0
        rw [hmeq]
      · have hst := padRadius_step_le hs hM1 (m₁ := ⟨0, by omega⟩) (m₂ := m)
          (Fin.mk_lt_mk.mpr hmpos)
        have hstep_pos : 0 < s / (8 * (M : ℝ)) := by positivity
        linarith
    have hgt0 : s / 4 + β * s < padRadius s M ⟨0, by omega⟩ := by
      unfold padRadius
      simp only [Nat.cast_zero, zero_add, one_mul]
      have hβs_pos : 0 < β * s := mul_pos hβ0 hs
      linarith
    have htri : dist y (centers j₀) ≤ dist y x + dist x (centers j₀) := dist_triangle _ _ _
    have hsym : dist y x = dist x y := dist_comm y x
    linarith
  have hj₀_low : j₀ ∈ J_low := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, by linarith⟩, ?_⟩
    linarith
  let G₁ : (Fin n → Fin (2 * M)) → Prop := fun rad ↦ ∀ j ∈ J_high, ¬ cuts j (rad j)
  let firstLowGood : Finset (Fin n) → (Fin n → Fin (2 * M)) → Prop := fun S rad ↦
    ∃ j ∈ S, captures j (rad j) ∧ ∀ i ∈ S, i < j → misses i (rad i)
  have himp_pad : ∀ rad, G₁ rad ∧ firstLowGood J_low rad →
      isBallPadded hs hM1 β centers hcov rad x := by
    intro rad ⟨hG₁, j₁, hj₁_low, hj₁_cap, hj₁_prev⟩
    have hnmiss_ne : (Finset.univ.filter fun j : Fin n ↦ ¬ misses j (rad j)).Nonempty :=
      ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, hcap_not_miss j₁ (rad j₁) hj₁_cap⟩⟩
    let jstar := (Finset.univ.filter fun j : Fin n ↦ ¬ misses j (rad j)).min' hnmiss_ne
    have hjstar_nmiss : ¬ misses jstar (rad jstar) :=
      (Finset.mem_filter.mp (Finset.min'_mem _ hnmiss_ne)).2
    have hjstar_prev : ∀ i < jstar, misses i (rad i) := by
      intro i hi
      by_contra hni
      have hmem : i ∈ Finset.univ.filter fun j : Fin n ↦ ¬ misses j (rad j) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hni⟩
      exact not_le_of_gt hi (Finset.min'_le _ i hmem)
    have hjstar_touch : jstar ∈ J_touch := by
      by_contra hnt
      exact hjstar_nmiss (hout_miss jstar hnt (rad jstar))
    have hjstar_cap : captures jstar (rad jstar) := by
      by_cases hhi : 3 * s / 8 < dist x (centers jstar) + β * s
      · have hmem_hi : jstar ∈ J_high := Finset.mem_filter.mpr ⟨hjstar_touch, hhi⟩
        have hncut := hG₁ jstar hmem_hi
        by_contra hncap
        exact hncut ⟨hncap, hjstar_nmiss⟩
      · push Not at hhi
        have hmem_lo : jstar ∈ J_low := Finset.mem_filter.mpr ⟨hjstar_touch, hhi⟩
        have hjstar_le_j₁ : jstar ≤ j₁ :=
          Finset.min'_le _ j₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ j₁,
            hcap_not_miss j₁ (rad j₁) hj₁_cap⟩)
        rcases lt_or_eq_of_le hjstar_le_j₁ with hlt | rfl
        · exact absurd (hj₁_prev jstar hmem_lo hlt) hjstar_nmiss
        · exact hj₁_cap
    have hidx_eq : ∀ y : X, dist x y ≤ β * s →
        ballCutIdx hs hM1 centers hcov rad y = jstar := by
      intro y hy
      apply le_antisymm
      · exact Finset.min'_le _ jstar (mem_hitSet_iff.mpr (hjstar_cap y hy))
      · refine Finset.le_min' _ _ _ fun i hi ↦ ?_
        by_contra hlt
        push Not at hlt
        have hmiss := hjstar_prev i hlt y hy
        have hle := mem_hitSet_iff.mp hi
        linarith
    intro y hy
    rw [hidx_eq y hy, hidx_eq x (by rw [dist_self]; positivity)]
  have hG₁_prob : q ≤ weightedPiProb w G₁ := by
    let t : ℝ := (q⁻¹ - 1) / ((K : ℝ) ^ 5 - 1)
    have hsingle_hi : ∀ j ∈ J_high, 1 - t ≤ weightedPiProb w (fun rad ↦ ¬ cuts j (rad j)) := by
      intro j hj
      have hc1 : weightedPiProb w (fun rad ↦ ¬ cuts j (rad j)) =
          weightedPiProb w (fun rad ↦ ¬ cuts j (rad j) ∧ True) :=
        weightedPiProb_congr fun _ ↦ by simp
      have hc2 : weightedPiProb w (fun rad ↦ cuts j (rad j) ∧ True) =
          weightedPiProb w (fun rad ↦ cuts j (rad j)) :=
        weightedPiProb_congr fun _ ↦ by simp
      rw [hc1, weightedPiProb_not_and, weightedPiProb_true hw, hc2,
        weightedPiProb_coord hw j (cuts j)]
      by_cases hex : ∃ m, cuts j m
      · obtain ⟨mstar, hmstar⟩ := hex
        have hsum_eq : (∑ m : Fin (2 * M), if cuts j m then padWeight K M m else 0) =
            padWeight K M mstar := by
          rw [Finset.sum_eq_single mstar]
          · simp [hmstar]
          · intro m _ hne
            have hnc : ¬ cuts j m := fun hc ↦ hne (hcut_subsingleton j m mstar hc hmstar)
            simp [hnc]
          · simp
        rw [hsum_eq]
        have hmstar_ge : M - 1 ≤ mstar.1 := by
          have hhi := (Finset.mem_filter.mp hj).2
          have hlo := (hcut_bounds j mstar hmstar).1
          have hrm2 : padRadius s M ⟨M - 2, by omega⟩ = 3 * s / 8 - s / (8 * (M : ℝ)) := by
            unfold padRadius
            have hcast : ((M - 2 : ℕ) : ℝ) + 1 = (M : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega)]
              push_cast
              ring
            rw [hcast]
            field_simp
            ring
          have hgt_m2 : padRadius s M ⟨M - 2, by omega⟩ < padRadius s M mstar := by linarith
          by_contra hlt_m
          have hle_m2 : mstar ≤ ⟨M - 2, by omega⟩ := by
            change mstar.1 ≤ M - 2
            omega
          rcases lt_or_eq_of_le hle_m2 with hlt' | heq'
          · have hst := padRadius_step_le hs hM1 hlt'
            have hpos_step : 0 < s / (8 * (M : ℝ)) := by positivity
            linarith
          · rw [heq'] at hgt_m2
            exact lt_irrefl _ hgt_m2
        have hw_le_t : padWeight K M mstar ≤ t := by
          unfold padWeight
          change (1 - q) * q ^ mstar.1 / (1 - q ^ (2 * M)) ≤ (q⁻¹ - 1) / ((K : ℝ) ^ 5 - 1)
          have hpow_le : q ^ mstar.1 ≤ q ^ (M - 1) := pow_le_pow_of_le_one hq0.le hq1.le hmstar_ge
          have hqM : q ^ M = ((K : ℝ) ^ 5)⁻¹ := padBase_pow_M hK hM1
          have hq2M : q ^ (2 * M) = ((K : ℝ) ^ 10)⁻¹ := padBase_pow_two_mul_M hK hM1
          have hK_real : (2 : ℝ) ≤ K := by exact_mod_cast hK
          have hK5_gt1 : 1 < (K : ℝ) ^ 5 := one_lt_pow₀ (by linarith) (by norm_num)
          have hK10_gt1 : 1 < (K : ℝ) ^ 10 := one_lt_pow₀ (by linarith) (by norm_num)
          have h1mq2M_pos : 0 < 1 - q ^ (2 * M) := by
            rw [hq2M]
            exact sub_pos.mpr (inv_lt_one_of_one_lt₀ hK10_gt1)
          have hqm1 : (1 - q) * q ^ (M - 1) = (q⁻¹ - 1) * ((K : ℝ) ^ 5)⁻¹ := by
            have h1 : q ^ M = q * q ^ (M - 1) := by
              conv_lhs => rw [← Nat.sub_add_cancel hM1, pow_succ']
            rw [hqM] at h1
            field_simp at h1 ⊢
            linarith
          calc (1 - q) * q ^ mstar.1 / (1 - q ^ (2 * M))
              ≤ (1 - q) * q ^ (M - 1) / (1 - q ^ (2 * M)) :=
                div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hpow_le (by linarith)) h1mq2M_pos.le
            _ = (q⁻¹ - 1) * ((K : ℝ) ^ 5)⁻¹ / (1 - ((K : ℝ) ^ 10)⁻¹) := by rw [hqm1, hq2M]
            _ ≤ (q⁻¹ - 1) / ((K : ℝ) ^ 5 - 1) := by
                have hqinv1 : 0 ≤ q⁻¹ - 1 := sub_nonneg.mpr (one_le_inv₀ hq0 |>.mpr hq1.le)
                have hden_eq : ((K : ℝ) ^ 5)⁻¹ / (1 - ((K : ℝ) ^ 10)⁻¹) =
                    (K : ℝ) ^ 5 / ((K : ℝ) ^ 10 - 1) := by
                  have hK5_ne : (K : ℝ) ^ 5 ≠ 0 := by positivity
                  have hK10_ne : (K : ℝ) ^ 10 ≠ 0 := by positivity
                  have hsub10 : (K : ℝ) ^ 10 - 1 ≠ 0 := (sub_pos.mpr hK10_gt1).ne'
                  field_simp
                rw [mul_div_assoc, hden_eq, div_eq_mul_one_div (q⁻¹ - 1)]
                refine mul_le_mul_of_nonneg_left ?_ hqinv1
                rw [div_le_div_iff₀ (sub_pos.mpr hK10_gt1) (sub_pos.mpr hK5_gt1)]
                nlinarith [show (K : ℝ) ^ 10 = ((K : ℝ) ^ 5) ^ 2 by ring]
        linarith
      · push Not at hex
        have h0 : (∑ m : Fin (2 * M), if cuts j m then padWeight K M m else 0) = 0 := by
          refine Finset.sum_eq_zero fun m _ ↦ ?_
          simp [hex m]
        rw [h0]
        have hqinv1 : 0 ≤ q⁻¹ - 1 := sub_nonneg.mpr (one_le_inv₀ hq0 |>.mpr hq1.le)
        have hK_real : (2 : ℝ) ≤ K := by exact_mod_cast hK
        have hK5_gt1 : 0 < (K : ℝ) ^ 5 - 1 :=
          sub_pos.mpr (one_lt_pow₀ (by linarith) (by norm_num))
        have ht0 : 0 ≤ t := div_nonneg hqinv1 hK5_gt1.le
        linarith
    have hprod_hi : ∀ S : Finset (Fin n), S ⊆ J_high →
        (1 - t) ^ S.card ≤ weightedPiProb w (fun rad ↦ ∀ j ∈ S, ¬ cuts j (rad j)) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro _
        rw [Finset.card_empty, pow_zero,
          weightedPiProb_congr (Q := fun _ ↦ True) fun _ ↦ by simp, weightedPiProb_true hw]
      | @insert j S' hj ih =>
        intro hsub
        have hj_hi : j ∈ J_high := hsub (Finset.mem_insert_self j S')
        have hS'_hi : S' ⊆ J_high := (Finset.subset_insert j S').trans hsub
        have hcongr : weightedPiProb w (fun rad ↦ ∀ i ∈ insert j S', ¬ cuts i (rad i)) =
            weightedPiProb w (fun rad ↦ ¬ cuts j (rad j) ∧ ∀ i ∈ S', ¬ cuts i (rad i)) :=
          weightedPiProb_congr fun rad ↦ Finset.forall_mem_insert j S' (fun i ↦ ¬ cuts i (rad i))
        have hindep := weightedPiProb_and_eq_mul_of_disjoint_support hw ({j} : Finset (Fin n))
          (fun rad ↦ ¬ cuts j (rad j)) (fun rad ↦ ∀ i ∈ S', ¬ cuts i (rad i))
          (fun f g hfg ↦ by rw [hfg j (Finset.mem_singleton_self j)])
          (fun f g hfg ↦ forall₂_congr fun i hi ↦ by
            rw [hfg i (Finset.notMem_singleton.mpr (fun h ↦ hj (h ▸ hi)))])
        rw [hcongr, hindep, Finset.card_insert_of_notMem hj, pow_succ']
        have h1mt_nonneg : 0 ≤ 1 - t := by
          have hK_real : (2 : ℝ) ≤ K := by exact_mod_cast hK
          have hK5_pos : 0 < (K : ℝ) ^ 5 - 1 :=
            sub_pos.mpr (one_lt_pow₀ (by linarith) (by norm_num))
          have hqinv_le_K : q⁻¹ ≤ (K : ℝ) := padBase_inv_le hK hM5
          have hK_le_K5 : (K : ℝ) ≤ (K : ℝ) ^ 5 := by
            calc (K : ℝ) = (K : ℝ) ^ 1 := (pow_one _).symm
              _ ≤ (K : ℝ) ^ 5 := pow_le_pow_right₀ (by linarith) (by omega)
          have ht_le1 : t ≤ 1 := (div_le_one hK5_pos).mpr (by linarith)
          linarith
        exact mul_le_mul (hsingle_hi j hj_hi) (ih hS'_hi)
          (pow_nonneg h1mt_nonneg _) (weightedPiProb_nonneg hw _)
    have hcard_hi : J_high.card ≤ K ^ 3 :=
      (Finset.card_filter_le _ _).trans (hpack x)
    exact (one_sub_high_cut_pow_ge hK hM5 hcard_hi).trans (hprod_hi J_high Finset.Subset.rfl)
  have hlow_ratio : ∀ j ∈ J_low,
      weightedPiProb w (fun rad ↦ cuts j (rad j)) ≤
        2 * (q⁻¹ - 1) * weightedPiProb w (fun rad ↦ captures j (rad j)) := by
    intro j hj
    rw [weightedPiProb_coord hw j (cuts j), weightedPiProb_coord hw j (captures j)]
    have hqinv1 : 0 ≤ q⁻¹ - 1 := sub_nonneg.mpr (one_le_inv₀ hq0 |>.mpr hq1.le)
    by_cases hex : ∃ m, cuts j m
    · obtain ⟨mstar, hmstar⟩ := hex
      have hsum_cut : (∑ m : Fin (2 * M), if cuts j m then padWeight K M m else 0) =
          padWeight K M mstar := by
        rw [Finset.sum_eq_single mstar]
        · simp [hmstar]
        · intro m _ hne
          have hnc : ¬ cuts j m := fun hc ↦ hne (hcut_subsingleton j m mstar hc hmstar)
          simp [hnc]
        · simp
      rw [hsum_cut]
      have hmstar_le : mstar.1 ≤ M - 2 := by
        have hlo_j := (Finset.mem_filter.mp hj).2
        have hhi_m := (hcut_bounds j mstar hmstar).2
        have hrm1 : padRadius s M ⟨M - 1, by omega⟩ = 3 * s / 8 := by
          unfold padRadius
          have hcast : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by
            rw [Nat.cast_sub hM1]
            push_cast
            ring
          rw [hcast]
          field_simp
          ring
        have hlt_rm1 : padRadius s M mstar < padRadius s M ⟨M - 1, by omega⟩ := by linarith
        by_contra hge
        have hle_f : (⟨M - 1, by omega⟩ : Fin (2 * M)) ≤ mstar := by
          change M - 1 ≤ mstar.1
          omega
        rcases lt_or_eq_of_le hle_f with hlt' | heq'
        · have hst := padRadius_step_le hs hM1 hlt'
          have hpos_step : 0 < s / (8 * (M : ℝ)) := by positivity
          linarith
        · rw [heq'] at hlt_rm1
          exact lt_irrefl _ hlt_rm1
      have hcap_ge : ∀ m : Fin (2 * M), mstar < m → captures j m := by
        intro m hlt y hy
        have hlo_cut := (hcut_bounds j mstar hmstar).1
        have hst := padRadius_step_le hs hM1 hlt
        have htri : dist y (centers j) ≤ dist y x + dist x (centers j) := dist_triangle _ _ _
        have hsym : dist y x = dist x y := dist_comm y x
        linarith
      let tailFin : Finset (Fin (2 * M)) := Finset.univ.filter fun m ↦ mstar < m
      have htail_le : (∑ m ∈ tailFin, padWeight K M m) ≤
          ∑ m : Fin (2 * M), if captures j m then padWeight K M m else 0 := by
        have hpw_nn := (padWeight_nonneg_and_sum_eq_one hK hM1).1
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun m _ ↦ ?_
        by_cases hlt : mstar < m
        · simp [hlt, hcap_ge m hlt]
        · simp only [hlt, ↓reduceIte]
          split_ifs
          · exact hpw_nn m
          · exact le_rfl
      have htail_val : padWeight K M mstar ≤
          2 * (q⁻¹ - 1) * ∑ m ∈ tailFin, padWeight K M m := by
        unfold padWeight
        change (1 - q) * q ^ mstar.1 / (1 - q ^ (2 * M)) ≤
          2 * (q⁻¹ - 1) * ∑ m ∈ tailFin, (1 - q) * q ^ m.1 / (1 - q ^ (2 * M))
        rw [← Finset.sum_div, ← Finset.mul_sum]
        have hlen : 2 * M - (mstar.1 + 1) ≥ M := by omega
        have htail_eq : (∑ m ∈ tailFin, q ^ m.1) =
            q ^ (mstar.1 + 1) * ∑ k ∈ Finset.range (2 * M - (mstar.1 + 1)), q ^ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun m _ ↦ m.1 - (mstar.1 + 1)) ?_ ?_ ?_ ?_
          · intro m hm
            have hlt : mstar.1 < m.1 := (Finset.mem_filter.mp hm).2
            have hhi := m.isLt
            exact Finset.mem_range.mpr (by omega)
          · intro m₁ hm₁ m₂ hm₂ heq
            have h1 : mstar.1 < m₁.1 := (Finset.mem_filter.mp hm₁).2
            have h2 : mstar.1 < m₂.1 := (Finset.mem_filter.mp hm₂).2
            exact Fin.ext (by omega)
          · intro k hk
            have hk_lt := Finset.mem_range.mp hk
            refine ⟨⟨mstar.1 + 1 + k, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr (by omega)⟩, ?_⟩
            dsimp only
            omega
          · intro m hm
            have h1 : mstar.1 < m.1 := (Finset.mem_filter.mp hm).2
            rw [← pow_add, show mstar.1 + 1 + (m.1 - (mstar.1 + 1)) = m.1 by omega]
        rw [htail_eq, ← mul_assoc (1 - q), mul_comm (1 - q) (q ^ (mstar.1 + 1)),
          mul_assoc (q ^ (mstar.1 + 1)), one_sub_mul_sum_range_pow]
        have hpow_le_qM : q ^ (2 * M - (mstar.1 + 1)) ≤ q ^ M :=
          pow_le_pow_of_le_one hq0.le hq1.le hlen
        have hqM_le_half : q ^ M ≤ 1 / 2 := by
          rw [padBase_pow_M hK hM1]
          have hK_real : (2 : ℝ) ≤ K := by exact_mod_cast hK
          have hK5 : (32 : ℝ) ≤ (K : ℝ) ^ 5 := by
            calc (32 : ℝ) = (2 : ℝ) ^ 5 := by norm_num
              _ ≤ (K : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hK_real 5
          rw [inv_le_comm₀ (by positivity) (by norm_num)]
          linarith
        have h1m_ge_half : 1 / 2 ≤ 1 - q ^ (2 * M - (mstar.1 + 1)) := by linarith
        have hden_pos : 0 < 1 - q ^ (2 * M) :=
          sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega))
        rw [mul_div_assoc', le_div_iff₀ hden_pos, div_mul_eq_mul_div,
          div_le_iff₀ hden_pos]
        have hqm_eq : 2 * (q⁻¹ - 1) * (q ^ (mstar.1 + 1) * (1 / 2)) =
            (1 - q) * q ^ mstar.1 := by
          rw [pow_succ]
          field_simp
        have hge : (1 - q) * q ^ mstar.1 ≤
            2 * (q⁻¹ - 1) * (q ^ (mstar.1 + 1) * (1 - q ^ (2 * M - (mstar.1 + 1)))) := by
          rw [← hqm_eq]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h1m_ge_half (by positivity)) (by positivity)
        exact mul_le_mul_of_nonneg_right hge hden_pos.le
      exact htail_val.trans (mul_le_mul_of_nonneg_left htail_le (by positivity))
    · push Not at hex
      have h0 : (∑ m : Fin (2 * M), if cuts j m then padWeight K M m else 0) = 0 := by
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        simp [hex m]
      rw [h0]
      have hpw_nn := (padWeight_nonneg_and_sum_eq_one hK hM1).1
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ ↦ by
        split_ifs
        · exact hpw_nn m
        · exact le_rfl)
  have hG₂_prob : q ^ 2 ≤ weightedPiProb w (firstLowGood J_low) := by
    have hind : ∀ k : ℕ, ∀ S : Finset (Fin n), S.card ≤ k → S ⊆ J_low → j₀ ∈ S →
        q ^ 2 ≤ weightedPiProb w (firstLowGood S) := by
      intro k
      induction k with
      | zero =>
        intro S hScard _ hj₀S
        have hS0 := Finset.card_eq_zero.mp (Nat.le_zero.mp hScard)
        subst hS0
        simp at hj₀S
      | succ k ih =>
        intro S hScard hS_low hj₀S
        let b := S.min' ⟨j₀, hj₀S⟩
        have hbS : b ∈ S := Finset.min'_mem S ⟨j₀, hj₀S⟩
        let S' := S.erase b
        have hb_lt : ∀ i ∈ S', b < i := by
          intro i hi
          obtain ⟨hne, hiS⟩ := Finset.mem_erase.mp hi
          exact lt_of_le_of_ne (Finset.min'_le S i hiS) hne.symm
        have hiff : ∀ rad, firstLowGood S rad ↔
            captures b (rad b) ∨ (misses b (rad b) ∧ firstLowGood S' rad) := by
          intro rad
          constructor
          · rintro ⟨j, hjS, hj_cap, hj_prev⟩
            by_cases hjb : j = b
            · subst hjb
              exact Or.inl hj_cap
            · refine Or.inr ⟨hj_prev b hbS (hb_lt j (Finset.mem_erase.mpr ⟨hjb, hjS⟩)),
                ⟨j, Finset.mem_erase.mpr ⟨hjb, hjS⟩, hj_cap, fun i hi hlt ↦
                  hj_prev i (Finset.erase_subset b S hi) hlt⟩⟩
          · rintro (hb_cap | ⟨hb_miss, j, hjS', hj_cap, hj_prev⟩)
            · refine ⟨b, hbS, hb_cap, fun i hiS hlt ↦ ?_⟩
              exact absurd (Finset.min'_le S i hiS) (not_le_of_gt hlt)
            · refine ⟨j, Finset.erase_subset b S hjS', hj_cap, fun i hiS hlt ↦ ?_⟩
              by_cases hib : i = b
              · subst hib
                exact hb_miss
              · exact hj_prev i (Finset.mem_erase.mpr ⟨hib, hiS⟩) hlt
        have hsum_split : weightedPiProb w (firstLowGood S) =
            weightedPiProb w (fun rad ↦ captures b (rad b)) +
              weightedPiProb w (fun rad ↦ misses b (rad b)) *
                weightedPiProb w (firstLowGood S') := by
          let E : Fin 2 → (Fin n → Fin (2 * M)) → Prop :=
            ![fun rad ↦ captures b (rad b), fun rad ↦ misses b (rad b) ∧ firstLowGood S' rad]
          have hcongr : weightedPiProb w (firstLowGood S) =
              weightedPiProb w (fun rad ↦ ∃ idx ∈ (Finset.univ : Finset (Fin 2)), E idx rad) := by
            refine weightedPiProb_congr fun rad ↦ ?_
            rw [hiff rad]
            simp [Fin.exists_fin_two, E]
          have hdisj_E : ∀ rad, ∀ i ∈ (Finset.univ : Finset (Fin 2)),
              ∀ j ∈ (Finset.univ : Finset (Fin 2)), i ≠ j → E i rad → ¬ E j rad := by
            intro rad i _ j _ hne
            fin_cases i <;> fin_cases j
            · exact absurd rfl hne
            · intro hc ⟨hm, _⟩
              exact hcap_not_miss b (rad b) hc hm
            · intro ⟨hm, _⟩ hc
              exact hcap_not_miss b (rad b) hc hm
            · exact absurd rfl hne
          rw [hcongr, weightedPiProb_exists_mem_eq_sum_of_disjoint w _ E hdisj_E,
            Fin.sum_univ_two]
          dsimp [E]
          congr 1
          exact weightedPiProb_and_eq_mul_of_disjoint_support hw ({b} : Finset (Fin n))
            (fun rad ↦ misses b (rad b)) (firstLowGood S')
            (fun f g hfg ↦ by rw [hfg b (Finset.mem_singleton_self b)])
            (fun f g hfg ↦ exists_congr fun j ↦ and_congr_right fun hjS' ↦ by
              have hjb : j ≠ b := (Finset.mem_erase.mp hjS').1
              rw [hfg j (Finset.notMem_singleton.mpr hjb)]
              exact and_congr_right fun _ ↦ forall₂_congr fun i hiS' ↦ imp_congr_right fun _ ↦ by
                have hib : i ≠ b := (Finset.mem_erase.mp hiS').1
                rw [hfg i (Finset.notMem_singleton.mpr hib)])
        rw [hsum_split]
        by_cases hbj₀ : b = j₀
        · rw [hbj₀]
          have hcap1 : weightedPiProb w (fun rad ↦ captures j₀ (rad j₀)) = 1 := by
            rw [weightedPiProb_congr (Q := fun _ ↦ True) fun rad ↦ by simp [hj₀_cap (rad j₀)],
              weightedPiProb_true hw]
          have hnn : 0 ≤ weightedPiProb w (fun rad ↦ misses j₀ (rad j₀)) *
              weightedPiProb w (firstLowGood S') :=
            mul_nonneg (weightedPiProb_nonneg hw _) (weightedPiProb_nonneg hw _)
          have hq2_le1 : q ^ 2 ≤ 1 := pow_le_one₀ hq0.le hq1.le
          linarith
        · have hj₀S' : j₀ ∈ S' := Finset.mem_erase.mpr ⟨Ne.symm hbj₀, hj₀S⟩
          have hS'card : S'.card ≤ k := by
            have hcard : S'.card = S.card - 1 := Finset.card_erase_of_mem hbS
            have hpos : 0 < S.card := Finset.card_pos.mpr ⟨b, hbS⟩
            omega
          have hIH := ih S' hS'card ((Finset.erase_subset b S).trans hS_low) hj₀S'
          have hpart_b : weightedPiProb w (fun rad ↦ captures b (rad b)) +
              weightedPiProb w (fun rad ↦ misses b (rad b)) +
              weightedPiProb w (fun rad ↦ cuts b (rad b)) = 1 := by
            rw [weightedPiProb_coord hw b (captures b),
              weightedPiProb_coord hw b (misses b),
              weightedPiProb_coord hw b (cuts b),
              ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            rw [← (padWeight_nonneg_and_sum_eq_one hK hM1).2]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            by_cases hc : captures b m
            · have hm : ¬ misses b m := hcap_not_miss b m hc
              have hcu : ¬ cuts b m := fun h ↦ h.1 hc
              simp [hc, hm, hcu, w]
            · by_cases hm : misses b m
              · have hcu : ¬ cuts b m := fun h ↦ h.2 hm
                simp [hc, hm, hcu, w]
              · have hcu : cuts b m := ⟨hc, hm⟩
                simp [hc, hm, hcu, w]
          have hrat := hlow_ratio b (hS_low hbS)
          let pcap := weightedPiProb w (fun rad ↦ captures b (rad b))
          let pmiss := weightedPiProb w (fun rad ↦ misses b (rad b))
          let pcut := weightedPiProb w (fun rad ↦ cuts b (rad b))
          change pcap + pmiss + pcut = 1 at hpart_b
          change pcut ≤ 2 * (q⁻¹ - 1) * pcap at hrat
          change q ^ 2 ≤ pcap + pmiss * weightedPiProb w (firstLowGood S')
          have hpcap_nn : 0 ≤ pcap := weightedPiProb_nonneg hw _
          have hpmiss_nn : 0 ≤ pmiss := weightedPiProb_nonneg hw _
          have hmul_ih : pmiss * q ^ 2 ≤ pmiss * weightedPiProb w (firstLowGood S') :=
            mul_le_mul_of_nonneg_left hIH hpmiss_nn
          have hcut_q2 : pcut * q ^ 2 ≤ 2 * (q - q ^ 2) * pcap := by
            have h1 : pcut * q ^ 2 ≤ 2 * (q⁻¹ - 1) * pcap * q ^ 2 :=
              mul_le_mul_of_nonneg_right hrat (by positivity)
            have h2 : 2 * (q⁻¹ - 1) * pcap * q ^ 2 = 2 * (q - q ^ 2) * pcap := by
              rw [sq]
              field_simp
            linarith
          have hident : pcap + pmiss * q ^ 2 ≥
              q ^ 2 + pcap * (1 - q) ^ 2 := by
            have hpm : pmiss = 1 - pcap - pcut := by linarith [hpart_b]
            rw [hpm]
            nlinarith [hcut_q2]
          have hpcap_sq_nn : 0 ≤ pcap * (1 - q) ^ 2 := by positivity
          linarith
    exact hind J_low.card J_low le_rfl Finset.Subset.rfl hj₀_low
  have hindep_G : weightedPiProb w (fun rad ↦ G₁ rad ∧ firstLowGood J_low rad) =
      weightedPiProb w G₁ * weightedPiProb w (firstLowGood J_low) :=
    weightedPiProb_and_eq_mul_of_disjoint_support hw J_high G₁ (firstLowGood J_low)
      (fun f g hfg ↦ forall₂_congr fun j hj ↦ by rw [hfg j hj])
      (fun f g hfg ↦ exists_congr fun j ↦ and_congr_right fun hj ↦ by
        have hjn : j ∉ J_high := Finset.disjoint_right.mp hdisj_hl hj
        rw [hfg j hjn]
        exact and_congr_right fun _ ↦ forall₂_congr fun i hi ↦ imp_congr_right fun _ ↦ by
          rw [hfg i (Finset.disjoint_right.mp hdisj_hl hi)])
  have hq3_le : q ^ 3 ≤ weightedPiProb w (fun rad ↦ isBallPadded hs hM1 β centers hcov rad x) := by
    calc q ^ 3 = q * q ^ 2 := by ring
      _ ≤ weightedPiProb w G₁ * weightedPiProb w (firstLowGood J_low) :=
          mul_le_mul hG₁_prob hG₂_prob (by positivity) (weightedPiProb_nonneg hw _)
      _ = weightedPiProb w (fun rad ↦ G₁ rad ∧ firstLowGood J_low rad) := hindep_G.symm
      _ ≤ weightedPiProb w (fun rad ↦ isBallPadded hs hM1 β centers hcov rad x) :=
          weightedPiProb_mono hw himp_pad
  refine le_trans ?_ hq3_le
  have hK_pos : (0 : ℝ) < K := by positivity
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  have hq3_eq : q ^ 3 = (K : ℝ) ^ (-(15 : ℝ) / (M : ℝ)) := by
    dsimp [q, padBase]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hK_pos.le]
    congr 1
    norm_num
    ring
  rw [hq3_eq]
  refine Real.rpow_le_rpow_of_exponent_le hK1 ?_
  have h56 : (5 : ℝ) / (6 * 17 * β) ≤ (M : ℝ) := by
    have hlt1 : 1 / (17 * β) < (M : ℝ) + 1 := Nat.lt_floor_add_one _
    have h1_le : (1 : ℝ) ≤ (M : ℝ) / 5 := by
      have hM5r : (5 : ℝ) ≤ M := by exact_mod_cast hM5
      linarith
    have hle65 : 1 / (17 * β) ≤ 6 / 5 * (M : ℝ) := by linarith
    rw [div_le_iff₀ (by positivity)] at hle65 ⊢
    nlinarith
  have h15 : (15 : ℝ) / (M : ℝ) ≤ 306 * β := by
    rw [div_le_iff₀ hM_pos]
    have h1 : (15 : ℝ) = 306 * β * (5 / (6 * 17 * β)) := by
      have hβne : β ≠ 0 := hβ0.ne'
      field_simp
      norm_num
    nlinarith
  rw [neg_div]
  linarith

/-- Linearized upper bound on the padding failure probability: under the hypotheses of
`weightedPiProb_isBallPadded_ge`, `P(¬ isBallPadded) ≤ 306 * β * log K`. -/
theorem weightedPiProb_not_isBallPadded_le {K : ℕ} (hK : 2 ≤ K) {s β : ℝ} (hs : 0 < s)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 90) {n : ℕ} (centers : Fin n → X)
    (hcov : ∀ z : X, ∃ j : Fin n, dist z (centers j) ≤ s / 4)
    (hpack : ∀ z : X, (Finset.univ.filter fun j : Fin n ↦ dist z (centers j) ≤ s).card ≤ K ^ 3)
    (x : X) :
    let M := Nat.floor (1 / (17 * β))
    have hM1 : 1 ≤ M := by
      have : (5 : ℝ) ≤ 1 / (17 * β) := by rw [le_div_iff₀ (by positivity)]; linarith
      exact le_trans (by decide : 1 ≤ 5) (Nat.le_floor this)
    weightedPiProb (fun _ : Fin n ↦ padWeight K M)
        (fun rad ↦ ¬ isBallPadded hs hM1 β centers hcov rad x) ≤
      306 * β * Real.log (K : ℝ) := by
  intro M hM1
  let w : ∀ _ : Fin n, Fin (2 * M) → ℝ := fun _ ↦ padWeight K M
  have hw : IsProbWeight w := by
    obtain ⟨h1, h2⟩ := padWeight_nonneg_and_sum_eq_one hK hM1
    exact ⟨fun _ ↦ h1, fun _ ↦ h2⟩
  have hcompl : weightedPiProb w (fun rad ↦ ¬ isBallPadded hs hM1 β centers hcov rad x) =
      1 - weightedPiProb w (fun rad ↦ isBallPadded hs hM1 β centers hcov rad x) := by
    have h1 := weightedPiProb_not_and w (fun rad ↦ isBallPadded hs hM1 β centers hcov rad x)
      (fun _ ↦ True)
    have h2 : weightedPiProb w (fun rad ↦ ¬ isBallPadded hs hM1 β centers hcov rad x) =
        weightedPiProb w (fun rad ↦ ¬ isBallPadded hs hM1 β centers hcov rad x ∧ True) :=
      weightedPiProb_congr fun _ ↦ by simp
    have h3 : weightedPiProb w (fun rad ↦ isBallPadded hs hM1 β centers hcov rad x ∧ True) =
        weightedPiProb w (fun rad ↦ isBallPadded hs hM1 β centers hcov rad x) :=
      weightedPiProb_congr fun _ ↦ by simp
    rw [h2, h1, weightedPiProb_true hw, h3]
  have hge := weightedPiProb_isBallPadded_ge hK hs hβ0 hβ1 centers hcov hpack x
  have hK_pos : (0 : ℝ) < K := by positivity
  have hexp_ge : 1 - 306 * β * Real.log (K : ℝ) ≤ (K : ℝ) ^ (-306 * β) := by
    rw [Real.rpow_def_of_pos hK_pos]
    have h := Real.add_one_le_exp (-(306 * β * Real.log (K : ℝ)))
    have heq : Real.log (K : ℝ) * (-306 * β) = -(306 * β * Real.log (K : ℝ)) := by ring
    rw [heq]
    linarith
  linarith

end BallCutPartition

end Metric.NaorNeiman
