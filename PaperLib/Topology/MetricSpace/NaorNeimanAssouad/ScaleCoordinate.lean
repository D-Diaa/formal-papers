module

public import PaperLib.Topology.MetricSpace.NaorNeimanAssouad.LocalizedPadding

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Truncated Single-Scale Coordinates and Separation Failure Bounds

This module defines the discrete-label truncated boundary-distance coordinate `scaleCoord`
(discretizing Eq. (18) of Naor and Neiman, *Rev. Mat. Iberoam.* **28** (2012)) and proves its
deterministic boundedness, global Lipschitzness, strict `s`-locality, and `< 10 * τ` separation
failure probability bound.

## Main declarations

- `Metric.NaorNeiman.ScaleFiber`, `Metric.NaorNeiman.instFintypeScaleFiber`,
  `Metric.NaorNeiman.scaleFiberWeight`, `Metric.NaorNeiman.isProbWeight_scaleFiberWeight`:
  combined radius-and-label fiber alphabet and product weights.
- `Metric.NaorNeiman.truncClusterDist`, `Metric.NaorNeiman.scaleCoord`: truncated boundary distance
  and single-scale coordinate function.
- `Metric.NaorNeiman.scaleCoord_bounds_and_abs_sub_le`,
  `Metric.NaorNeiman.abs_scaleCoord_sub_le_mul_dist`,
  `Metric.NaorNeiman.scaleCoord_congr_of_dist_le`: deterministic boundedness, Lipschitzness, and
  `s`-locality.
- `Metric.NaorNeiman.weightedPiProb_scaleCoord_bad_le`: single-coordinate separation failure
  probability `≤ 10 * τ` on pairs at distance `> s`.
-/

@[expose] public section

open scoped BigOperators

namespace Metric.NaorNeiman

section TruncatedScaleCoord

/-- Fiber alphabet for a single net center `j : Fin n`: `Sum.inl j` carries the discrete radius
level `Fin (2 * M)` and `Sum.inr j` carries the uniform label `Fin L`. -/
def ScaleFiber (M L n : ℕ) : Fin n ⊕ Fin n → Type
  | Sum.inl _ => Fin (2 * M)
  | Sum.inr _ => Fin L

/-- `Fintype` instance on each fiber `ScaleFiber M L n a`. -/
instance instFintypeScaleFiber (M L n : ℕ) (a : Fin n ⊕ Fin n) : Fintype (ScaleFiber M L n a) := by
  cases a <;> dsimp [ScaleFiber] <;> infer_instance

/-- Coordinate probability weights on `Fin n ⊕ Fin n`: `padWeight K M` on radius coordinates and
uniform `1 / L` on label coordinates. -/
noncomputable def scaleFiberWeight (K M L n : ℕ) :
    ∀ a : Fin n ⊕ Fin n, ScaleFiber M L n a → ℝ
  | Sum.inl _, m => padWeight K M m
  | Sum.inr _, _ => 1 / (L : ℝ)

/-- `scaleFiberWeight K M L n` is a valid coordinate probability weight family. -/
theorem isProbWeight_scaleFiberWeight {K M L : ℕ} (hK : 2 ≤ K) (hM : 1 ≤ M) (hL : 1 ≤ L) (n : ℕ) :
    IsProbWeight (scaleFiberWeight K M L n) := by
  obtain ⟨hpw_nn, hpw_sum⟩ := padWeight_nonneg_and_sum_eq_one hK hM
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  refine ⟨fun a b ↦ ?_, fun a ↦ ?_⟩
  · cases a with
    | inl _ => exact hpw_nn b
    | inr _ => exact div_nonneg zero_le_one hLpos.le
  · cases a with
    | inl _ => exact hpw_sum
    | inr _ =>
      dsimp [ScaleFiber, scaleFiberWeight]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div,
        div_self hLpos.ne']

variable {X : Type*} [MetricSpace X] [Fintype X]

/-- Finite set of points within `closedBall x (β * s)` lying in a different ball-cut cluster from
`x`. -/
noncomputable def otherNearFinset {s : ℝ} (hs : 0 < s) {M : ℕ} (hM : 1 ≤ M) (β : ℝ) {n : ℕ}
    (centers : Fin n → X) (hcov : ∀ z : X, ∃ j : Fin n, dist z (centers j) ≤ s / 4)
    (rad : Fin n → Fin (2 * M)) (x : X) : Finset X :=
  by
    classical
    exact Finset.univ.filter fun z : X ↦
      dist x z ≤ β * s ∧
        ballCutIdx hs hM centers hcov rad z ≠ ballCutIdx hs hM centers hcov rad x

@[simp]
lemma mem_otherNearFinset_iff {s : ℝ} {hs : 0 < s} {M : ℕ} {hM : 1 ≤ M} {β : ℝ} {n : ℕ}
    {centers : Fin n → X} {hcov : ∀ z : X, ∃ j : Fin n, dist z (centers j) ≤ s / 4}
    {rad : Fin n → Fin (2 * M)} {x z : X} :
    z ∈ otherNearFinset hs hM β centers hcov rad x ↔
      dist x z ≤ β * s ∧
        ballCutIdx hs hM centers hcov rad z ≠ ballCutIdx hs hM centers hcov rad x := by
  classical
  unfold otherNearFinset
  simp

/-- Truncated distance from `x` to points within `closedBall x (β * s)` lying in a different
ball-cut cluster, capped at `β * s`. -/
noncomputable def truncClusterDist {s : ℝ} (hs : 0 < s) {M : ℕ} (hM : 1 ≤ M) (β : ℝ) {n : ℕ}
    (centers : Fin n → X) (hcov : ∀ z : X, ∃ j : Fin n, dist z (centers j) ≤ s / 4)
    (rad : Fin n → Fin (2 * M)) (x : X) : ℝ :=
  by
    classical
    exact (insert (β * s) ((otherNearFinset hs hM β centers hcov rad x).image (dist x))).min'
      (Finset.insert_nonempty _ _)

lemma truncClusterDist_bounds {s β : ℝ} (hs : 0 < s) (hβ : 0 < β) {M : ℕ} (hM : 1 ≤ M) {n : ℕ}
    (centers : Fin n → X) (hcov : ∀ z : X, ∃ j : Fin n, dist z (centers j) ≤ s / 4)
    (rad : Fin n → Fin (2 * M)) (x : X) :
    0 ≤ truncClusterDist hs hM β centers hcov rad x ∧
      truncClusterDist hs hM β centers hcov rad x ≤ β * s := by
  classical
  unfold truncClusterDist
  refine ⟨Finset.le_min' _ _ _ fun t ht ↦ ?_,
    Finset.min'_le _ _ (Finset.mem_insert_self _ _)⟩
  rcases Finset.mem_insert.mp ht with rfl | himg
  · positivity
  · rcases Finset.mem_image.mp himg with ⟨z, -, rfl⟩
    exact dist_nonneg

lemma truncClusterDist_eq_of_isBallPadded {s β : ℝ} (hs : 0 < s) {M : ℕ} (hM : 1 ≤ M) {n : ℕ}
    (centers : Fin n → X) (hcov : ∀ z : X, ∃ j : Fin n, dist z (centers j) ≤ s / 4)
    {rad : Fin n → Fin (2 * M)} {x : X}
    (hpad : isBallPadded hs hM β centers hcov rad x) :
    truncClusterDist hs hM β centers hcov rad x = β * s := by
  classical
  unfold truncClusterDist
  apply le_antisymm (Finset.min'_le _ _ (Finset.mem_insert_self _ _))
  refine Finset.le_min' _ _ _ fun t ht ↦ ?_
  rcases Finset.mem_insert.mp ht with rfl | himg
  · exact le_rfl
  · rcases Finset.mem_image.mp himg with ⟨z, hz, rfl⟩
    obtain ⟨hxz, hne⟩ := mem_otherNearFinset_iff.mp hz
    exact False.elim (hne (hpad z hxz))

lemma truncClusterDist_le_dist_of_ne {s β : ℝ} (hs : 0 < s) {M : ℕ} (hM : 1 ≤ M) {n : ℕ}
    (centers : Fin n → X) (hcov : ∀ z : X, ∃ j : Fin n, dist z (centers j) ≤ s / 4)
    (rad : Fin n → Fin (2 * M)) {x y : X}
    (hne : ballCutIdx hs hM centers hcov rad x ≠ ballCutIdx hs hM centers hcov rad y) :
    truncClusterDist hs hM β centers hcov rad x ≤ dist x y := by
  classical
  unfold truncClusterDist
  by_cases hxy : dist x y ≤ β * s
  · refine Finset.min'_le _ (dist x y) (Finset.mem_insert_of_mem ?_)
    exact Finset.mem_image.mpr ⟨y, mem_otherNearFinset_iff.mpr ⟨hxy, hne.symm⟩, rfl⟩
  · push Not at hxy
    exact (Finset.min'_le _ (β * s) (Finset.mem_insert_self _ _)).trans hxy.le

lemma truncClusterDist_le_of_mem_otherNear {s β : ℝ} (hs : 0 < s) {M : ℕ} (hM : 1 ≤ M) {n : ℕ}
    (centers : Fin n → X) (hcov : ∀ z : X, ∃ j : Fin n, dist z (centers j) ≤ s / 4)
    (rad : Fin n → Fin (2 * M)) {x z : X}
    (hz : z ∈ otherNearFinset hs hM β centers hcov rad x) :
    truncClusterDist hs hM β centers hcov rad x ≤ dist x z := by
  classical
  unfold truncClusterDist
  exact Finset.min'_le _ (dist x z) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hz))

lemma abs_truncClusterDist_sub_le_of_eq {s β : ℝ} (hs : 0 < s) {M : ℕ} (hM : 1 ≤ M) {n : ℕ}
    (centers : Fin n → X) (hcov : ∀ z : X, ∃ j : Fin n, dist z (centers j) ≤ s / 4)
    (rad : Fin n → Fin (2 * M)) {x y : X}
    (heq : ballCutIdx hs hM centers hcov rad x = ballCutIdx hs hM centers hcov rad y) :
    |truncClusterDist hs hM β centers hcov rad x -
      truncClusterDist hs hM β centers hcov rad y| ≤ dist x y := by
  classical
  have hdir : ∀ (a b : X),
      ballCutIdx hs hM centers hcov rad a = ballCutIdx hs hM centers hcov rad b →
      truncClusterDist hs hM β centers hcov rad a ≤
        truncClusterDist hs hM β centers hcov rad b + dist a b := by
    intro a b hab
    have ha_le_bs : truncClusterDist hs hM β centers hcov rad a ≤ β * s := by
      unfold truncClusterDist
      exact Finset.min'_le _ _ (Finset.mem_insert_self _ _)
    have hall : ∀ t ∈ insert (β * s)
        ((otherNearFinset hs hM β centers hcov rad b).image (dist b)),
        truncClusterDist hs hM β centers hcov rad a - dist a b ≤ t := by
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | himg
      · linarith [dist_nonneg (x := a) (y := b)]
      · rcases Finset.mem_image.mp himg with ⟨z, hz, rfl⟩
        obtain ⟨_, hzb_ne⟩ := mem_otherNearFinset_iff.mp hz
        have hza_ne : ballCutIdx hs hM centers hcov rad z ≠
            ballCutIdx hs hM centers hcov rad a := by rwa [hab]
        by_cases haz : dist a z ≤ β * s
        · have ha_le_az := truncClusterDist_le_of_mem_otherNear hs hM centers hcov rad
            (mem_otherNearFinset_iff.mpr ⟨haz, hza_ne⟩)
          linarith [dist_triangle a b z]
        · push Not at haz
          linarith [dist_triangle a b z]
    have hsub : truncClusterDist hs hM β centers hcov rad a - dist a b ≤
        truncClusterDist hs hM β centers hcov rad b := by
      unfold truncClusterDist
      exact Finset.le_min' _ _ _ hall
    linarith
  rw [abs_le]
  exact ⟨by linarith [hdir y x heq.symm, dist_comm x y], by linarith [hdir x y heq]⟩

/-- Single-scale Naor–Neiman coordinate (Eq. (18)):
`(lbl(π(x)) / L) * τ_i * (truncClusterDist(x) / (β * s))`. -/
noncomputable def scaleCoord {s : ℝ} (hs : 0 < s) {M L : ℕ} (hM : 1 ≤ M) (τ_i β : ℝ) {n : ℕ}
    (centers : Fin n → X) (hcov : ∀ z : X, ∃ j : Fin n, dist z (centers j) ≤ s / 4)
    (ω : ∀ a : Fin n ⊕ Fin n, ScaleFiber M L n a) (x : X) : ℝ :=
  let rad : Fin n → Fin (2 * M) := fun j ↦ ω (Sum.inl j)
  let j := ballCutIdx hs hM centers hcov rad x
  let lbl : Fin L := ω (Sum.inr j)
  ((lbl.1 : ℝ) / (L : ℝ)) * τ_i *
    (truncClusterDist hs hM β centers hcov rad x / (β * s))

/-- Deterministic boundedness `0 ≤ scaleCoord x ≤ τ_i` and `|scaleCoord x - scaleCoord y| ≤ τ_i`. -/
theorem scaleCoord_bounds_and_abs_sub_le {s τ_i β : ℝ} (hs : 0 < s) (hτ_i : 0 < τ_i)
    (hβ : 0 < β) {M L : ℕ} (hM : 1 ≤ M) (hL : 1 ≤ L) {n : ℕ}
    (centers : Fin n → X) (hcov : ∀ z : X, ∃ j : Fin n, dist z (centers j) ≤ s / 4)
    (ω : ∀ a : Fin n ⊕ Fin n, ScaleFiber M L n a) (x y : X) :
    (0 ≤ scaleCoord hs hM τ_i β centers hcov ω x ∧
      scaleCoord hs hM τ_i β centers hcov ω x ≤ τ_i) ∧
      |scaleCoord hs hM τ_i β centers hcov ω x -
        scaleCoord hs hM τ_i β centers hcov ω y| ≤ τ_i := by
  have hbounds : ∀ z : X, 0 ≤ scaleCoord hs hM τ_i β centers hcov ω z ∧
      scaleCoord hs hM τ_i β centers hcov ω z ≤ τ_i := by
    intro z
    unfold scaleCoord
    let rad : Fin n → Fin (2 * M) := fun j ↦ ω (Sum.inl j)
    let j := ballCutIdx hs hM centers hcov rad z
    let lbl : Fin L := ω (Sum.inr j)
    have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
    have hlbl_le1 : (lbl.1 : ℝ) / (L : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast lbl.isLt.le) hLpos.le
    obtain ⟨ht0, ht1⟩ := truncClusterDist_bounds hs hβ hM centers hcov rad z
    have hrat_le1 : truncClusterDist hs hM β centers hcov rad z / (β * s) ≤ 1 :=
      (div_le_one (by positivity)).mpr ht1
    refine ⟨by positivity, ?_⟩
    calc ((lbl.1 : ℝ) / (L : ℝ)) * τ_i *
          (truncClusterDist hs hM β centers hcov rad z / (β * s))
        ≤ 1 * τ_i * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hlbl_le1 hτ_i.le) hrat_le1
            (div_nonneg ht0 (by positivity)) (by positivity)
      _ = τ_i := by ring
  obtain ⟨hx0, hx1⟩ := hbounds x
  obtain ⟨hy0, hy1⟩ := hbounds y
  exact ⟨⟨hx0, hx1⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- Global deterministic `(τ_i / (β * s))`-Lipschitzness of `scaleCoord`. -/
theorem abs_scaleCoord_sub_le_mul_dist {s τ_i β : ℝ} (hs : 0 < s) (hτ_i : 0 < τ_i)
    (hβ : 0 < β) {M L : ℕ} (hM : 1 ≤ M) (hL : 1 ≤ L) {n : ℕ}
    (centers : Fin n → X) (hcov : ∀ z : X, ∃ j : Fin n, dist z (centers j) ≤ s / 4)
    (ω : ∀ a : Fin n ⊕ Fin n, ScaleFiber M L n a) (x y : X) :
    |scaleCoord hs hM τ_i β centers hcov ω x -
      scaleCoord hs hM τ_i β centers hcov ω y| ≤ (τ_i / (β * s)) * dist x y := by
  unfold scaleCoord
  let rad : Fin n → Fin (2 * M) := fun j ↦ ω (Sum.inl j)
  let jx := ballCutIdx hs hM centers hcov rad x
  let jy := ballCutIdx hs hM centers hcov rad y
  let lx : Fin L := ω (Sum.inr jx)
  let ly : Fin L := ω (Sum.inr jy)
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hbs_pos : 0 < β * s := mul_pos hβ hs
  by_cases hj : jx = jy
  · have hlbl_eq : lx = ly := by dsimp [lx, ly]; rw [hj]
    change (|(lx.1 : ℝ) / L * τ_i * (truncClusterDist hs hM β centers hcov rad x / (β * s)) -
      (ly.1 : ℝ) / L * τ_i * (truncClusterDist hs hM β centers hcov rad y / (β * s))|) ≤ _
    rw [← hlbl_eq, ← mul_sub, ← sub_div, abs_mul, abs_div, abs_of_pos hbs_pos]
    have hlbl_le1 : |(lx.1 : ℝ) / (L : ℝ) * τ_i| ≤ τ_i := by
      rw [abs_of_nonneg (by positivity)]
      have h1 : (lx.1 : ℝ) / (L : ℝ) ≤ 1 :=
        div_le_one_of_le₀ (by exact_mod_cast lx.isLt.le) hLpos.le
      nlinarith
    have hdiff := abs_truncClusterDist_sub_le_of_eq (β := β) hs hM centers hcov rad hj
    calc |(lx.1 : ℝ) / L * τ_i| *
          (|truncClusterDist hs hM β centers hcov rad x -
            truncClusterDist hs hM β centers hcov rad y| / (β * s))
        ≤ τ_i * (dist x y / (β * s)) :=
          mul_le_mul hlbl_le1 (div_le_div_of_nonneg_right hdiff hbs_pos.le)
            (by positivity) hτ_i.le
      _ = (τ_i / (β * s)) * dist x y := by ring
  · have htx := truncClusterDist_le_dist_of_ne (β := β) hs hM centers hcov rad hj
    have hty := truncClusterDist_le_dist_of_ne (β := β) hs hM centers hcov rad (Ne.symm hj)
    obtain ⟨htx0, _⟩ := truncClusterDist_bounds hs hβ hM centers hcov rad x
    obtain ⟨hty0, _⟩ := truncClusterDist_bounds hs hβ hM centers hcov rad y
    change (|(lx.1 : ℝ) / L * τ_i * (truncClusterDist hs hM β centers hcov rad x / (β * s)) -
      (ly.1 : ℝ) / L * τ_i * (truncClusterDist hs hM β centers hcov rad y / (β * s))|) ≤ _
    have hfx_nn : 0 ≤ (lx.1 : ℝ) / L * τ_i *
        (truncClusterDist hs hM β centers hcov rad x / (β * s)) := by positivity
    have hfy_nn : 0 ≤ (ly.1 : ℝ) / L * τ_i *
        (truncClusterDist hs hM β centers hcov rad y / (β * s)) := by positivity
    have hfx_le : (lx.1 : ℝ) / L * τ_i *
        (truncClusterDist hs hM β centers hcov rad x / (β * s)) ≤
        (τ_i / (β * s)) * dist x y := by
      have h1 : (lx.1 : ℝ) / (L : ℝ) ≤ 1 :=
        div_le_one_of_le₀ (by exact_mod_cast lx.isLt.le) hLpos.le
      calc (lx.1 : ℝ) / L * τ_i *
            (truncClusterDist hs hM β centers hcov rad x / (β * s))
          ≤ 1 * τ_i * (dist x y / (β * s)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right h1 hτ_i.le)
              (div_le_div_of_nonneg_right htx hbs_pos.le) (by positivity) (by positivity)
        _ = (τ_i / (β * s)) * dist x y := by ring
    have hfy_le : (ly.1 : ℝ) / L * τ_i *
        (truncClusterDist hs hM β centers hcov rad y / (β * s)) ≤
        (τ_i / (β * s)) * dist x y := by
      have h1 : (ly.1 : ℝ) / (L : ℝ) ≤ 1 :=
        div_le_one_of_le₀ (by exact_mod_cast ly.isLt.le) hLpos.le
      rw [dist_comm y x] at hty
      calc (ly.1 : ℝ) / L * τ_i *
            (truncClusterDist hs hM β centers hcov rad y / (β * s))
          ≤ 1 * τ_i * (dist x y / (β * s)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right h1 hτ_i.le)
              (div_le_div_of_nonneg_right hty hbs_pos.le) (by positivity) (by positivity)
        _ = (τ_i / (β * s)) * dist x y := by ring
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Strict `s`-locality of `scaleCoord`: `scaleCoord ... ω x` depends only on `ω (Sum.inl j)` and
`ω (Sum.inr j)` for net centers `j` within distance `s` of `x`. -/
theorem scaleCoord_congr_of_dist_le {s τ_i β : ℝ} (hs : 0 < s) (hβ1 : β ≤ 1 / 2)
    {M L : ℕ} (hM : 1 ≤ M) {n : ℕ}
    (centers : Fin n → X) (hcov : ∀ z : X, ∃ j : Fin n, dist z (centers j) ≤ s / 4)
    {ω₁ ω₂ : ∀ a : Fin n ⊕ Fin n, ScaleFiber M L n a} (x : X)
    (hloc : ∀ j : Fin n, dist x (centers j) ≤ s →
      ω₁ (Sum.inl j) = ω₂ (Sum.inl j) ∧ ω₁ (Sum.inr j) = ω₂ (Sum.inr j)) :
    scaleCoord hs hM τ_i β centers hcov ω₁ x = scaleCoord hs hM τ_i β centers hcov ω₂ x := by
  classical
  let rad₁ : Fin n → Fin (2 * M) := fun j ↦ ω₁ (Sum.inl j)
  let rad₂ : Fin n → Fin (2 * M) := fun j ↦ ω₂ (Sum.inl j)
  have hrad_loc : ∀ j : Fin n, dist x (centers j) ≤ s → rad₁ j = rad₂ j :=
    fun j hj ↦ (hloc j hj).1
  have hidx_ball : ∀ z : X, dist x z ≤ β * s →
      ballCutIdx hs hM centers hcov rad₁ z = ballCutIdx hs hM centers hcov rad₂ z :=
    fun z hxz ↦ ballCutIdx_congr_of_dist_le hs hβ1 hM centers hcov hxz hrad_loc
  have hidx_x : ballCutIdx hs hM centers hcov rad₁ x =
      ballCutIdx hs hM centers hcov rad₂ x := by
    by_cases hβ0 : 0 ≤ β * s
    · exact hidx_ball x (by simpa using hβ0)
    · rw [ballCutIdx_apply, ballCutIdx_apply]
      have hset : hitSet s M centers rad₁ x = hitSet s M centers rad₂ x := by
        ext j
        simp only [mem_hitSet_iff]
        constructor <;> intro hj
        · have hxj : dist x (centers j) ≤ s := by
            have := hj.trans (padRadius_le_half hs hM _)
            linarith
          rwa [← hrad_loc j hxj]
        · have hxj : dist x (centers j) ≤ s := by
            have := hj.trans (padRadius_le_half hs hM _)
            linarith
          rwa [hrad_loc j hxj]
      simp_rw [hset]
  have hjx_dist : dist x (centers (ballCutIdx hs hM centers hcov rad₁ x)) ≤ s := by
    have h1 := dist_center_ballCutIdx_le hs hM centers hcov rad₁ x
    have h2 := padRadius_le_half hs hM (rad₁ (ballCutIdx hs hM centers hcov rad₁ x))
    linarith
  have hother_eq : otherNearFinset hs hM β centers hcov rad₁ x =
      otherNearFinset hs hM β centers hcov rad₂ x := by
    ext z
    simp only [mem_otherNearFinset_iff]
    exact and_congr_right fun hxz ↦ by rw [hidx_ball z hxz, hidx_x]
  have htrunc_eq : truncClusterDist hs hM β centers hcov rad₁ x =
      truncClusterDist hs hM β centers hcov rad₂ x := by
    unfold truncClusterDist
    simp_rw [hother_eq]
  unfold scaleCoord
  let l₁ : Fin L := ω₁ (Sum.inr (ballCutIdx hs hM centers hcov rad₁ x))
  let l₂ : Fin L := ω₂ (Sum.inr (ballCutIdx hs hM centers hcov rad₂ x))
  have hl_eq : l₁ = l₂ := by
    dsimp [l₁, l₂]
    rw [← hidx_x]
    exact (hloc _ hjx_dist).2
  change (l₁.1 : ℝ) / L * τ_i * (truncClusterDist hs hM β centers hcov rad₁ x / (β * s)) =
    (l₂.1 : ℝ) / L * τ_i * (truncClusterDist hs hM β centers hcov rad₂ x / (β * s))
  rw [hl_eq, htrunc_eq]

private lemma uniform_label_antiConcentration {L : ℕ} (hL : 1 ≤ L) {τ τ_i : ℝ}
    (hτ : 0 < τ) (hτ_i : 0 < τ_i) (hL_tau : 16 / τ ≤ (L : ℝ)) (c : ℝ) :
    (∑ ℓ : Fin L, if |(ℓ.1 : ℝ) / (L : ℝ) * τ_i + c| < 4 * τ * τ_i then
        1 / (L : ℝ) else 0) ≤ 9 * τ := by
  classical
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  let bad : Finset (Fin L) :=
    Finset.univ.filter fun ℓ : Fin L ↦ |(ℓ.1 : ℝ) / (L : ℝ) * τ_i + c| < 4 * τ * τ_i
  have hsum_eq : (∑ ℓ : Fin L, if |(ℓ.1 : ℝ) / (L : ℝ) * τ_i + c| < 4 * τ * τ_i then
      1 / (L : ℝ) else 0) = (bad.card : ℝ) / (L : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  rw [hsum_eq]
  rcases bad.eq_empty_or_nonempty with hempty | hne
  · rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
    positivity
  · let ℓmin := bad.min' hne
    let ℓmax := bad.max' hne
    have hcard_le : bad.card ≤ ℓmax.1 - ℓmin.1 + 1 := by
      let f : ↥bad → Fin (ℓmax.1 - ℓmin.1 + 1) := fun x ↦
        ⟨x.1.1 - ℓmin.1, by
          have h1 : x.1.1 ≤ ℓmax.1 := Finset.le_max' bad x.1 x.2
          have h2 : ℓmin.1 ≤ x.1.1 := Finset.min'_le bad x.1 x.2
          omega⟩
      have hf_inj : Function.Injective f := by
        intro x y hxy
        have hval := congrArg Fin.val hxy
        dsimp [f] at hval
        have hx_lo : ℓmin.1 ≤ x.1.1 := Finset.min'_le bad x.1 x.2
        have hy_lo : ℓmin.1 ≤ y.1.1 := Finset.min'_le bad y.1 y.2
        exact Subtype.ext (Fin.ext (by omega))
      have hcard := Fintype.card_le_of_injective f hf_inj
      simpa [Fintype.card_coe, Fintype.card_fin] using hcard
    have hmin_lt : |(ℓmin.1 : ℝ) / (L : ℝ) * τ_i + c| < 4 * τ * τ_i :=
      (Finset.mem_filter.mp (Finset.min'_mem bad hne)).2
    have hmax_lt : |(ℓmax.1 : ℝ) / (L : ℝ) * τ_i + c| < 4 * τ * τ_i :=
      (Finset.mem_filter.mp (Finset.max'_mem bad hne)).2
    have hmin_le_max : ℓmin.1 ≤ ℓmax.1 := Finset.min'_le bad ℓmax (Finset.max'_mem bad hne)
    have hdiff_lt : ((ℓmax.1 : ℝ) - (ℓmin.1 : ℝ)) / (L : ℝ) * τ_i < 8 * τ * τ_i := by
      have hsub : ((ℓmax.1 : ℝ) - (ℓmin.1 : ℝ)) / (L : ℝ) * τ_i =
          ((ℓmax.1 : ℝ) / (L : ℝ) * τ_i + c) - ((ℓmin.1 : ℝ) / (L : ℝ) * τ_i + c) := by ring
      rw [hsub]
      linarith [(abs_lt.mp hmin_lt).1, (abs_lt.mp hmax_lt).2]
    have hdiff_L : (ℓmax.1 : ℝ) - (ℓmin.1 : ℝ) < 8 * τ * (L : ℝ) := by
      have h1 : ((ℓmax.1 : ℝ) - (ℓmin.1 : ℝ)) / (L : ℝ) < 8 * τ :=
        lt_of_mul_lt_mul_right hdiff_lt hτ_i.le
      exact (div_lt_iff₀ hLpos).mp h1
    have hcard_real : (bad.card : ℝ) ≤ 8 * τ * (L : ℝ) + 1 := by
      have h1 : (bad.card : ℝ) ≤ ((ℓmax.1 - ℓmin.1 + 1 : ℕ) : ℝ) := by exact_mod_cast hcard_le
      have h2 : ((ℓmax.1 - ℓmin.1 + 1 : ℕ) : ℝ) = (ℓmax.1 : ℝ) - (ℓmin.1 : ℝ) + 1 := by
        rw [Nat.cast_add, Nat.cast_sub hmin_le_max, Nat.cast_one]
      linarith
    have h1_div_L : 1 / (L : ℝ) ≤ τ / 16 := by
      rw [div_le_div_iff₀ hLpos (by norm_num)]
      have hmul := (div_le_iff₀ hτ).mp hL_tau
      linarith
    calc (bad.card : ℝ) / (L : ℝ)
        ≤ (8 * τ * (L : ℝ) + 1) / (L : ℝ) := div_le_div_of_nonneg_right hcard_real hLpos.le
      _ = 8 * τ + 1 / (L : ℝ) := by field_simp
      _ ≤ 8 * τ + τ / 16 := by linarith
      _ ≤ 9 * τ := by linarith

/-- **Single-Coordinate Separation Failure Bound**:
for `2 ≤ K`, `0 < τ < 1 / 64`, `0 < s`, `0 < τ_i`, `β = τ / (2000 * log K)`,
`M = ⌊1 / (17 * β)⌋₊`, `L = ⌈16 / τ⌉₊`, any `(s / 4)`-net `centers` with the `K ^ 3` ball-packing
bound, any pair `u, v : X` with `s < dist u v`, and any real offset `S₀` (from larger scales),
the probability that `|scaleCoord ω u - scaleCoord ω v + S₀| < 4 * τ * τ_i` is at most `10 * τ`. -/
theorem weightedPiProb_scaleCoord_bad_le {K : ℕ} (hK : 2 ≤ K) {τ s τ_i : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1 / 64) (hs : 0 < s) (hτ_i : 0 < τ_i)
    {n : ℕ} (centers : Fin n → X)
    (hcov : ∀ z : X, ∃ j : Fin n, dist z (centers j) ≤ s / 4)
    (hpack : ∀ z : X, (Finset.univ.filter fun j : Fin n ↦ dist z (centers j) ≤ s).card ≤ K ^ 3)
    {u v : X} (huv : s < dist u v) (S₀ : ℝ) :
    let β := τ / (2000 * Real.log (K : ℝ))
    let M := Nat.floor (1 / (17 * β))
    let L := Nat.ceil (16 / τ)
    have hM1 : 1 ≤ M := by
      have hlog2 : (2 : ℝ) / 3 < Real.log 2 := by
        have h := Real.lt_log_one_add_of_pos (by norm_num : (0 : ℝ) < 1)
        norm_num at h
        exact h
      have hlogK : (2 : ℝ) / 3 < Real.log (K : ℝ) :=
        hlog2.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hK))
      have hβ_le : β ≤ 1 / 90 := by
        dsimp [β]
        rw [div_le_iff₀ (by positivity)]
        linarith
      have h5 : (5 : ℝ) ≤ 1 / (17 * β) := by rw [le_div_iff₀ (by positivity)]; linarith
      exact le_trans (by decide : 1 ≤ 5) (Nat.le_floor h5)
    weightedPiProb (scaleFiberWeight K M L n)
      (fun ω ↦ |scaleCoord hs hM1 τ_i β centers hcov ω u -
        scaleCoord hs hM1 τ_i β centers hcov ω v + S₀| < 4 * τ * τ_i) ≤ 10 * τ := by
  classical
  intro β M L hM1
  have hlog2 : (2 : ℝ) / 3 < Real.log 2 := by
    have h := Real.lt_log_one_add_of_pos (by norm_num : (0 : ℝ) < 1)
    norm_num at h
    exact h
  have hlogK : (2 : ℝ) / 3 < Real.log (K : ℝ) :=
    hlog2.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hK))
  have hβ0 : 0 < β := by dsimp [β]; positivity
  have hβ1 : β ≤ 1 / 90 := by
    dsimp [β]
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hL_tau : 16 / τ ≤ (L : ℝ) := Nat.le_ceil _
  have hL_ge16 : 16 ≤ L := by
    have h1 : (16 : ℝ) ≤ 16 / τ := by rw [le_div_iff₀ hτ0]; linarith
    have h2 : (16 : ℝ) ≤ (L : ℝ) := h1.trans hL_tau
    exact_mod_cast h2
  have hL1 : 1 ≤ L := by omega
  let w := scaleFiberWeight K M L n
  have hw : IsProbWeight w := isProbWeight_scaleFiberWeight hK hM1 hL1 n
  let radOf : (∀ a : Fin n ⊕ Fin n, ScaleFiber M L n a) → (Fin n → Fin (2 * M)) :=
    fun ω j ↦ ω (Sum.inl j)
  let PadU : (∀ a : Fin n ⊕ Fin n, ScaleFiber M L n a) → Prop :=
    fun ω ↦ isBallPadded hs hM1 β centers hcov (radOf ω) u
  let PadV : (∀ a : Fin n ⊕ Fin n, ScaleFiber M L n a) → Prop :=
    fun ω ↦ isBallPadded hs hM1 β centers hcov (radOf ω) v
  let BadDiff : (∀ a : Fin n ⊕ Fin n, ScaleFiber M L n a) → Prop :=
    fun ω ↦ |scaleCoord hs hM1 τ_i β centers hcov ω u -
      scaleCoord hs hM1 τ_i β centers hcov ω v + S₀| < 4 * τ * τ_i
  have hrad_prob : ∀ P_rad : (Fin n → Fin (2 * M)) → Prop,
      weightedPiProb w (fun ω ↦ P_rad (radOf ω)) =
        weightedPiProb (fun _ : Fin n ↦ padWeight K M) P_rad := by
    intro P_rad
    let splitE : (∀ a : Fin n ⊕ Fin n, ScaleFiber M L n a) ≃
        (Fin n → Fin (2 * M)) × (Fin n → Fin L) :=
      { toFun := fun ω ↦ (fun j ↦ ω (Sum.inl j), fun j ↦ ω (Sum.inr j))
        invFun := fun p a ↦ match a with | Sum.inl j => p.1 j | Sum.inr j => p.2 j
        left_inv := fun ω ↦ by funext a; cases a <;> rfl
        right_inv := fun p ↦ by rcases p with ⟨p1, p2⟩; rfl }
    have hLsum : ∑ _lbl : (Fin n → Fin L), ∏ _j : Fin n, (1 / (L : ℝ)) = 1 := by
      have hprod_one : (∏ _j : Fin n, (1 / (L : ℝ))) = (1 / (L : ℝ)) ^ n := by simp
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, hprod_one,
        Nat.cast_pow, ← mul_pow]
      have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
      rw [mul_one_div, div_self hLpos.ne', one_pow]
    rw [weightedPiProb_eq, weightedPiProb_eq]
    rw [Fintype.sum_equiv splitE _ (fun p ↦ if P_rad (radOf (splitE.symm p)) then
      configWeight w (splitE.symm p) else 0) (fun _ ↦ by simp), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hinner : (∑ lbl : Fin n → Fin L,
        if P_rad (radOf (splitE.symm (r, lbl))) then configWeight w (splitE.symm (r, lbl)) else 0) =
        (if P_rad r then configWeight (fun _ ↦ padWeight K M) r else 0) *
          ∑ _lbl : Fin n → Fin L, ∏ _j : Fin n, (1 / (L : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun lbl _ ↦ ?_
      have hcw : configWeight w (splitE.symm (r, lbl)) =
          configWeight (fun _ ↦ padWeight K M) r * ∏ _j : Fin n, (1 / (L : ℝ)) := by
        rw [configWeight_apply, configWeight_apply, Fintype.prod_sum_type]
        rfl
      have hrad_r : radOf (splitE.symm (r, lbl)) = r := rfl
      rw [hcw, hrad_r]
      by_cases hp : P_rad r <;> simp [hp]
    rw [hinner, hLsum, mul_one]
  have hnotPadU : weightedPiProb w (fun ω ↦ ¬ PadU ω) ≤ τ / 6 := by
    rw [hrad_prob (fun r ↦ ¬ isBallPadded hs hM1 β centers hcov r u)]
    have h1 := weightedPiProb_not_isBallPadded_le hK hs hβ0 hβ1 centers hcov hpack u
    have h2 : 306 * β * Real.log (K : ℝ) = 306 / 2000 * τ := by
      dsimp [β]
      have hlog_ne : Real.log (K : ℝ) ≠ 0 := (by positivity : (0 : ℝ) < Real.log K).ne'
      field_simp
    linarith
  have hnotPadV : weightedPiProb w (fun ω ↦ ¬ PadV ω) ≤ τ / 6 := by
    rw [hrad_prob (fun r ↦ ¬ isBallPadded hs hM1 β centers hcov r v)]
    have h1 := weightedPiProb_not_isBallPadded_le hK hs hβ0 hβ1 centers hcov hpack v
    have h2 : 306 * β * Real.log (K : ℝ) = 306 / 2000 * τ := by
      dsimp [β]
      have hlog_ne : Real.log (K : ℝ) ≠ 0 := (by positivity : (0 : ℝ) < Real.log K).ne'
      field_simp
    linarith
  have hpad_bad : weightedPiProb w (fun ω ↦ BadDiff ω ∧ PadU ω ∧ PadV ω) ≤ 9 * τ := by
    let Qj : Fin n → (∀ a : Fin n ⊕ Fin n, ScaleFiber M L n a) → Prop := fun j₀ ω ↦
      ballCutIdx hs hM1 centers hcov (radOf ω) u = j₀ ∧ PadU ω ∧ PadV ω
    have hdecomp : weightedPiProb w (fun ω ↦ BadDiff ω ∧ PadU ω ∧ PadV ω) =
        ∑ j₀ : Fin n, weightedPiProb w (fun ω ↦ BadDiff ω ∧ Qj j₀ ω) := by
      rw [← weightedPiProb_exists_mem_eq_sum_of_disjoint w Finset.univ
        (fun j₀ ω ↦ BadDiff ω ∧ Qj j₀ ω)]
      · refine weightedPiProb_congr fun ω ↦ ?_
        simp [Qj]
      · intro ω i _ j _ hne ⟨_, hi, _⟩ ⟨_, hj, _⟩
        exact hne (hi.symm.trans hj)
    have hsum_Qj : ∑ j₀ : Fin n, weightedPiProb w (Qj j₀) =
        weightedPiProb w (fun ω ↦ PadU ω ∧ PadV ω) := by
      rw [← weightedPiProb_exists_mem_eq_sum_of_disjoint w Finset.univ Qj]
      · refine weightedPiProb_congr fun ω ↦ ?_
        simp [Qj]
      · intro ω i _ j _ hne ⟨hi, _⟩ ⟨hj, _⟩
        exact hne (hi.symm.trans hj)
    have hQj_bound : ∀ j₀ : Fin n,
        weightedPiProb w (fun ω ↦ BadDiff ω ∧ Qj j₀ ω) ≤ 9 * τ * weightedPiProb w (Qj j₀) := by
      intro j₀
      refine weightedPiProb_and_le_mul_of_update_bound hw (Sum.inr j₀) BadDiff (Qj j₀) ?_ ?_
      · intro ω ℓ
        have hrad_eq : radOf (Function.update ω (Sum.inr j₀) ℓ) = radOf ω := by
          funext j
          exact Function.update_of_ne (by simp) ℓ ω
        simp only [Qj, PadU, PadV, hrad_eq]
      · intro ω ⟨hj₀, hpu, hpv⟩
        let jv := ballCutIdx hs hM1 centers hcov (radOf ω) v
        have hjv_ne : jv ≠ j₀ := by
          intro heq
          have hd := dist_le_of_ballCutIdx_eq hs hM1 centers hcov (radOf ω) (hj₀.trans heq.symm)
          linarith
        let lv : Fin L := ω (Sum.inr jv)
        let c : ℝ := S₀ - (lv.1 : ℝ) / (L : ℝ) * τ_i
        have hupd_iff : ∀ ℓ : Fin L,
            BadDiff (Function.update ω (Sum.inr j₀) ℓ) ↔
              |(ℓ.1 : ℝ) / (L : ℝ) * τ_i + c| < 4 * τ * τ_i := by
          intro ℓ
          let ω' := Function.update ω (Sum.inr j₀) ℓ
          have hrad_eq : radOf ω' = radOf ω := by
            funext j
            dsimp [ω', radOf]
            exact Function.update_of_ne (a' := Sum.inr j₀) (by simp) _ ω
          have hbs_ne : β * s ≠ 0 := (mul_pos hβ0 hs).ne'
          have hsc_u : scaleCoord hs hM1 τ_i β centers hcov ω' u =
              (ℓ.1 : ℝ) / (L : ℝ) * τ_i := by
            unfold scaleCoord
            let lu' : Fin L := ω' (Sum.inr (ballCutIdx hs hM1 centers hcov (radOf ω') u))
            have hlu' : lu' = ℓ := by
              dsimp [lu', ω']
              rw [hrad_eq, hj₀]
              exact Function.update_self (Sum.inr j₀) ℓ ω
            change (lu'.1 : ℝ) / L * τ_i *
              (truncClusterDist hs hM1 β centers hcov (radOf ω') u / (β * s)) = _
            rw [hlu', hrad_eq, truncClusterDist_eq_of_isBallPadded hs hM1 centers hcov hpu,
              div_self hbs_ne, mul_one]
          have hsc_v : scaleCoord hs hM1 τ_i β centers hcov ω' v =
              (lv.1 : ℝ) / (L : ℝ) * τ_i := by
            unfold scaleCoord
            let lv' : Fin L := ω' (Sum.inr (ballCutIdx hs hM1 centers hcov (radOf ω') v))
            have hlv' : lv' = lv := by
              dsimp [lv', lv, ω']
              rw [hrad_eq]
              have hne_sum : (Sum.inr jv : Fin n ⊕ Fin n) ≠ Sum.inr j₀ :=
                fun h ↦ hjv_ne (Sum.inr.inj h)
              exact Function.update_of_ne hne_sum ℓ ω
            change (lv'.1 : ℝ) / L * τ_i *
              (truncClusterDist hs hM1 β centers hcov (radOf ω') v / (β * s)) = _
            rw [hlv', hrad_eq, truncClusterDist_eq_of_isBallPadded hs hM1 centers hcov hpv,
              div_self hbs_ne, mul_one]
          dsimp [BadDiff]
          rw [hsc_u, hsc_v]
          have hring : (ℓ.1 : ℝ) / (L : ℝ) * τ_i - (lv.1 : ℝ) / (L : ℝ) * τ_i + S₀ =
              (ℓ.1 : ℝ) / (L : ℝ) * τ_i + c := by dsimp [c]; ring
          rw [hring]
        have hsum_congr : (∑ ℓ : ScaleFiber M L n (Sum.inr j₀),
            if BadDiff (Function.update ω (Sum.inr j₀) ℓ) then w (Sum.inr j₀) ℓ else 0) =
            ∑ ℓ : Fin L, if |(ℓ.1 : ℝ) / (L : ℝ) * τ_i + c| < 4 * τ * τ_i then
              1 / (L : ℝ) else 0 := by
          dsimp [ScaleFiber, w, scaleFiberWeight]
          refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
          simp [hupd_iff ℓ]
        rw [hsum_congr]
        exact uniform_label_antiConcentration hL1 hτ0 hτ_i hL_tau c
    have hprob_le1 : weightedPiProb w (fun ω ↦ PadU ω ∧ PadV ω) ≤ 1 := by
      simpa [weightedPiProb_true hw] using
        weightedPiProb_mono hw (Q := fun _ ↦ True) (fun _ _ ↦ trivial)
    calc weightedPiProb w (fun ω ↦ BadDiff ω ∧ PadU ω ∧ PadV ω)
        = ∑ j₀ : Fin n, weightedPiProb w (fun ω ↦ BadDiff ω ∧ Qj j₀ ω) := hdecomp
      _ ≤ ∑ j₀ : Fin n, 9 * τ * weightedPiProb w (Qj j₀) :=
          Finset.sum_le_sum fun j₀ _ ↦ hQj_bound j₀
      _ = 9 * τ * ∑ j₀ : Fin n, weightedPiProb w (Qj j₀) := (Finset.mul_sum _ _ _).symm
      _ = 9 * τ * weightedPiProb w (fun ω ↦ PadU ω ∧ PadV ω) := by rw [hsum_Qj]
      _ ≤ 9 * τ * 1 := mul_le_mul_of_nonneg_left hprob_le1 (by positivity)
      _ = 9 * τ := mul_one _
  have himp_union : ∀ ω, BadDiff ω → (¬ PadU ω ∨ ¬ PadV ω) ∨ (BadDiff ω ∧ PadU ω ∧ PadV ω) := by
    intro ω hbad
    by_cases hpu : PadU ω
    · by_cases hpv : PadV ω
      · exact Or.inr ⟨hbad, hpu, hpv⟩
      · exact Or.inl (Or.inr hpv)
    · exact Or.inl (Or.inl hpu)
  have hor1 := weightedPiProb_or_le hw (fun ω ↦ ¬ PadU ω ∨ ¬ PadV ω)
    (fun ω ↦ BadDiff ω ∧ PadU ω ∧ PadV ω)
  have hor2 := weightedPiProb_or_le hw (fun ω ↦ ¬ PadU ω) (fun ω ↦ ¬ PadV ω)
  have hmono := weightedPiProb_mono hw himp_union
  linarith

end TruncatedScaleCoord

end Metric.NaorNeiman
