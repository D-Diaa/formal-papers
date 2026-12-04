/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Sphere.SphericalPartition.CubeChart
public import PaperLib.Geometry.Sphere.SphericalPartition.PeanoCurve

import PaperLib.Geometry.Sphere.SphericalPartition.PeanoBox

/-!
# Voinov's Prescribed-Measure Spherical Partition Theorem

Constructs an explicit cyclic corner-to-corner chain of `4 * (m + 1)` congruent oriented half-face
boxes on `[-1, 1]^(m + 1)` projecting radially onto the unit sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1` equipped with
`TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 1)))`, refines each box via
the recursive $3^m$-fold triadic Gray-code Peano subdivision `peanoSubdivide`, instantiates
`PaperLib.MeasureTheory.IsChainedCellFamily`, and proves Voinov's two-sided optimal diameter theorem
for prescribed-measure partitions of $\mathbb{S}^{d-1}$ ($d \ge 2$).

## Main declarations

* `PaperLib.MeasureTheory.spherePeanoCells`: level-`k` Peano subdivision cell list of length
  `4 * (m + 1) * (3 ^ m) ^ k` on `Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1`.
* `PaperLib.MeasureTheory.isChainedCellFamily_spherePeanoCells`: for `1 ≤ m`, `spherePeanoCells m`
  satisfies `IsChainedCellFamily` with `D₀ = 4 * Real.sqrt m`,
  `c₀ = cubeFaceMeasureLowerConst m * (2 : ℝ) ^ (m - 1)`, and
  `C₀ = cubeFaceMeasureUpperConst m * (2 : ℝ) ^ (m - 1)`.
* `PaperLib.MeasureTheory.exists_prescribed_measure_spherical_partition`: for every `2 ≤ d`, there
  exist dimensional constants `0 < c ≤ C` such that every positive probability vector
  `ℓ : Fin n → ℝ` (`1 ≤ n`, `∑ k, ℓ k = 1`) admits a measurable pairwise disjoint partition
  `V : Fin n → Set S^{d-1}` with `σ.real (V k) = ℓ k` and
  `c * (ℓ k) ^ (1 / (d - 1)) ≤ Metric.diam (V k) ≤ C * (ℓ k) ^ (1 / (d - 1))`.
* `PaperLib.MeasureTheory.exists_prescribed_measure_spherical_partition_upper`: upper-bound form of
  Voinov's prescribed-measure spherical partition theorem.
* `PaperLib.MeasureTheory.exists_equal_measure_spherical_partition`: specialization to equal-measure
  partitions (`ℓ k = 1 / n`).
* `PaperLib.MeasureTheory.sphericalPartition_circle_sanity`,
  `PaperLib.MeasureTheory.sphericalPartition_twoSphere_sanity`: concrete non-vacuity benchmarks on
  `S¹` and `S²`.
-/

public section

open MeasureTheory Metric Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal

namespace PaperLib.MeasureTheory

section SphericalPeanoChain

private theorem length_flatMap_const {α β : Type*} (xs : List α) (g : α → List β) (L : ℕ)
    (hlen : ∀ x ∈ xs, (g x).length = L) :
    (xs.flatMap g).length = xs.length * L := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      hlen x List.mem_cons_self]
    rw [ih fun y hy ↦ hlen y (List.mem_cons_of_mem x hy), Nat.succ_mul, Nat.add_comm]

private theorem getElem_flatMap_const {α β : Type*} (xs : List α) (g : α → List β) (L : ℕ)
    (hlen : ∀ x ∈ xs, (g x).length = L) {i r : ℕ} (hi : i < xs.length) (hr : r < L)
    (hidx : i * L + r < (xs.flatMap g).length) :
    (xs.flatMap g)[i * L + r]'hidx =
      (g (xs[i]'hi))[r]'(by rw [hlen _ (List.getElem_mem hi)]; exact hr) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    have hxlen : (g x).length = L := hlen x List.mem_cons_self
    cases i with
    | zero =>
      simp only [List.flatMap_cons, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      exact List.getElem_append_left (by omega)
    | succ i =>
      have hge : (g x).length ≤ (i + 1) * L + r := by
        rw [hxlen, Nat.succ_mul]; omega
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      rw [List.getElem_append_right hge]
      have hsub : (i + 1) * L + r - (g x).length = i * L + r := by
        rw [hxlen, Nat.succ_mul]; omega
      simp only [hsub]
      exact ih (fun y hy ↦ hlen y (List.mem_cons_of_mem x hy)) (Nat.lt_of_succ_lt_succ hi) _

private def hypercubeWalkVertex (m q : ℕ) (k : Fin (m + 1)) : ℝ :=
  if q ≤ m + 1 then
    if k.1 < q then 1 else -1
  else
    if k.1 < q - (m + 1) then -1 else 1

private theorem hypercubeWalkVertex_zero (m : ℕ) (k : Fin (m + 1)) :
    hypercubeWalkVertex m 0 k = -1 := by
  simp [hypercubeWalkVertex]

private theorem hypercubeWalkVertex_two_mul (m : ℕ) (k : Fin (m + 1)) :
    hypercubeWalkVertex m (2 * (m + 1)) k = -1 := by
  have hnot : ¬ (2 * (m + 1) ≤ m + 1) := by omega
  have hsub : 2 * (m + 1) - (m + 1) = m + 1 := by omega
  simp [hypercubeWalkVertex, hnot, hsub, k.2]

private theorem hypercubeWalkVertex_mem_pm_one (m q : ℕ) (k : Fin (m + 1)) :
    hypercubeWalkVertex m q k = 1 ∨ hypercubeWalkVertex m q k = -1 := by
  dsimp only [hypercubeWalkVertex]
  split_ifs <;> simp

private def walkFlipCoord (m q : ℕ) : Fin (m + 1) :=
  ⟨q % (m + 1), Nat.mod_lt _ (by omega)⟩

private def walkFaceCoord (m q : ℕ) : Fin (m + 1) :=
  ⟨(q % (m + 1) + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩

private def walkFaceSign (m q : ℕ) : ℝ :=
  hypercubeWalkVertex m q (walkFaceCoord m q)

private theorem walkFaceCoord_ne_walkFlipCoord {m : ℕ} (hm : 1 ≤ m) (q : ℕ) :
    walkFaceCoord m q ≠ walkFlipCoord m q := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [walkFaceCoord, walkFlipCoord] at hv
  set r := q % (m + 1)
  have hr : r < m + 1 := Nat.mod_lt q (by omega)
  by_cases hr1 : r + 1 < m + 1
  · rw [Nat.mod_eq_of_lt hr1] at hv; omega
  · have hrm : r = m := by omega
    rw [hrm, Nat.mod_self] at hv
    omega

private theorem walkFaceSign_mem_pm_one (m q : ℕ) :
    walkFaceSign m q = 1 ∨ walkFaceSign m q = -1 :=
  hypercubeWalkVertex_mem_pm_one m q _

private theorem hypercubeWalkVertex_succ_of_ne {m q : ℕ} (hq : q < 2 * (m + 1))
    {k : Fin (m + 1)} (hk : k ≠ walkFlipCoord m q) :
    hypercubeWalkVertex m (q + 1) k = hypercubeWalkVertex m q k := by
  have hkne : k.1 ≠ q % (m + 1) := fun h ↦ hk (Fin.ext h)
  dsimp only [hypercubeWalkVertex]
  rcases lt_trichotomy q (m + 1) with hlt | rfl | hgt
  · have hkne' : k.1 ≠ q := by rw [← Nat.mod_eq_of_lt hlt]; exact hkne
    split_ifs <;> first | rfl | omega
  · have hkne' : k.1 ≠ 0 := by rw [← Nat.mod_self (m + 1)]; exact hkne
    have hk2 := k.2
    split_ifs <;> first | rfl | omega
  · have hmod : q % (m + 1) = q - (m + 1) := by
      have hdecomp : q = (q - (m + 1)) + (m + 1) := by omega
      conv_lhs => rw [hdecomp]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hkne' : k.1 ≠ q - (m + 1) := by rw [← hmod]; exact hkne
    split_ifs <;> first | rfl | omega

private theorem hypercubeWalkVertex_flip_eq_neg {m q : ℕ} (hq : q < 2 * (m + 1)) :
    hypercubeWalkVertex m (q + 1) (walkFlipCoord m q) =
      -hypercubeWalkVertex m q (walkFlipCoord m q) := by
  have hflip : (walkFlipCoord m q).1 = q % (m + 1) := rfl
  dsimp only [hypercubeWalkVertex]
  rcases lt_trichotomy q (m + 1) with hlt | rfl | hgt
  · have hmod : (walkFlipCoord m q).1 = q := hflip.trans (Nat.mod_eq_of_lt hlt)
    split_ifs <;> norm_num <;> omega
  · have hmod : (walkFlipCoord m (m + 1)).1 = 0 := hflip.trans (Nat.mod_self (m + 1))
    split_ifs <;> norm_num <;> omega
  · have hmod : (walkFlipCoord m q).1 = q - (m + 1) := by
      rw [hflip]
      have hdecomp : q = (q - (m + 1)) + (m + 1) := by omega
      conv_lhs => rw [hdecomp]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    split_ifs <;> norm_num <;> omega

private theorem walkFaceSign_add_succ_ne {m : ℕ} (hm : 1 ≤ m) {r : ℕ} (hr : r < m + 1) :
    walkFaceSign m r ≠ walkFaceSign m ((m + 1) + r) := by
  have hc1 : (walkFaceCoord m r).1 = (r + 1) % (m + 1) := by
    dsimp only [walkFaceCoord]; rw [Nat.mod_eq_of_lt hr]
  have hc2 : (walkFaceCoord m ((m + 1) + r)).1 = (r + 1) % (m + 1) := by
    dsimp only [walkFaceCoord]
    rw [Nat.add_comm (m + 1) r, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  dsimp only [walkFaceSign, hypercubeWalkVertex]
  by_cases hrm : r = m
  · have hmod0 : (r + 1) % (m + 1) = 0 := by rw [hrm, Nat.mod_self]
    split_ifs <;> norm_num <;> omega
  · have hmod_lt : (r + 1) % (m + 1) = r + 1 := Nat.mod_eq_of_lt (by omega)
    split_ifs <;> norm_num <;> omega

private theorem surjective_walkFace {m : ℕ} (hm : 1 ≤ m) (i : Fin (m + 1))
    {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ∃ q < 2 * (m + 1), walkFaceCoord m q = i ∧ walkFaceSign m q = s := by
  by_cases hi0 : i.1 = 0
  · have hmod_m : (walkFaceCoord m m).1 = 0 := by
      dsimp only [walkFaceCoord]
      rw [Nat.mod_eq_of_lt (a := m) (b := m + 1) (by omega), Nat.mod_self]
    have hmod_mm : (walkFaceCoord m ((m + 1) + m)).1 = 0 := by
      dsimp only [walkFaceCoord]
      rw [Nat.add_comm (m + 1) m, Nat.add_mod_right,
        Nat.mod_eq_of_lt (a := m) (b := m + 1) (by omega), Nat.mod_self]
    rcases hs with rfl | rfl
    · refine ⟨m, by omega, Fin.ext (hmod_m.trans hi0.symm), ?_⟩
      dsimp only [walkFaceSign, hypercubeWalkVertex]
      split_ifs <;> simp_all
    · refine ⟨(m + 1) + m, by omega, Fin.ext (hmod_mm.trans hi0.symm), ?_⟩
      dsimp only [walkFaceSign, hypercubeWalkVertex]
      split_ifs <;> simp_all
  · let t := i.1 - 1
    have ht_lt : t < m := by omega
    have hi_mod : (walkFaceCoord m t).1 = i.1 := by
      dsimp only [walkFaceCoord]
      rw [Nat.mod_eq_of_lt (a := t) (b := m + 1) (by omega)]
      have ht1 : t + 1 = i.1 := by omega
      rw [ht1, Nat.mod_eq_of_lt i.2]
    have hi_mod2 : (walkFaceCoord m ((m + 1) + t)).1 = i.1 := by
      dsimp only [walkFaceCoord]
      rw [Nat.add_comm (m + 1) t, Nat.add_mod_right,
        Nat.mod_eq_of_lt (a := t) (b := m + 1) (by omega)]
      have ht1 : t + 1 = i.1 := by omega
      rw [ht1, Nat.mod_eq_of_lt i.2]
    rcases hs with rfl | rfl
    · refine ⟨(m + 1) + t, by omega, Fin.ext hi_mod2, ?_⟩
      dsimp only [walkFaceSign, hypercubeWalkVertex]
      split_ifs <;> simp_all <;> omega
    · refine ⟨t, by omega, Fin.ext hi_mod, ?_⟩
      dsimp only [walkFaceSign, hypercubeWalkVertex]
      split_ifs <;> simp_all <;> omega

private structure SphereHalfFaceBox (m : ℕ) where
  face : Fin (m + 1)
  sign : ℝ
  hsign : sign = 1 ∨ sign = -1
  box : (Fin m → ℝ) × (Fin m → ℝ)

private noncomputable def walkHalfFacePair {m : ℕ} (hm : 1 ≤ m) (q : ℕ) :
    SphereHalfFaceBox m × SphereHalfFaceBox m :=
  let i := walkFaceCoord m q
  let s := walkFaceSign m q
  let hs := walkFaceSign_mem_pm_one m q
  let j₀ : Fin m :=
    (Fin.exists_succAbove_eq (walkFaceCoord_ne_walkFlipCoord hm q).symm).choose
  let uA : Fin m → ℝ := fun j ↦ hypercubeWalkVertex m q (i.succAbove j)
  let vA : Fin m → ℝ := fun j ↦ if j = j₀ then 0 else -uA j
  let vB : Fin m → ℝ := fun j ↦ hypercubeWalkVertex m (q + 1) (i.succAbove j)
  (⟨i, s, hs, (uA, vA)⟩, ⟨i, s, hs, (vA, vB)⟩)

private theorem walkHalfFacePair_fst_embed {m : ℕ} (hm : 1 ≤ m) (q : ℕ) :
    let b := (walkHalfFacePair hm q).1
    cubeFaceEmbed b.face b.sign b.box.1 =
      (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (hypercubeWalkVertex m q) := by
  dsimp only [walkHalfFacePair]
  ext k
  refine (walkFaceCoord m q).succAboveCases ?_ (fun j ↦ ?_) k
  · simp [walkFaceSign]
  · simp

private theorem walkHalfFacePair_mid_embed {m : ℕ} (hm : 1 ≤ m) (q : ℕ) :
    let p := walkHalfFacePair hm q
    cubeFaceEmbed p.1.face p.1.sign p.1.box.2 =
      cubeFaceEmbed p.2.face p.2.sign p.2.box.1 := rfl

private theorem walkHalfFacePair_snd_embed {m : ℕ} (hm : 1 ≤ m) {q : ℕ} (hq : q < 2 * (m + 1)) :
    let b := (walkHalfFacePair hm q).2
    cubeFaceEmbed b.face b.sign b.box.2 =
      (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (hypercubeWalkVertex m (q + 1)) := by
  dsimp only [walkHalfFacePair]
  ext k
  refine (walkFaceCoord m q).succAboveCases ?_ (fun j ↦ ?_) k
  · simp [walkFaceSign, hypercubeWalkVertex_succ_of_ne hq (walkFaceCoord_ne_walkFlipCoord hm q)]
  · simp

private theorem walkHalfFacePair_box_props {m : ℕ} (hm : 1 ≤ m) {q : ℕ} (hq : q < 2 * (m + 1)) :
    let p := walkHalfFacePair hm q
    orientedBoxSet p.1.box ∪ orientedBoxSet p.2.box = cubeSet m ∧
      Disjoint (orientedBoxOpen p.1.box) (orientedBoxOpen p.2.box) ∧
      (volume : Measure (Fin m → ℝ)).real (orientedBoxSet p.1.box) = (2 : ℝ) ^ (m - 1) ∧
      (volume : Measure (Fin m → ℝ)).real (orientedBoxSet p.2.box) = (2 : ℝ) ^ (m - 1) ∧
      Metric.diam (orientedBoxSet p.1.box) ≤ 2 ∧
      Metric.diam (orientedBoxSet p.2.box) ≤ 2 := by
  dsimp only [walkHalfFacePair]
  set i := walkFaceCoord m q
  set kt := walkFlipCoord m q
  let j₀ : Fin m :=
    (Fin.exists_succAbove_eq (walkFaceCoord_ne_walkFlipCoord hm q).symm).choose
  have hj₀ : i.succAbove j₀ = kt :=
    (Fin.exists_succAbove_eq (walkFaceCoord_ne_walkFlipCoord hm q).symm).choose_spec
  set uA : Fin m → ℝ := fun j ↦ hypercubeWalkVertex m q (i.succAbove j)
  set vA : Fin m → ℝ := fun j ↦ if j = j₀ then 0 else -uA j
  set vB : Fin m → ℝ := fun j ↦ hypercubeWalkVertex m (q + 1) (i.succAbove j)
  have huA_pm : ∀ j, uA j = 1 ∨ uA j = -1 := fun j ↦
    hypercubeWalkVertex_mem_pm_one m q (i.succAbove j)
  have hvA_j₀ : vA j₀ = 0 := by simp [vA]
  have hvA_ne : ∀ j, j ≠ j₀ → vA j = -uA j := fun j hj ↦ by simp [vA, hj]
  have hvB_j₀ : vB j₀ = -uA j₀ := by
    dsimp only [vB, uA]
    rw [hj₀]
    exact hypercubeWalkVertex_flip_eq_neg hq
  have hvB_ne : ∀ j, j ≠ j₀ → vB j = uA j := fun j hj ↦ by
    dsimp only [vB, uA]
    refine hypercubeWalkVertex_succ_of_ne hq ?_
    intro heq
    exact hj (i.succAbove_right_injective (heq.trans hj₀.symm))
  have h1_j₀ : |vA j₀ - uA j₀| = 1 := by
    rw [hvA_j₀, zero_sub, abs_neg]
    rcases huA_pm j₀ with h | h <;> simp [h]
  have h1_ne : ∀ j, j ≠ j₀ → |vA j - uA j| = 2 := fun j hj ↦ by
    rw [hvA_ne j hj]
    rcases huA_pm j with h | h <;> norm_num [h]
  have h2_j₀ : |vB j₀ - vA j₀| = 1 := by
    rw [hvA_j₀, sub_zero, hvB_j₀, abs_neg]
    rcases huA_pm j₀ with h | h <;> simp [h]
  have h2_ne : ∀ j, j ≠ j₀ → |vB j - vA j| = 2 := fun j hj ↦ by
    rw [hvA_ne j hj, hvB_ne j hj]
    rcases huA_pm j with h | h <;> norm_num [h]
  have huIcc_ne : ∀ j, j ≠ j₀ → uIcc (uA j) (-uA j) = Icc (-1 : ℝ) 1 := fun j _ ↦ by
    rcases huA_pm j with h | h
    · rw [h, uIcc_of_ge (by norm_num)]
    · rw [h, neg_neg, uIcc_of_le (by norm_num)]
  have hvol_formula : ∀ p : (Fin m → ℝ) × (Fin m → ℝ),
      |p.2 j₀ - p.1 j₀| = 1 → (∀ j, j ≠ j₀ → |p.2 j - p.1 j| = 2) →
      (volume : Measure (Fin m → ℝ)).real (orientedBoxSet p) = (2 : ℝ) ^ (m - 1) := by
    intro p hp0 hpne
    rw [measureReal_def, volume_orientedBoxSet,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀), hp0, ENNReal.ofReal_one, one_mul]
    have hprod : ∏ j ∈ Finset.univ.erase j₀, ENNReal.ofReal |p.2 j - p.1 j| =
        (2 : ℝ≥0∞) ^ (m - 1) := by
      calc ∏ j ∈ Finset.univ.erase j₀, ENNReal.ofReal |p.2 j - p.1 j|
          = ∏ _j ∈ Finset.univ.erase j₀, (2 : ℝ≥0∞) := by
              refine Finset.prod_congr rfl fun j hj ↦ ?_
              rw [hpne j (Finset.ne_of_mem_erase hj)]
              norm_num
        _ = (2 : ℝ≥0∞) ^ (Finset.univ.erase j₀).card := Finset.prod_const _
        _ = (2 : ℝ≥0∞) ^ (m - 1) := by simp
    rw [hprod, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  refine ⟨?_, ?_, hvol_formula (uA, vA) h1_j₀ h1_ne, hvol_formula (vA, vB) h2_j₀ h2_ne, ?_, ?_⟩
  · ext w
    simp only [mem_union, mem_orientedBoxSet_iff, mem_cubeSet]
    constructor
    · rintro (hw | hw) j
      · by_cases hj : j = j₀
        · subst j
          have hmem : w j₀ ∈ uIcc (uA j₀) (vA j₀) := hw j₀
          rw [hvA_j₀] at hmem
          rcases huA_pm j₀ with h | h
          · rw [h, uIcc_of_ge (by norm_num)] at hmem
            exact ⟨by linarith [hmem.1], hmem.2⟩
          · rw [h, uIcc_of_le (by norm_num)] at hmem
            exact ⟨hmem.1, by linarith [hmem.2]⟩
        · have hmem : w j ∈ uIcc (uA j) (vA j) := hw j
          rw [hvA_ne j hj, huIcc_ne j hj] at hmem
          exact hmem
      · by_cases hj : j = j₀
        · subst j
          have hmem : w j₀ ∈ uIcc (vA j₀) (vB j₀) := hw j₀
          rw [hvA_j₀, hvB_j₀] at hmem
          rcases huA_pm j₀ with h | h
          · rw [h, uIcc_of_ge (by norm_num)] at hmem
            exact ⟨hmem.1, by linarith [hmem.2]⟩
          · rw [h, neg_neg, uIcc_of_le (by norm_num)] at hmem
            exact ⟨by linarith [hmem.1], hmem.2⟩
        · have hmem : w j ∈ uIcc (vA j) (vB j) := hw j
          rw [hvA_ne j hj, hvB_ne j hj, uIcc_comm, huIcc_ne j hj] at hmem
          exact hmem
    · intro hw
      rcases huA_pm j₀ with h0 | h0
      · by_cases hw0 : 0 ≤ w j₀
        · left
          intro j
          by_cases hj : j = j₀
          · subst j
            rw [hvA_j₀, h0, uIcc_of_ge (by norm_num)]
            exact ⟨hw0, (hw j₀).2⟩
          · rw [hvA_ne j hj, huIcc_ne j hj]
            exact hw j
        · right
          intro j
          by_cases hj : j = j₀
          · subst j
            rw [hvA_j₀, hvB_j₀, h0, uIcc_of_ge (by norm_num)]
            exact ⟨(hw j₀).1, by linarith⟩
          · rw [hvA_ne j hj, hvB_ne j hj, uIcc_comm, huIcc_ne j hj]
            exact hw j
      · by_cases hw0 : w j₀ ≤ 0
        · left
          intro j
          by_cases hj : j = j₀
          · subst j
            rw [hvA_j₀, h0, uIcc_of_le (by norm_num)]
            exact ⟨(hw j₀).1, hw0⟩
          · rw [hvA_ne j hj, huIcc_ne j hj]
            exact hw j
        · right
          intro j
          by_cases hj : j = j₀
          · subst j
            rw [hvA_j₀, hvB_j₀, h0, neg_neg, uIcc_of_le (by norm_num)]
            exact ⟨by linarith, (hw j₀).2⟩
          · rw [hvA_ne j hj, hvB_ne j hj, uIcc_comm, huIcc_ne j hj]
            exact hw j
  · rw [Set.disjoint_left]
    intro w hw1 hw2
    have h1 : w j₀ ∈ uIoo (uA j₀) (vA j₀) := mem_orientedBoxOpen_iff.mp hw1 j₀
    have h2 : w j₀ ∈ uIoo (vA j₀) (vB j₀) := mem_orientedBoxOpen_iff.mp hw2 j₀
    rw [hvA_j₀] at h1 h2
    rw [hvB_j₀] at h2
    rcases huA_pm j₀ with h | h
    · rw [h, uIoo_of_ge (by norm_num)] at h1 h2
      linarith [h1.1, h2.2]
    · rw [h, uIoo_of_le (by norm_num)] at h1
      rw [h, neg_neg, uIoo_of_le (by norm_num)] at h2
      linarith [h1.2, h2.1]
  · refine diam_orientedBoxSet_le (uA, vA) (by norm_num) fun j ↦ ?_
    by_cases hj : j = j₀
    · subst j; rw [h1_j₀]; norm_num
    · rw [h1_ne j hj]
  · refine diam_orientedBoxSet_le (vA, vB) (by norm_num) fun j ↦ ?_
    by_cases hj : j = j₀
    · subst j; rw [h2_j₀]; norm_num
    · rw [h2_ne j hj]

private noncomputable def sphereHalfFaceBoxes {m : ℕ} (hm : 1 ≤ m) :
    ℕ → List (SphereHalfFaceBox m)
  | 0 =>
      (List.range (2 * (m + 1))).flatMap fun q ↦
        [(walkHalfFacePair hm q).1, (walkHalfFacePair hm q).2]
  | k + 1 =>
      (sphereHalfFaceBoxes hm k).flatMap fun b ↦
        (peanoSubdivide m b.box).map fun q ↦ ⟨b.face, b.sign, b.hsign, q⟩

private theorem length_sphereHalfFaceBoxes_zero {m : ℕ} (hm : 1 ≤ m) :
    (sphereHalfFaceBoxes hm 0).length = 4 * (m + 1) := by
  dsimp only [sphereHalfFaceBoxes]
  rw [length_flatMap_const _ _ 2 (fun _ _ ↦ rfl), List.length_range]
  ring

private theorem length_sphereHalfFaceBoxes {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (sphereHalfFaceBoxes hm k).length = 4 * (m + 1) * (3 ^ m) ^ k := by
  induction k with
  | zero => simp [length_sphereHalfFaceBoxes_zero hm]
  | succ k ih =>
    dsimp only [sphereHalfFaceBoxes]
    rw [length_flatMap_const _ _ (3 ^ m) (fun b _ ↦ by simp [length_peanoSubdivide]), ih, pow_succ]
    ring

private theorem sphereHalfFaceBoxes_zero_getElem_even {m : ℕ} (hm : 1 ≤ m) {q : ℕ}
    (hq : q < 2 * (m + 1)) (hidx : q * 2 + 0 < (sphereHalfFaceBoxes hm 0).length) :
    (sphereHalfFaceBoxes hm 0)[q * 2 + 0]'hidx = (walkHalfFacePair hm q).1 :=
  (getElem_flatMap_const (List.range (2 * (m + 1)))
    (fun q ↦ [(walkHalfFacePair hm q).1, (walkHalfFacePair hm q).2])
    2 (fun _ _ ↦ rfl) (by simpa using hq) (by norm_num) hidx).trans (by simp)

private theorem sphereHalfFaceBoxes_zero_getElem_odd {m : ℕ} (hm : 1 ≤ m) {q : ℕ}
    (hq : q < 2 * (m + 1)) (hidx : q * 2 + 1 < (sphereHalfFaceBoxes hm 0).length) :
    (sphereHalfFaceBoxes hm 0)[q * 2 + 1]'hidx = (walkHalfFacePair hm q).2 :=
  (getElem_flatMap_const (List.range (2 * (m + 1)))
    (fun q ↦ [(walkHalfFacePair hm q).1, (walkHalfFacePair hm q).2])
    2 (fun _ _ ↦ rfl) (by simpa using hq) (by norm_num) hidx).trans (by simp)

private theorem sphereHalfFaceBoxes_zero_invariants {m : ℕ} (hm : 1 ≤ m) :
    (∀ idx (hidx : idx < (sphereHalfFaceBoxes hm 0).length),
      let b := (sphereHalfFaceBoxes hm 0)[idx]'hidx
      orientedBoxSet b.box ⊆ cubeSet m ∧
      (volume : Measure (Fin m → ℝ)).real (orientedBoxSet b.box) = (2 : ℝ) ^ (m - 1) ∧
      Metric.diam (orientedBoxSet b.box) ≤ 2) ∧
    (∀ idx (hidx : idx + 1 < (sphereHalfFaceBoxes hm 0).length),
      let b₁ := (sphereHalfFaceBoxes hm 0)[idx]'(Nat.lt_of_succ_lt hidx)
      let b₂ := (sphereHalfFaceBoxes hm 0)[idx + 1]'hidx
      cubeFaceEmbed b₁.face b₁.sign b₁.box.2 = cubeFaceEmbed b₂.face b₂.sign b₂.box.1) ∧
    (let b_last := (sphereHalfFaceBoxes hm 0)[4 * (m + 1) - 1]'(by
        rw [length_sphereHalfFaceBoxes_zero hm]; omega)
     let b_zero := (sphereHalfFaceBoxes hm 0)[0]'(by
        rw [length_sphereHalfFaceBoxes_zero hm]; omega)
     cubeFaceEmbed b_last.face b_last.sign b_last.box.2 =
       cubeFaceEmbed b_zero.face b_zero.sign b_zero.box.1) := by
  have hlen0 := length_sphereHalfFaceBoxes_zero hm
  refine ⟨?_, ?_, ?_⟩
  · intro idx hidx
    have hq : idx / 2 < 2 * (m + 1) := by omega
    have hprops := walkHalfFacePair_box_props hm hq
    rcases Nat.mod_two_eq_zero_or_one idx with hmod | hmod
    · have heq : (sphereHalfFaceBoxes hm 0)[idx]'hidx = (walkHalfFacePair hm (idx / 2)).1 := by
        have hidx' : idx / 2 * 2 + 0 = idx := by omega
        simpa [hidx'] using sphereHalfFaceBoxes_zero_getElem_even hm hq (hidx'.symm ▸ hidx)
      dsimp only
      rw [heq]
      exact ⟨hprops.1 ▸ subset_union_left, hprops.2.2.1, hprops.2.2.2.2.1⟩
    · have heq : (sphereHalfFaceBoxes hm 0)[idx]'hidx = (walkHalfFacePair hm (idx / 2)).2 := by
        have hidx' : idx / 2 * 2 + 1 = idx := by omega
        simpa [hidx'] using sphereHalfFaceBoxes_zero_getElem_odd hm hq (hidx'.symm ▸ hidx)
      dsimp only
      rw [heq]
      exact ⟨hprops.1 ▸ subset_union_right, hprops.2.2.2.1, hprops.2.2.2.2.2⟩
  · intro idx hidx
    have hq : idx / 2 < 2 * (m + 1) := by omega
    rcases Nat.mod_two_eq_zero_or_one idx with hmod | hmod
    · have h0 : idx / 2 * 2 + 0 = idx := by omega
      have h1 : idx / 2 * 2 + 1 = idx + 1 := by omega
      dsimp only
      have hb1 : (sphereHalfFaceBoxes hm 0)[idx]'(Nat.lt_of_succ_lt hidx) =
          (walkHalfFacePair hm (idx / 2)).1 := by
        simpa [h0] using
          sphereHalfFaceBoxes_zero_getElem_even hm hq (h0.symm ▸ Nat.lt_of_succ_lt hidx)
      have hb2 : (sphereHalfFaceBoxes hm 0)[idx + 1]'hidx =
          (walkHalfFacePair hm (idx / 2)).2 := by
        simpa [h1] using sphereHalfFaceBoxes_zero_getElem_odd hm hq (h1.symm ▸ hidx)
      rw [hb1, hb2]
      exact walkHalfFacePair_mid_embed hm (idx / 2)
    · have h1 : idx / 2 * 2 + 1 = idx := by omega
      have h2 : (idx / 2 + 1) * 2 + 0 = idx + 1 := by omega
      have hq1 : idx / 2 + 1 < 2 * (m + 1) := by omega
      dsimp only
      have hb1 : (sphereHalfFaceBoxes hm 0)[idx]'(Nat.lt_of_succ_lt hidx) =
          (walkHalfFacePair hm (idx / 2)).2 := by
        simpa [h1] using
          sphereHalfFaceBoxes_zero_getElem_odd hm hq (h1.symm ▸ Nat.lt_of_succ_lt hidx)
      have hb2 : (sphereHalfFaceBoxes hm 0)[idx + 1]'hidx =
          (walkHalfFacePair hm (idx / 2 + 1)).1 := by
        simpa [h2] using sphereHalfFaceBoxes_zero_getElem_even hm hq1 (h2.symm ▸ hidx)
      rw [hb1, hb2, walkHalfFacePair_snd_embed hm hq, walkHalfFacePair_fst_embed hm (idx / 2 + 1)]
  · dsimp only
    have hlast_idx : (2 * (m + 1) - 1) * 2 + 1 = 4 * (m + 1) - 1 := by omega
    have h0_idx : 0 * 2 + 0 = 0 := by omega
    have hblast : (sphereHalfFaceBoxes hm 0)[4 * (m + 1) - 1]'(by rw [hlen0]; omega) =
        (walkHalfFacePair hm (2 * (m + 1) - 1)).2 := by
      have h := sphereHalfFaceBoxes_zero_getElem_odd hm (q := 2 * (m + 1) - 1) (by omega)
        (by rw [hlen0]; omega)
      simpa [hlast_idx] using h
    have hb0 : (sphereHalfFaceBoxes hm 0)[0]'(by rw [hlen0]; omega) =
        (walkHalfFacePair hm 0).1 := by
      have h := sphereHalfFaceBoxes_zero_getElem_even hm (q := 0) (by omega) (by rw [hlen0]; omega)
      simpa [h0_idx] using h
    rw [hblast, hb0, walkHalfFacePair_snd_embed hm (by omega), walkHalfFacePair_fst_embed hm 0]
    have hstep : 2 * (m + 1) - 1 + 1 = 2 * (m + 1) := by omega
    rw [hstep]
    ext k
    simp [hypercubeWalkVertex_two_mul, hypercubeWalkVertex_zero]

private theorem sphereHalfFaceBoxes_invariants {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (∀ idx (hidx : idx < (sphereHalfFaceBoxes hm k).length),
      let b := (sphereHalfFaceBoxes hm k)[idx]'hidx
      orientedBoxSet b.box ⊆ cubeSet m ∧
      (volume : Measure (Fin m → ℝ)).real (orientedBoxSet b.box) =
        (2 : ℝ) ^ (m - 1) / ((3 ^ m : ℝ) ^ k) ∧
      Metric.diam (orientedBoxSet b.box) ≤ 2 / (3 ^ k : ℝ)) ∧
    (∀ idx (hidx : idx + 1 < (sphereHalfFaceBoxes hm k).length),
      let b₁ := (sphereHalfFaceBoxes hm k)[idx]'(Nat.lt_of_succ_lt hidx)
      let b₂ := (sphereHalfFaceBoxes hm k)[idx + 1]'hidx
      cubeFaceEmbed b₁.face b₁.sign b₁.box.2 = cubeFaceEmbed b₂.face b₂.sign b₂.box.1) ∧
    (let b_last := (sphereHalfFaceBoxes hm k)[(sphereHalfFaceBoxes hm k).length - 1]'(by
        rw [length_sphereHalfFaceBoxes hm]
        exact Nat.sub_lt (Nat.mul_pos (by omega) (by positivity)) Nat.one_pos)
     let b_zero := (sphereHalfFaceBoxes hm k)[0]'(by
        rw [length_sphereHalfFaceBoxes hm]; positivity)
     cubeFaceEmbed b_last.face b_last.sign b_last.box.2 =
       cubeFaceEmbed b_zero.face b_zero.sign b_zero.box.1) ∧
    (∀ idx₁ idx₂ (h₁ : idx₁ < (sphereHalfFaceBoxes hm k).length)
      (h₂ : idx₂ < (sphereHalfFaceBoxes hm k).length), idx₁ ≠ idx₂ →
      let b₁ := (sphereHalfFaceBoxes hm k)[idx₁]'h₁
      let b₂ := (sphereHalfFaceBoxes hm k)[idx₂]'h₂
      uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 1)))
        ((cubeFaceSphereMap b₁.face b₁.hsign '' orientedBoxSet b₁.box) ∩
          (cubeFaceSphereMap b₂.face b₂.hsign '' orientedBoxSet b₂.box)) = 0) := by
  induction k with
  | zero =>
    have h0 := sphereHalfFaceBoxes_zero_invariants hm
    have hlen0 := length_sphereHalfFaceBoxes_zero hm
    refine ⟨?_, h0.2.1, ?_, ?_⟩
    · intro idx hidx
      simpa using h0.1 idx hidx
    · simpa [hlen0] using h0.2.2
    · intro idx₁ idx₂ h₁ h₂ hne
      set b₁ := (sphereHalfFaceBoxes hm 0)[idx₁]'h₁
      set b₂ := (sphereHalfFaceBoxes hm 0)[idx₂]'h₂
      have hq₁ : idx₁ / 2 < 2 * (m + 1) := by omega
      have hq₂ : idx₂ / 2 < 2 * (m + 1) := by omega
      by_cases hqeq : idx₁ / 2 = idx₂ / 2
      · set q := idx₁ / 2
        have hbit_ne : idx₁ % 2 ≠ idx₂ % 2 := by omega
        have hp := walkHalfFacePair_box_props hm hq₁
        have hdisj : Disjoint (orientedBoxOpen b₁.box) (orientedBoxOpen b₂.box) := by
          rcases Nat.mod_two_eq_zero_or_one idx₁ with hm1 | hm1 <;>
            rcases Nat.mod_two_eq_zero_or_one idx₂ with hm2 | hm2
          · omega
          · have e1 : q * 2 + 0 = idx₁ := by omega
            have e2 : q * 2 + 1 = idx₂ := by omega
            have hb1 : b₁ = (walkHalfFacePair hm q).1 := by
              simpa [b₁, e1] using sphereHalfFaceBoxes_zero_getElem_even hm hq₁ (e1.symm ▸ h₁)
            have hb2 : b₂ = (walkHalfFacePair hm q).2 := by
              simpa [b₂, e2] using sphereHalfFaceBoxes_zero_getElem_odd hm hq₁ (e2.symm ▸ h₂)
            rw [hb1, hb2]; exact hp.2.1
          · have e1 : q * 2 + 1 = idx₁ := by omega
            have e2 : q * 2 + 0 = idx₂ := by omega
            have hb1 : b₁ = (walkHalfFacePair hm q).2 := by
              simpa [b₁, e1] using sphereHalfFaceBoxes_zero_getElem_odd hm hq₁ (e1.symm ▸ h₁)
            have hb2 : b₂ = (walkHalfFacePair hm q).1 := by
              simpa [b₂, e2] using sphereHalfFaceBoxes_zero_getElem_even hm hq₁ (e2.symm ▸ h₂)
            rw [hb1, hb2]; exact hp.2.1.symm
          · omega
        have hface_eq : b₁.face = b₂.face ∧ b₁.sign = b₂.sign := by
          rcases Nat.mod_two_eq_zero_or_one idx₁ with hm1 | hm1 <;>
            rcases Nat.mod_two_eq_zero_or_one idx₂ with hm2 | hm2
          · omega
          · have e1 : q * 2 + 0 = idx₁ := by omega
            have e2 : q * 2 + 1 = idx₂ := by omega
            have hb1 : b₁ = (walkHalfFacePair hm q).1 := by
              simpa [b₁, e1] using sphereHalfFaceBoxes_zero_getElem_even hm hq₁ (e1.symm ▸ h₁)
            have hb2 : b₂ = (walkHalfFacePair hm q).2 := by
              simpa [b₂, e2] using sphereHalfFaceBoxes_zero_getElem_odd hm hq₁ (e2.symm ▸ h₂)
            rw [hb1, hb2]; exact ⟨rfl, rfl⟩
          · have e1 : q * 2 + 1 = idx₁ := by omega
            have e2 : q * 2 + 0 = idx₂ := by omega
            have hb1 : b₁ = (walkHalfFacePair hm q).2 := by
              simpa [b₁, e1] using sphereHalfFaceBoxes_zero_getElem_odd hm hq₁ (e1.symm ▸ h₁)
            have hb2 : b₂ = (walkHalfFacePair hm q).1 := by
              simpa [b₂, e2] using sphereHalfFaceBoxes_zero_getElem_even hm hq₁ (e2.symm ▸ h₂)
            rw [hb1, hb2]; exact ⟨rfl, rfl⟩
          · omega
        rcases hface_eq with ⟨hf, hs⟩
        have hmap_congr : ∀ {f₁ f₂ : Fin (m + 1)} {s₁ s₂ : ℝ} (hs₁ : s₁ = 1 ∨ s₁ = -1)
            (hs₂ : s₂ = 1 ∨ s₂ = -1), f₁ = f₂ → s₁ = s₂ →
            cubeFaceSphereMap f₁ hs₁ = cubeFaceSphereMap f₂ hs₂ := by
          rintro f _ s _ hs₁ hs₂ rfl rfl; rfl
        obtain ⟨j, c, hhyp⟩ := orientedBoxSet_inter_subset_hyperplane hdisj
        have hsub : (cubeFaceSphereMap b₁.face b₁.hsign '' orientedBoxSet b₁.box) ∩
              (cubeFaceSphereMap b₂.face b₂.hsign '' orientedBoxSet b₂.box) ⊆
            cubeFaceSphereMap b₁.face b₁.hsign '' {w : Fin m → ℝ | w j = c} := by
          rintro y ⟨⟨w₁, hw₁, rfl⟩, ⟨w₂, hw₂, hy₂⟩⟩
          have hy₂' : cubeFaceSphereMap b₁.face b₁.hsign w₂ =
              cubeFaceSphereMap b₁.face b₁.hsign w₁ := by
            rw [← hmap_congr b₁.hsign b₂.hsign hf hs] at hy₂
            exact hy₂
          obtain rfl := injective_cubeFaceSphereMap b₁.face b₁.hsign hy₂'
          exact ⟨w₂, hhyp ⟨hw₁, hw₂⟩, rfl⟩
        exact measure_mono_null hsub
          (uniformSphereMeasure_cubeFaceSphereMap_coord_eq hm b₁.face b₁.hsign j c)
      · have hface1 : b₁.face = walkFaceCoord m (idx₁ / 2) ∧
            b₁.sign = walkFaceSign m (idx₁ / 2) := by
          rcases Nat.mod_two_eq_zero_or_one idx₁ with hm1 | hm1
          · have e1 : idx₁ / 2 * 2 + 0 = idx₁ := by omega
            have hb1 : b₁ = (walkHalfFacePair hm (idx₁ / 2)).1 := by
              simpa [b₁, e1] using sphereHalfFaceBoxes_zero_getElem_even hm hq₁ (e1.symm ▸ h₁)
            rw [hb1]; exact ⟨rfl, rfl⟩
          · have e1 : idx₁ / 2 * 2 + 1 = idx₁ := by omega
            have hb1 : b₁ = (walkHalfFacePair hm (idx₁ / 2)).2 := by
              simpa [b₁, e1] using sphereHalfFaceBoxes_zero_getElem_odd hm hq₁ (e1.symm ▸ h₁)
            rw [hb1]; exact ⟨rfl, rfl⟩
        have hface2 : b₂.face = walkFaceCoord m (idx₂ / 2) ∧
            b₂.sign = walkFaceSign m (idx₂ / 2) := by
          rcases Nat.mod_two_eq_zero_or_one idx₂ with hm2 | hm2
          · have e2 : idx₂ / 2 * 2 + 0 = idx₂ := by omega
            have hb2 : b₂ = (walkHalfFacePair hm (idx₂ / 2)).1 := by
              simpa [b₂, e2] using sphereHalfFaceBoxes_zero_getElem_even hm hq₂ (e2.symm ▸ h₂)
            rw [hb2]; exact ⟨rfl, rfl⟩
          · have e2 : idx₂ / 2 * 2 + 1 = idx₂ := by omega
            have hb2 : b₂ = (walkHalfFacePair hm (idx₂ / 2)).2 := by
              simpa [b₂, e2] using sphereHalfFaceBoxes_zero_getElem_odd hm hq₂ (e2.symm ▸ h₂)
            rw [hb2]; exact ⟨rfl, rfl⟩
        have hdistinct : b₁.face ≠ b₂.face ∨ b₁.sign ≠ b₂.sign := by
          by_contra! hsame
          rcases hsame with ⟨hf, hs⟩
          rw [hface1.1, hface2.1] at hf
          rw [hface1.2, hface2.2] at hs
          set q₁ := idx₁ / 2
          set q₂ := idx₂ / 2
          have hr₁ : q₁ % (m + 1) < m + 1 := Nat.mod_lt q₁ (by omega)
          have hr₂ : q₂ % (m + 1) < m + 1 := Nat.mod_lt q₂ (by omega)
          have hmod_eq : q₁ % (m + 1) = q₂ % (m + 1) := by
            have hv := congrArg Fin.val hf
            dsimp only [walkFaceCoord] at hv
            by_cases c₁ : q₁ % (m + 1) + 1 < m + 1 <;> by_cases c₂ : q₂ % (m + 1) + 1 < m + 1
            · rw [Nat.mod_eq_of_lt c₁, Nat.mod_eq_of_lt c₂] at hv; omega
            · have e₂ : q₂ % (m + 1) = m := by omega
              rw [Nat.mod_eq_of_lt c₁, e₂, Nat.mod_self] at hv; omega
            · have e₁ : q₁ % (m + 1) = m := by omega
              rw [e₁, Nat.mod_self, Nat.mod_eq_of_lt c₂] at hv; omega
            · omega
          have hq_eq : q₁ = q₂ := by
            by_cases hlt1 : q₁ < m + 1 <;> by_cases hlt2 : q₂ < m + 1
            · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod_eq; exact hmod_eq
            · exfalso
              have hm1 : q₁ % (m + 1) = q₁ := Nat.mod_eq_of_lt hlt1
              have hm2 : q₂ % (m + 1) = q₂ - (m + 1) := by
                have hdecomp : q₂ = (q₂ - (m + 1)) + (m + 1) := by omega
                conv_lhs => rw [hdecomp]
                rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              have hq2_eq : q₂ = (m + 1) + q₁ := by omega
              rw [hq2_eq] at hs
              exact walkFaceSign_add_succ_ne hm hlt1 hs
            · exfalso
              have hm1 : q₁ % (m + 1) = q₁ - (m + 1) := by
                have hdecomp : q₁ = (q₁ - (m + 1)) + (m + 1) := by omega
                conv_lhs => rw [hdecomp]
                rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              have hm2 : q₂ % (m + 1) = q₂ := Nat.mod_eq_of_lt hlt2
              have hq1_eq : q₁ = (m + 1) + q₂ := by omega
              rw [hq1_eq] at hs
              exact walkFaceSign_add_succ_ne hm hlt2 hs.symm
            · have hm1 : q₁ % (m + 1) = q₁ - (m + 1) := by
                have hdecomp : q₁ = (q₁ - (m + 1)) + (m + 1) := by omega
                conv_lhs => rw [hdecomp]
                rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              have hm2 : q₂ % (m + 1) = q₂ - (m + 1) := by
                have hdecomp : q₂ = (q₂ - (m + 1)) + (m + 1) := by omega
                conv_lhs => rw [hdecomp]
                rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              omega
          exact hqeq hq_eq
        have hsub : (cubeFaceSphereMap b₁.face b₁.hsign '' orientedBoxSet b₁.box) ∩
              (cubeFaceSphereMap b₂.face b₂.hsign '' orientedBoxSet b₂.box) ⊆
            (cubeFaceSphereMap b₁.face b₁.hsign '' cubeSet m) ∩
              (cubeFaceSphereMap b₂.face b₂.hsign '' cubeSet m) :=
          inter_subset_inter (image_mono (h0.1 idx₁ h₁).1) (image_mono (h0.1 idx₂ h₂).1)
        exact measure_mono_null hsub
          (uniformSphereMeasure_cubeFaceSphereMap_cubeSet_inter_eq_zero
            hm b₁.hsign b₂.hsign hdistinct)
  | succ k ih =>
    have hpos3 : 0 < 3 ^ m := by positivity
    have h1le3 : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by positivity)
    have hget_succ : ∀ i r (hi : i < (sphereHalfFaceBoxes hm k).length) (hr : r < 3 ^ m)
        (hidx : i * 3 ^ m + r < (sphereHalfFaceBoxes hm (k + 1)).length),
        (sphereHalfFaceBoxes hm (k + 1))[i * 3 ^ m + r]'hidx =
          let b := (sphereHalfFaceBoxes hm k)[i]'hi
          ⟨b.face, b.sign, b.hsign,
            (peanoSubdivide m b.box)[r]'(by rw [length_peanoSubdivide]; exact hr)⟩ := by
      intro i r hi hr hidx
      exact (getElem_flatMap_const (sphereHalfFaceBoxes hm k)
        (fun b ↦ (peanoSubdivide m b.box).map fun q ↦
          (⟨b.face, b.sign, b.hsign, q⟩ : SphereHalfFaceBox m))
        (3 ^ m) (fun b _ ↦ by simp [length_peanoSubdivide]) hi hr hidx).trans
        (List.getElem_map _)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro idx hidx
      have hlen_k : (sphereHalfFaceBoxes hm k).length = 4 * (m + 1) * (3 ^ m) ^ k :=
        length_sphereHalfFaceBoxes hm k
      have hlen_s : (sphereHalfFaceBoxes hm (k + 1)).length =
          (sphereHalfFaceBoxes hm k).length * 3 ^ m := by
        rw [length_sphereHalfFaceBoxes hm (k + 1), hlen_k, pow_succ]; ring
      let i := idx / 3 ^ m
      let r := idx % 3 ^ m
      have hi : i < (sphereHalfFaceBoxes hm k).length :=
        (Nat.div_lt_iff_lt_mul hpos3).mpr (hlen_s ▸ hidx)
      have hr : r < 3 ^ m := Nat.mod_lt idx hpos3
      have hir : i * 3 ^ m + r = idx := by
        dsimp only [i, r]; rw [Nat.mul_comm]; exact Nat.div_add_mod idx (3 ^ m)
      have hbeq : (sphereHalfFaceBoxes hm (k + 1))[idx]'hidx =
          let b := (sphereHalfFaceBoxes hm k)[i]'hi
          ⟨b.face, b.sign, b.hsign,
            (peanoSubdivide m b.box)[r]'(by rw [length_peanoSubdivide]; exact hr)⟩ := by
        simpa [hir] using hget_succ i r hi hr (hir.symm ▸ hidx)
      let b := (sphereHalfFaceBoxes hm k)[i]'hi
      have hqmem : (peanoSubdivide m b.box)[r]'(by rw [length_peanoSubdivide]; exact hr) ∈
          peanoSubdivide m b.box := List.getElem_mem _
      have hih_b := ih.1 i hi
      dsimp only
      rw [hbeq]
      refine ⟨?_, ?_, ?_⟩
      · have hsub_b : orientedBoxSet
            ((peanoSubdivide m b.box)[r]'(by rw [length_peanoSubdivide]; exact hr)) ⊆
            orientedBoxSet b.box := by
          rw [← iUnion_orientedBoxSet_peanoSubdivide m b.box]
          exact subset_iUnion
            (fun r : Fin (3 ^ m) ↦
              orientedBoxSet
                ((peanoSubdivide m b.box)[r.1]'(by rw [length_peanoSubdivide]; exact r.2)))
            ⟨r, hr⟩
        exact hsub_b.trans hih_b.1
      · rw [measureReal_def, volume_orientedBoxSet_of_mem_peanoSubdivide m b.box hqmem,
          ENNReal.toReal_div, ← measureReal_def, hih_b.2.1, ENNReal.toReal_pow,
          ENNReal.toReal_ofNat, pow_succ, div_div]
      · rw [diam_orientedBoxSet_of_mem_peanoSubdivide m b.box hqmem]
        calc Metric.diam (orientedBoxSet b.box) / 3
            ≤ (2 / (3 ^ k : ℝ)) / 3 := div_le_div_of_nonneg_right hih_b.2.2 (by norm_num)
          _ = 2 / (3 ^ (k + 1) : ℝ) := by rw [pow_succ]; ring
    · intro idx hidx
      have hlen_s : (sphereHalfFaceBoxes hm (k + 1)).length =
          (sphereHalfFaceBoxes hm k).length * 3 ^ m := by
        rw [length_sphereHalfFaceBoxes hm (k + 1), length_sphereHalfFaceBoxes hm k, pow_succ]; ring
      let i := idx / 3 ^ m
      let r := idx % 3 ^ m
      have hi : i < (sphereHalfFaceBoxes hm k).length :=
        (Nat.div_lt_iff_lt_mul hpos3).mpr (hlen_s ▸ Nat.lt_of_succ_lt hidx)
      have hr : r < 3 ^ m := Nat.mod_lt idx hpos3
      have hir : i * 3 ^ m + r = idx := by
        dsimp only [i, r]; rw [Nat.mul_comm]; exact Nat.div_add_mod idx (3 ^ m)
      have hb1 : (sphereHalfFaceBoxes hm (k + 1))[idx]'(Nat.lt_of_succ_lt hidx) =
          let b := (sphereHalfFaceBoxes hm k)[i]'hi
          ⟨b.face, b.sign, b.hsign,
            (peanoSubdivide m b.box)[r]'(by rw [length_peanoSubdivide]; exact hr)⟩ := by
        simpa [hir] using hget_succ i r hi hr (hir.symm ▸ Nat.lt_of_succ_lt hidx)
      by_cases hr1 : r + 1 < 3 ^ m
      · have hir1 : i * 3 ^ m + (r + 1) = idx + 1 := by omega
        have hb2 : (sphereHalfFaceBoxes hm (k + 1))[idx + 1]'hidx =
            let b := (sphereHalfFaceBoxes hm k)[i]'hi
            ⟨b.face, b.sign, b.hsign,
              (peanoSubdivide m b.box)[r + 1]'(by rw [length_peanoSubdivide]; exact hr1)⟩ := by
          simpa [hir1] using hget_succ i (r + 1) hi hr1 (hir1.symm ▸ hidx)
        dsimp only
        rw [hb1, hb2]
        congr 1
        exact peanoSubdivide_corner_chain m ((sphereHalfFaceBoxes hm k)[i]'hi).box
          (by rw [length_peanoSubdivide]; exact hr1)
      · have hr_last : r = 3 ^ m - 1 := by omega
        have hi1 : i + 1 < (sphereHalfFaceBoxes hm k).length := by
          have : (i + 1) * 3 ^ m < (sphereHalfFaceBoxes hm k).length * 3 ^ m := by
            have : (i + 1) * 3 ^ m = idx + 1 := by
              have : i * 3 ^ m + (3 ^ m - 1) = idx := hr_last ▸ hir
              rw [Nat.succ_mul]; omega
            omega
          exact Nat.lt_of_mul_lt_mul_right this
        have hir1 : (i + 1) * 3 ^ m + 0 = idx + 1 := by
          have : i * 3 ^ m + (3 ^ m - 1) = idx := hr_last ▸ hir
          rw [Nat.succ_mul]; omega
        have hb2 : (sphereHalfFaceBoxes hm (k + 1))[idx + 1]'hidx =
            let b := (sphereHalfFaceBoxes hm k)[i + 1]'hi1
            ⟨b.face, b.sign, b.hsign,
              (peanoSubdivide m b.box)[0]'(by rw [length_peanoSubdivide]; exact hpos3)⟩ := by
          simpa [hir1] using hget_succ (i + 1) 0 hi1 hpos3 (hir1.symm ▸ hidx)
        dsimp only
        rw [hb1, hb2]
        simp only [hr_last, getElem_last_snd_peanoSubdivide, getElem_zero_fst_peanoSubdivide]
        exact ih.2.1 i hi1
    · have hlen_k : 0 < (sphereHalfFaceBoxes hm k).length := by
        rw [length_sphereHalfFaceBoxes hm k]; positivity
      have hlen_s : (sphereHalfFaceBoxes hm (k + 1)).length =
          (sphereHalfFaceBoxes hm k).length * 3 ^ m := by
        rw [length_sphereHalfFaceBoxes hm (k + 1), length_sphereHalfFaceBoxes hm k, pow_succ]; ring
      have hlen_s_pos : 0 < (sphereHalfFaceBoxes hm (k + 1)).length := by
        rw [hlen_s]; exact Nat.mul_pos hlen_k hpos3
      have hlast_idx : ((sphereHalfFaceBoxes hm k).length - 1) * 3 ^ m + (3 ^ m - 1) =
          (sphereHalfFaceBoxes hm (k + 1)).length - 1 := by
        rw [hlen_s]
        have h1 : 1 ≤ (sphereHalfFaceBoxes hm k).length := hlen_k
        have h2 : 1 ≤ (sphereHalfFaceBoxes hm k).length * 3 ^ m := hlen_s ▸ hlen_s_pos
        zify [h1, h1le3, h2]
        ring
      have h0_idx : 0 * 3 ^ m + 0 = 0 := by omega
      dsimp only
      have hblast : (sphereHalfFaceBoxes hm (k + 1))[(sphereHalfFaceBoxes hm (k + 1)).length - 1]'(
          Nat.sub_lt hlen_s_pos Nat.one_pos) =
          let b := (sphereHalfFaceBoxes hm k)[(sphereHalfFaceBoxes hm k).length - 1]'(
            Nat.sub_lt hlen_k Nat.one_pos)
          ⟨b.face, b.sign, b.hsign,
            (peanoSubdivide m b.box)[3 ^ m - 1]'(by rw [length_peanoSubdivide]; omega)⟩ := by
        have h := hget_succ ((sphereHalfFaceBoxes hm k).length - 1) (3 ^ m - 1)
          (Nat.sub_lt hlen_k Nat.one_pos) (by omega) (by omega)
        simpa [hlast_idx] using h
      have hb0 : (sphereHalfFaceBoxes hm (k + 1))[0]'hlen_s_pos =
          let b := (sphereHalfFaceBoxes hm k)[0]'hlen_k
          ⟨b.face, b.sign, b.hsign,
            (peanoSubdivide m b.box)[0]'(by rw [length_peanoSubdivide]; exact hpos3)⟩ := by
        have h := hget_succ 0 0 hlen_k hpos3 (by omega)
        simpa [h0_idx] using h
      rw [hblast, hb0, getElem_last_snd_peanoSubdivide, getElem_zero_fst_peanoSubdivide]
      exact ih.2.2.1
    · intro idx₁ idx₂ h₁ h₂ hne
      have hlen_s : (sphereHalfFaceBoxes hm (k + 1)).length =
          (sphereHalfFaceBoxes hm k).length * 3 ^ m := by
        rw [length_sphereHalfFaceBoxes hm (k + 1), length_sphereHalfFaceBoxes hm k, pow_succ]; ring
      let i₁ := idx₁ / 3 ^ m; let r₁ := idx₁ % 3 ^ m
      let i₂ := idx₂ / 3 ^ m; let r₂ := idx₂ % 3 ^ m
      have hi₁ : i₁ < (sphereHalfFaceBoxes hm k).length :=
        (Nat.div_lt_iff_lt_mul hpos3).mpr (hlen_s ▸ h₁)
      have hi₂ : i₂ < (sphereHalfFaceBoxes hm k).length :=
        (Nat.div_lt_iff_lt_mul hpos3).mpr (hlen_s ▸ h₂)
      have hr₁ : r₁ < 3 ^ m := Nat.mod_lt idx₁ hpos3
      have hr₂ : r₂ < 3 ^ m := Nat.mod_lt idx₂ hpos3
      have hir₁ : i₁ * 3 ^ m + r₁ = idx₁ := by
        dsimp only [i₁, r₁]; rw [Nat.mul_comm]; exact Nat.div_add_mod idx₁ (3 ^ m)
      have hir₂ : i₂ * 3 ^ m + r₂ = idx₂ := by
        dsimp only [i₂, r₂]; rw [Nat.mul_comm]; exact Nat.div_add_mod idx₂ (3 ^ m)
      have hb1 : (sphereHalfFaceBoxes hm (k + 1))[idx₁]'h₁ =
          let b := (sphereHalfFaceBoxes hm k)[i₁]'hi₁
          ⟨b.face, b.sign, b.hsign,
            (peanoSubdivide m b.box)[r₁]'(by rw [length_peanoSubdivide]; exact hr₁)⟩ := by
        simpa [hir₁] using hget_succ i₁ r₁ hi₁ hr₁ (hir₁.symm ▸ h₁)
      have hb2 : (sphereHalfFaceBoxes hm (k + 1))[idx₂]'h₂ =
          let b := (sphereHalfFaceBoxes hm k)[i₂]'hi₂
          ⟨b.face, b.sign, b.hsign,
            (peanoSubdivide m b.box)[r₂]'(by rw [length_peanoSubdivide]; exact hr₂)⟩ := by
        simpa [hir₂] using hget_succ i₂ r₂ hi₂ hr₂ (hir₂.symm ▸ h₂)
      dsimp only
      rw [hb1, hb2]
      by_cases hi_eq : i₁ = i₂
      · have hr_ne : r₁ ≠ r₂ := fun hr_eq ↦ hne (by rw [← hir₁, ← hir₂, hi_eq, hr_eq])
        let b := (sphereHalfFaceBoxes hm k)[i₁]'hi₁
        have hb2_eq : (sphereHalfFaceBoxes hm k)[i₂]'hi₂ = b := by
          simp only [b, hi_eq]
        rw [hb2_eq]
        obtain ⟨j, c, hhyp⟩ := peanoSubdivide_inter_subset_hyperplane m b.box
          (by rw [length_peanoSubdivide]; exact hr₁)
          (by rw [length_peanoSubdivide]; exact hr₂) hr_ne
        have hsub : (cubeFaceSphereMap b.face b.hsign ''
              orientedBoxSet
                ((peanoSubdivide m b.box)[r₁]'(by rw [length_peanoSubdivide]; exact hr₁))) ∩
            (cubeFaceSphereMap b.face b.hsign ''
              orientedBoxSet
                ((peanoSubdivide m b.box)[r₂]'(by rw [length_peanoSubdivide]; exact hr₂))) ⊆
            cubeFaceSphereMap b.face b.hsign '' {w : Fin m → ℝ | w j = c} := by
          rintro y ⟨⟨w₁, hw₁, rfl⟩, ⟨w₂, hw₂, hy₂⟩⟩
          obtain rfl := injective_cubeFaceSphereMap b.face b.hsign hy₂
          exact ⟨w₂, hhyp ⟨hw₁, hw₂⟩, rfl⟩
        exact measure_mono_null hsub
          (uniformSphereMeasure_cubeFaceSphereMap_coord_eq hm b.face b.hsign j c)
      · let b₁ := (sphereHalfFaceBoxes hm k)[i₁]'hi₁
        let b₂ := (sphereHalfFaceBoxes hm k)[i₂]'hi₂
        have hsub1 : orientedBoxSet
            ((peanoSubdivide m b₁.box)[r₁]'(by rw [length_peanoSubdivide]; exact hr₁)) ⊆
            orientedBoxSet b₁.box := by
          rw [← iUnion_orientedBoxSet_peanoSubdivide m b₁.box]
          exact subset_iUnion
            (fun r : Fin (3 ^ m) ↦
              orientedBoxSet
                ((peanoSubdivide m b₁.box)[r.1]'(by rw [length_peanoSubdivide]; exact r.2)))
            ⟨r₁, hr₁⟩
        have hsub2 : orientedBoxSet
            ((peanoSubdivide m b₂.box)[r₂]'(by rw [length_peanoSubdivide]; exact hr₂)) ⊆
            orientedBoxSet b₂.box := by
          rw [← iUnion_orientedBoxSet_peanoSubdivide m b₂.box]
          exact subset_iUnion
            (fun r : Fin (3 ^ m) ↦
              orientedBoxSet
                ((peanoSubdivide m b₂.box)[r.1]'(by rw [length_peanoSubdivide]; exact r.2)))
            ⟨r₂, hr₂⟩
        exact measure_mono_null (inter_subset_inter (image_mono hsub1) (image_mono hsub2))
          (ih.2.2.2 i₁ i₂ hi₁ hi₂ hi_eq)

private theorem sphereHalfFaceBoxes_succ_getElem {m : ℕ} (hm : 1 ≤ m) (k i r : ℕ)
    (hi : i < (sphereHalfFaceBoxes hm k).length) (hr : r < 3 ^ m)
    (hidx : i * 3 ^ m + r < (sphereHalfFaceBoxes hm (k + 1)).length) :
    (sphereHalfFaceBoxes hm (k + 1))[i * 3 ^ m + r]'hidx =
      let b := (sphereHalfFaceBoxes hm k)[i]'hi
      ⟨b.face, b.sign, b.hsign,
        (peanoSubdivide m b.box)[r]'(by rw [length_peanoSubdivide]; exact hr)⟩ :=
  (getElem_flatMap_const (sphereHalfFaceBoxes hm k)
    (fun b ↦ (peanoSubdivide m b.box).map fun q ↦
      (⟨b.face, b.sign, b.hsign, q⟩ : SphereHalfFaceBox m))
    (3 ^ m) (fun b _ ↦ by simp [length_peanoSubdivide]) hi hr hidx).trans
    (List.getElem_map _)

/-- Level-`k` Peano subdivision cell list on `Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1`,
obtained by subdividing the `4 * (m + 1)` oriented half-face boxes of `[-1, 1]^(m + 1)` via
`peanoSubdivide m` and projecting radially onto the unit sphere. -/
noncomputable def spherePeanoCells (m k : ℕ) :
    List (Set (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) ×
      sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
  if hm : 1 ≤ m then
    (sphereHalfFaceBoxes hm k).map fun b ↦
      (cubeFaceSphereMap b.face b.hsign '' orientedBoxSet b.box,
        cubeFaceSphereMap b.face b.hsign b.box.1,
        cubeFaceSphereMap b.face b.hsign b.box.2)
  else []

/-- For every `1 ≤ m`, `spherePeanoCells m` forms an `IsChainedCellFamily` on
`Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1` equipped with `uniformSphereMeasure` and
parameters `D₀ = 4 * Real.sqrt m`, `c₀ = cubeFaceMeasureLowerConst m * (2 : ℝ) ^ (m - 1)`, and
`C₀ = cubeFaceMeasureUpperConst m * (2 : ℝ) ^ (m - 1)`. -/
theorem isChainedCellFamily_spherePeanoCells {m : ℕ} (hm : 1 ≤ m) :
    IsChainedCellFamily (uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 1)))) m
      (4 * Real.sqrt m)
      (cubeFaceMeasureLowerConst m * (2 : ℝ) ^ (m - 1))
      (cubeFaceMeasureUpperConst m * (2 : ℝ) ^ (m - 1))
      (spherePeanoCells m) := by
  have hcell_eq : ∀ k, spherePeanoCells m k =
      (sphereHalfFaceBoxes hm k).map fun b ↦
        (cubeFaceSphereMap b.face b.hsign '' orientedBoxSet b.box,
          cubeFaceSphereMap b.face b.hsign b.box.1,
          cubeFaceSphereMap b.face b.hsign b.box.2) := fun k ↦ by
    simp [spherePeanoCells, hm]
  have hlen_cells : ∀ k, (spherePeanoCells m k).length = (sphereHalfFaceBoxes hm k).length :=
    fun k ↦ by simp [hcell_eq k]
  have hget_cell : ∀ k i (hi : i < (spherePeanoCells m k).length),
      (spherePeanoCells m k)[i]'hi =
        let b := (sphereHalfFaceBoxes hm k)[i]'(by rwa [← hlen_cells k])
        (cubeFaceSphereMap b.face b.hsign '' orientedBoxSet b.box,
          cubeFaceSphereMap b.face b.hsign b.box.1,
          cubeFaceSphereMap b.face b.hsign b.box.2) := fun k i hi ↦ by
    simp [hcell_eq k]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  refine
    { hm := hm
      hD₀ := mul_pos (by norm_num) (Real.sqrt_pos.mpr hm_pos)
      hc₀ := mul_pos (cubeFaceMeasureLowerConst_pos m) (by positivity)
      hC₀ := mul_pos (cubeFaceMeasureUpperConst_pos m) (by positivity)
      ne_nil_zero := by
        rw [← List.length_pos_iff_ne_nil, hlen_cells 0, length_sphereHalfFaceBoxes_zero hm]
        omega
      iUnion_zero := by
        ext y
        simp only [mem_iUnion, exists_prop, List.mem_iff_getElem, mem_univ, iff_true]
        have hy_univ : y ∈ ⋃ i : Fin (m + 1),
            (cubeFaceSphereMap i (Or.inl rfl) '' cubeSet m) ∪
              (cubeFaceSphereMap i (Or.inr rfl) '' cubeSet m) :=
          (iUnion_cubeFaceSphereMap_cubeSet m).symm ▸ mem_univ y
        rcases mem_iUnion.mp hy_univ with ⟨i, hyi⟩
        have hface : ∃ (s : ℝ) (hs : s = 1 ∨ s = -1), y ∈ cubeFaceSphereMap i hs '' cubeSet m := by
          rcases hyi with hpos | hneg
          · exact ⟨1, Or.inl rfl, hpos⟩
          · exact ⟨-1, Or.inr rfl, hneg⟩
        rcases hface with ⟨s, hs, w, hw_cube, rfl⟩
        obtain ⟨q, hq, rfl, rfl⟩ := surjective_walkFace hm i hs
        have hp := walkHalfFacePair_box_props hm hq
        have hw_pair : w ∈ orientedBoxSet (walkHalfFacePair hm q).1.box ∪
            orientedBoxSet (walkHalfFacePair hm q).2.box := hp.1.symm ▸ hw_cube
        have hlen0 := length_sphereHalfFaceBoxes_zero hm
        rcases hw_pair with hw1 | hw2
        · refine ⟨(spherePeanoCells m 0)[q * 2 + 0]'(by rw [hlen_cells 0, hlen0]; omega),
            ⟨q * 2 + 0, by rw [hlen_cells 0, hlen0]; omega, rfl⟩, ?_⟩
          rw [hget_cell 0 (q * 2 + 0), sphereHalfFaceBoxes_zero_getElem_even hm hq]
          exact ⟨w, hw1, rfl⟩
        · refine ⟨(spherePeanoCells m 0)[q * 2 + 1]'(by rw [hlen_cells 0, hlen0]; omega),
            ⟨q * 2 + 1, by rw [hlen_cells 0, hlen0]; omega, rfl⟩, ?_⟩
          rw [hget_cell 0 (q * 2 + 1), sphereHalfFaceBoxes_zero_getElem_odd hm hq]
          exact ⟨w, hw2, rfl⟩
      isCompact_mem := fun k e he ↦ by
        rcases List.mem_iff_getElem.mp he with ⟨i, hi, rfl⟩
        rw [hget_cell k i hi]
        exact (isCompact_orientedBoxSet _).image (continuous_cubeFaceSphereMap _ _)
      fst_mem := fun k e he ↦ by
        rcases List.mem_iff_getElem.mp he with ⟨i, hi, rfl⟩
        rw [hget_cell k i hi]
        exact mem_image_of_mem _ (fst_mem_orientedBoxSet _)
      snd_mem := fun k e he ↦ by
        rcases List.mem_iff_getElem.mp he with ⟨i, hi, rfl⟩
        rw [hget_cell k i hi]
        exact mem_image_of_mem _ (snd_mem_orientedBoxSet _)
      diam_le := fun k e he ↦ by
        rcases List.mem_iff_getElem.mp he with ⟨i, hi, rfl⟩
        rw [hget_cell k i hi]
        let b := (sphereHalfFaceBoxes hm k)[i]'(by rwa [← hlen_cells k])
        have hinv := (sphereHalfFaceBoxes_invariants hm k).1 i (by rwa [← hlen_cells k])
        refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
        rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩
        have hw_dist : dist w₁ w₂ ≤ 2 / (3 ^ k : ℝ) :=
          (Metric.dist_le_diam_of_mem (isCompact_orientedBoxSet b.box).isBounded hw₁ hw₂).trans
            hinv.2.2
        calc dist (cubeFaceSphereMap b.face b.hsign w₁) (cubeFaceSphereMap b.face b.hsign w₂)
            ≤ (2 * Real.sqrt m) * dist w₁ w₂ := dist_cubeFaceSphereMap_le b.face b.hsign w₁ w₂
          _ ≤ (2 * Real.sqrt m) * (2 / (3 ^ k : ℝ)) :=
              mul_le_mul_of_nonneg_left hw_dist (by positivity)
          _ = (4 * Real.sqrt m) / (3 ^ k : ℝ) := by ring
      measureReal_ge := fun k e he ↦ by
        rcases List.mem_iff_getElem.mp he with ⟨i, hi, rfl⟩
        rw [hget_cell k i hi]
        let b := (sphereHalfFaceBoxes hm k)[i]'(by rwa [← hlen_cells k])
        have hinv := (sphereHalfFaceBoxes_invariants hm k).1 i (by rwa [← hlen_cells k])
        have hge := uniformSphereMeasure_real_cubeFaceSphereMap_ge b.face b.hsign
          (isClosed_orientedBoxSet b.box).measurableSet hinv.1
        rw [hinv.2.1, ← mul_div_assoc] at hge
        exact hge
      measureReal_le := fun k e he ↦ by
        rcases List.mem_iff_getElem.mp he with ⟨i, hi, rfl⟩
        rw [hget_cell k i hi]
        let b := (sphereHalfFaceBoxes hm k)[i]'(by rwa [← hlen_cells k])
        have hinv := (sphereHalfFaceBoxes_invariants hm k).1 i (by rwa [← hlen_cells k])
        have hle := uniformSphereMeasure_real_cubeFaceSphereMap_le_of_subset b.face b.hsign
          (isClosed_orientedBoxSet b.box).measurableSet hinv.1
        rw [hinv.2.1, ← mul_div_assoc] at hle
        exact hle
      length_succ := fun k ↦ by
        rw [hlen_cells (k + 1), hlen_cells k, length_sphereHalfFaceBoxes hm (k + 1),
          length_sphereHalfFaceBoxes hm k, pow_succ]
        ring
      iUnion_refine := fun k i hi ↦ by
        have hi' : i < (sphereHalfFaceBoxes hm k).length := by rwa [← hlen_cells k]
        let b := (sphereHalfFaceBoxes hm k)[i]'hi'
        rw [hget_cell k i hi]
        have hsub_get : ∀ r : Fin (3 ^ m),
            ((spherePeanoCells m (k + 1))[i * 3 ^ m + r.1]'(by
              rw [hlen_cells (k + 1), length_sphereHalfFaceBoxes hm (k + 1), pow_succ, ← mul_assoc]
              have h1 : (i + 1) * 3 ^ m ≤ (sphereHalfFaceBoxes hm k).length * 3 ^ m :=
                Nat.mul_le_mul_right _ hi'
              have h2 : i * 3 ^ m + 3 ^ m = (i + 1) * 3 ^ m := by ring
              rw [length_sphereHalfFaceBoxes hm k] at h1
              omega)).1 =
            cubeFaceSphereMap b.face b.hsign ''
              orientedBoxSet
                ((peanoSubdivide m b.box)[r.1]'(by rw [length_peanoSubdivide]; exact r.2)) := by
          intro r
          rw [hget_cell (k + 1), sphereHalfFaceBoxes_succ_getElem hm k i r.1 hi' r.2]
        simp_rw [hsub_get]
        rw [← image_iUnion, iUnion_orientedBoxSet_peanoSubdivide]
      fst_refine := fun k i hi ↦ by
        have hi' : i < (sphereHalfFaceBoxes hm k).length := by rwa [← hlen_cells k]
        have hpos3 : 0 < 3 ^ m := by positivity
        have h0 := sphereHalfFaceBoxes_succ_getElem hm k i 0 hi' hpos3 (by
          rw [length_sphereHalfFaceBoxes hm (k + 1), pow_succ, ← mul_assoc]
          rw [length_sphereHalfFaceBoxes hm k] at hi'
          have : (i + 1) * 3 ^ m ≤ 4 * (m + 1) * (3 ^ m) ^ k * 3 ^ m :=
            Nat.mul_le_mul_right _ hi'
          have : i * 3 ^ m + 3 ^ m = (i + 1) * 3 ^ m := by ring
          omega)
        simp only [Nat.add_zero] at h0
        rw [hget_cell (k + 1), hget_cell k i hi, h0]
        simp [getElem_zero_fst_peanoSubdivide]
      snd_refine := fun k i hi ↦ by
        have hi' : i < (sphereHalfFaceBoxes hm k).length := by rwa [← hlen_cells k]
        have h1le3 : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by positivity)
        rw [hget_cell (k + 1), hget_cell k i hi,
          sphereHalfFaceBoxes_succ_getElem hm k i (3 ^ m - 1) hi' (by omega)]
        simp [getElem_last_snd_peanoSubdivide]
      corner_chain := fun k i hi ↦ by
        have hi' : i + 1 < (sphereHalfFaceBoxes hm k).length := by rwa [← hlen_cells k]
        rw [hget_cell k i (Nat.lt_of_succ_lt hi), hget_cell k (i + 1) hi]
        have hchain := (sphereHalfFaceBoxes_invariants hm k).2.1 i hi'
        ext1
        simp only [coe_cubeFaceSphereMap]
        rw [hchain]
      measure_inter_eq_zero := fun k i j hi hj hne ↦ by
        have hi' : i < (sphereHalfFaceBoxes hm k).length := by rwa [← hlen_cells k]
        have hj' : j < (sphereHalfFaceBoxes hm k).length := by rwa [← hlen_cells k]
        rw [hget_cell k i hi, hget_cell k j hj]
        exact (sphereHalfFaceBoxes_invariants hm k).2.2.2 i j hi' hj' hne }

end SphericalPeanoChain

/-! ### Voinov's Prescribed-Measure Spherical Partition Theorems -/

section VoinovTheorem

/-- **Voinov's prescribed-measure spherical partition theorem**: for every dimension `2 ≤ d`, there
exist dimensional constants `0 < c ≤ C` such that for every `1 ≤ n` and every positive weight
vector `ℓ : Fin n → ℝ` with `∑ k, ℓ k = 1`, the unit sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1` admits a measurable pairwise disjoint partition
`V : Fin n → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)` with exact normalized surface
measure `(uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real (V k) = ℓ k` and two-sided
optimal chordal diameter bounds
`c * (ℓ k) ^ (1 / (d - 1)) ≤ Metric.diam (V k) ≤ C * (ℓ k) ^ (1 / (d - 1))`. -/
theorem exists_prescribed_measure_spherical_partition {d : ℕ} (hd : 2 ≤ d) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ {n : ℕ}, 1 ≤ n → ∀ (ℓ : Fin n → ℝ), (∀ k, 0 < ℓ k) → ∑ k, ℓ k = 1 →
        ∃ V : Fin n → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
          (∀ k, MeasurableSet (V k)) ∧
          (⋃ k, V k) = Set.univ ∧
          Pairwise (Function.onFun Disjoint V) ∧
          (∀ k, (TauCeti.Probability.uniformSphereMeasure
            (EuclideanSpace ℝ (Fin d))).real (V k) = ℓ k) ∧
          (∀ k, c * (ℓ k) ^ ((1 : ℝ) / ((d : ℝ) - 1)) ≤ Metric.diam (V k) ∧
            Metric.diam (V k) ≤ C * (ℓ k) ^ ((1 : ℝ) / ((d : ℝ) - 1))) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  have hfam := isChainedCellFamily_spherePeanoCells hm
  let c_low : ℝ := (2 : ℝ) ^ (-(((m + 1 : ℕ) : ℝ)) / ((((m + 1 : ℕ) : ℝ)) - 1))
  let C_up : ℝ := chainedCellHolderConst m (4 * Real.sqrt m)
    (cubeFaceMeasureLowerConst m * (2 : ℝ) ^ (m - 1))
  have hc_low_pos : 0 < c_low := Real.rpow_pos_of_pos two_pos _
  have hC_up_pos : 0 < C_up := chainedCellHolderConst_pos m
    (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < m))))
    (mul_pos (cubeFaceMeasureLowerConst_pos m) (by positivity))
  refine ⟨min c_low C_up, C_up, lt_min hc_low_pos hC_up_pos, min_le_right _ _, ?_⟩
  intro n hn ℓ hℓ_pos hℓ_sum
  rcases hfam.exists_prescribed_measure_partition hn ℓ hℓ_pos hℓ_sum with
    ⟨V, hVm, hVu, hVd, hVr, _, hVdiam⟩
  have hm_cast : (((m + 1 : ℕ) : ℝ)) - 1 = (m : ℝ) := by push_cast; ring
  refine ⟨V, hVm, hVu, hVd, hVr, fun k ↦ ⟨?_, ?_⟩⟩
  · have hge := diam_ge_of_uniformSphereMeasure_real_pos (d := m + 1) hd
      (V := V k) (by rw [hVr k]; exact hℓ_pos k)
    rw [hVr k] at hge
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (Real.rpow_nonneg (hℓ_pos k).le _)).trans hge
  · have hle := hVdiam k
    rw [hm_cast]
    exact hle

/-- Upper-bound form of Voinov's prescribed-measure spherical partition theorem on `S^{d-1}`
(`2 ≤ d`). -/
theorem exists_prescribed_measure_spherical_partition_upper {d : ℕ} (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {n : ℕ}, 1 ≤ n → ∀ (ℓ : Fin n → ℝ), (∀ k, 0 < ℓ k) → ∑ k, ℓ k = 1 →
        ∃ V : Fin n → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
          (∀ k, MeasurableSet (V k)) ∧
          (⋃ k, V k) = Set.univ ∧
          Pairwise (Function.onFun Disjoint V) ∧
          (∀ k, (TauCeti.Probability.uniformSphereMeasure
            (EuclideanSpace ℝ (Fin d))).real (V k) = ℓ k) ∧
          (∀ k, Metric.diam (V k) ≤ C * (ℓ k) ^ ((1 : ℝ) / ((d : ℝ) - 1))) := by
  rcases exists_prescribed_measure_spherical_partition hd with ⟨_, C, _, hC, hpart⟩
  refine ⟨C, by linarith, fun hn ℓ hpos hsum ↦ ?_⟩
  rcases hpart hn ℓ hpos hsum with ⟨V, hVm, hVu, hVd, hVr, hVdiam⟩
  exact ⟨V, hVm, hVu, hVd, hVr, fun k ↦ (hVdiam k).2⟩

/-- Equal-measure specialization of Voinov's spherical partition theorem: for every `2 ≤ d` and
`1 ≤ n`, `Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1` admits a measurable pairwise disjoint
partition into `n` regions of equal normalized surface measure `1 / n` and two-sided diameter
bounds `c * (1 / n) ^ (1 / (d - 1)) ≤ Metric.diam (V k) ≤ C * (1 / n) ^ (1 / (d - 1))`. -/
theorem exists_equal_measure_spherical_partition {d : ℕ} (hd : 2 ≤ d) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ {n : ℕ}, 1 ≤ n →
        ∃ V : Fin n → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
          (∀ k, MeasurableSet (V k)) ∧
          (⋃ k, V k) = Set.univ ∧
          Pairwise (Function.onFun Disjoint V) ∧
          (∀ k, (TauCeti.Probability.uniformSphereMeasure
            (EuclideanSpace ℝ (Fin d))).real (V k) = 1 / (n : ℝ)) ∧
          (∀ k, c * ((1 : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / ((d : ℝ) - 1)) ≤ Metric.diam (V k) ∧
            Metric.diam (V k) ≤ C * ((1 : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / ((d : ℝ) - 1))) := by
  rcases exists_prescribed_measure_spherical_partition hd with ⟨c, C, hc, hcC, hpart⟩
  refine ⟨c, C, hc, hcC, fun {n} hn ↦ ?_⟩
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hsum : ∑ _k : Fin n, (1 : ℝ) / (n : ℝ) = 1 := by
    simp [mul_inv_cancel₀ hnpos.ne']
  exact hpart hn (fun _ ↦ (1 : ℝ) / (n : ℝ)) (fun _ ↦ by positivity) hsum

end VoinovTheorem

/-! ### Concrete Sanity Checks on `S¹` (`d = 2`) and `S²` (`d = 3`) -/

section SanityChecks

/-- Concrete non-vacuity sanity check on `S¹ ⊆ ℝ²` (`d = 2`, `m = 1`): `spherePeanoCells 1 0` has
`8` corner-chained half-face arcs covering `S¹`, and `S¹` admits a measurable pairwise disjoint
partition into `4` regions of equal normalized measure `1 / 4` and positive diameter bounded
above and below by `c * (1 / 4)` and `C * (1 / 4)`. -/
theorem sphericalPartition_circle_sanity :
    (spherePeanoCells 1 0).length = 8 ∧
      (⋃ e ∈ spherePeanoCells 1 0, e.1) = Set.univ ∧
      ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
        ∃ V : Fin 4 → Set (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
          (∀ k, MeasurableSet (V k)) ∧
          (⋃ k, V k) = Set.univ ∧
          Pairwise (Function.onFun Disjoint V) ∧
          (∀ k, (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))).real (V k) = 1 / 4) ∧
          (∀ k, c * (1 / 4 : ℝ) ≤ Metric.diam (V k) ∧ Metric.diam (V k) ≤ C * (1 / 4 : ℝ)) := by
  have hfam := isChainedCellFamily_spherePeanoCells (m := 1) le_rfl
  refine ⟨by simp [spherePeanoCells, length_sphereHalfFaceBoxes_zero], hfam.iUnion_zero, ?_⟩
  rcases exists_equal_measure_spherical_partition (d := 2) le_rfl with ⟨c, C, hc, hcC, heq⟩
  rcases heq (n := 4) (by norm_num) with ⟨V, hVm, hVu, hVd, hVr, hVdiam⟩
  have hexp : ((1 : ℝ) / (((2 : ℕ) : ℝ) - 1)) = 1 := by norm_num
  refine ⟨c, C, hc, hcC, V, hVm, hVu, hVd, fun k ↦ by simpa using hVr k, fun k ↦ ?_⟩
  have hk := hVdiam k
  rw [hexp, Real.rpow_one] at hk
  simpa using hk

/-- Concrete non-vacuity sanity check on `S² ⊆ ℝ³` (`d = 3`, `m = 2`): `spherePeanoCells 2 0` has
`12` corner-chained half-face patches covering `S²`, and `S²` admits a measurable pairwise disjoint
partition into `3` regions of prescribed normalized measures `1 / 2`, `1 / 3`, and `1 / 6` with
two-sided diameter bounds scaling as `√(ℓ k)`. -/
theorem sphericalPartition_twoSphere_sanity :
    (spherePeanoCells 2 0).length = 12 ∧
      (⋃ e ∈ spherePeanoCells 2 0, e.1) = Set.univ ∧
      ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
        let ℓ : Fin 3 → ℝ := ![1 / 2, 1 / 3, 1 / 6]
        ∃ V : Fin 3 → Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
          (∀ k, MeasurableSet (V k)) ∧
          (⋃ k, V k) = Set.univ ∧
          Pairwise (Function.onFun Disjoint V) ∧
          (∀ k, (uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).real (V k) = ℓ k) ∧
          (∀ k, c * Real.sqrt (ℓ k) ≤ Metric.diam (V k) ∧
            Metric.diam (V k) ≤ C * Real.sqrt (ℓ k)) := by
  have hfam := isChainedCellFamily_spherePeanoCells (m := 2) (by omega)
  refine ⟨by simp [spherePeanoCells, length_sphereHalfFaceBoxes_zero], hfam.iUnion_zero, ?_⟩
  rcases exists_prescribed_measure_spherical_partition (d := 3) (by omega) with
    ⟨c, C, hc, hcC, hpart⟩
  let ℓ : Fin 3 → ℝ := ![1 / 2, 1 / 3, 1 / 6]
  have hpos : ∀ k, 0 < ℓ k := fun k ↦ by fin_cases k <;> norm_num [ℓ]
  have hsum : ∑ k, ℓ k = 1 := by simp [ℓ, Fin.sum_univ_three]; norm_num
  rcases hpart (n := 3) (by norm_num) ℓ hpos hsum with ⟨V, hVm, hVu, hVd, hVr, hVdiam⟩
  have hexp : ((1 : ℝ) / (((3 : ℕ) : ℝ) - 1)) = 1 / 2 := by norm_num
  refine ⟨c, C, hc, hcC, V, hVm, hVu, hVd, hVr, fun k ↦ ?_⟩
  have hk := hVdiam k
  rw [hexp, ← Real.sqrt_eq_rpow] at hk
  exact hk

end SanityChecks

end PaperLib.MeasureTheory
