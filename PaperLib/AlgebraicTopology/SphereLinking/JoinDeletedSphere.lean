module

public import PaperLib.AlgebraicTopology.SphereLinking.RadialCone
public import TauCeti.AlgebraicTopology.SimplicialComplex.Join.Indexed
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Topology.Order.Lattice
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite

/-!
# Deleted-Join Sphere Model and Odd Test Map for `[3]^{*(n+1)}`

This module constructs the coordinate deleted-join sphere `deletedJoinThreeSphere n` for the
`(n + 1)`-fold join `[3]^{*(n+1)}`, its explicit antipode-preserving homeomorphism
`deletedJoinThreeHomeomorphSphereModel n` onto `SphereModel (2 * n + 1)`, the positive/negative
barycentric decomposition (`joinPosWeight`, `joinNegWeight`, `joinPosRealization`,
`joinNegRealization`), the inverse mixing construction `mixToDeletedJoin`, and the continuous odd
double-point test map `joinTestMap` for any continuous map `|[3]^{*(n+1)}| → ℝ^{2n}`.

## Main declarations

- `AlgebraicTopology.deletedJoinThreeSphere`, `AlgebraicTopology.deletedJoinThreeAntipode`,
  `AlgebraicTopology.deletedJoinThreeHomeomorphSphereModel`,
  `AlgebraicTopology.deletedJoinThreeHomeomorphSphereModel_neg`: deleted-join sphere model and its
  odd homeomorphism with `SphereModel (2 * n + 1)`.
- `AlgebraicTopology.joinPosWeight`, `AlgebraicTopology.joinNegWeight`,
  `AlgebraicTopology.joinPosRealization`, `AlgebraicTopology.joinNegRealization`,
  `AlgebraicTopology.mixToDeletedJoin`: positive/negative barycentric coordinates and mixing map.
- `AlgebraicTopology.joinTestMap`, `AlgebraicTopology.continuous_joinTestMap`,
  `AlgebraicTopology.joinTestMap_antipode`, `AlgebraicTopology.joinTestMap_eq_zero_iff`:
  continuous odd test map and characterization of its zeros.
-/

public section

noncomputable section

open AbstractSimplicialComplex Finset Metric Module Set Topology

namespace AlgebraicTopology

/-! ### 1. Coordinate model of the deleted join `([3]^{*(n+1)})_Δ^{*2}` and sphere homeomorphism -/

section DeletedJoinSphere

/-- Coordinate model of the deleted join `([3]^{*(n+1)})_Δ^{*2}` inside `Fin (n + 1) → Fin 3 → ℝ`:
arrays with unit `L¹` norm such that in each factor `q : Fin (n + 1)` at most one entry is strictly
positive and at most one entry is strictly negative. -/
def deletedJoinThreeSphere (n : ℕ) : Set (Fin (n + 1) → Fin 3 → ℝ) :=
  {z | (∑ q : Fin (n + 1), ∑ j : Fin 3, |z q j|) = 1 ∧
    ∀ q : Fin (n + 1),
      (∀ i j : Fin 3, 0 < z q i → 0 < z q j → i = j) ∧
      (∀ i j : Fin 3, z q i < 0 → z q j < 0 → i = j)}

/-- Definitional unfolding of `AlgebraicTopology.deletedJoinThreeSphere`. -/
theorem deletedJoinThreeSphere_def (n : ℕ) :
    deletedJoinThreeSphere n =
      {z | (∑ q : Fin (n + 1), ∑ j : Fin 3, |z q j|) = 1 ∧
        ∀ q : Fin (n + 1),
          (∀ i j : Fin 3, 0 < z q i → 0 < z q j → i = j) ∧
          (∀ i j : Fin 3, z q i < 0 → z q j < 0 → i = j)} := by
  rfl

/-- Membership characterization of `AlgebraicTopology.deletedJoinThreeSphere`. -/
@[simp, grind =]
theorem mem_deletedJoinThreeSphere {n : ℕ} {z : Fin (n + 1) → Fin 3 → ℝ} :
    z ∈ deletedJoinThreeSphere n ↔
      (∑ q : Fin (n + 1), ∑ j : Fin 3, |z q j|) = 1 ∧
      ∀ q : Fin (n + 1),
        (∀ i j : Fin 3, 0 < z q i → 0 < z q j → i = j) ∧
        (∀ i j : Fin 3, z q i < 0 → z q j < 0 → i = j) :=
  Iff.rfl

/-- The antipodal involution `z ↦ -z` on `deletedJoinThreeSphere n`. -/
def deletedJoinAntipode {n : ℕ} (z : deletedJoinThreeSphere n) :
    deletedJoinThreeSphere n :=
  ⟨-z.1, ⟨by simpa only [Pi.neg_apply, abs_neg] using z.2.1, fun q ↦
    ⟨fun i j hi hj ↦ (z.2.2 q).2 i j (by simpa using hi) (by simpa using hj),
     fun i j hi hj ↦ (z.2.2 q).1 i j (by simpa using hi) (by simpa using hj)⟩⟩⟩

private def median3 (a b c : ℝ) : ℝ :=
  a + b + c - min a (min b c) - max a (max b c)

private lemma median3_neg (a b c : ℝ) : median3 (-a) (-b) (-c) = -median3 a b c := by
  simp only [median3, min_neg_neg, max_neg_neg]; ring

private lemma median3_add_const (a b c t : ℝ) :
    median3 (a + t) (b + t) (c + t) = median3 a b c + t := by
  simp only [median3, min_add_add_right, max_add_add_right]; ring

private lemma median3_smul_nonneg {r : ℝ} (hr : 0 ≤ r) (a b c : ℝ) :
    median3 (r * a) (r * b) (r * c) = r * median3 a b c := by
  simp only [median3, ← mul_min_of_nonneg _ _ hr, ← mul_max_of_nonneg _ _ hr]; ring

private lemma median3_eq_max_min (a b c : ℝ) :
    median3 a b c = max (min a b) (min (max a b) c) := by
  unfold median3
  rcases le_total a b with hab | hba <;> rcases le_total b c with hbc | hcb <;>
    rcases le_total a c with hac | hca <;>
    simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, *] <;> linarith

private lemma lt_median3_iff {a b c t : ℝ} :
    t < median3 a b c ↔ (t < a ∧ t < b) ∨ (t < a ∧ t < c) ∨ (t < b ∧ t < c) := by
  rw [median3_eq_max_min, lt_max_iff, lt_min_iff, lt_min_iff, lt_max_iff]
  tauto

private lemma median3_eq_zero_of_cone {w : Fin 3 → ℝ}
    (hpos : ∀ i j : Fin 3, 0 < w i → 0 < w j → i = j)
    (hneg : ∀ i j : Fin 3, w i < 0 → w j < 0 → i = j) :
    median3 (w 0) (w 1) (w 2) = 0 := by
  have h1 : median3 (w 0) (w 1) (w 2) ≤ 0 := by
    by_contra h
    rcases lt_median3_iff.mp (not_le.mp h) with ⟨ha, hb⟩ | ⟨ha, hc⟩ | ⟨hb, hc⟩
    · exact absurd (hpos 0 1 ha hb) (by decide)
    · exact absurd (hpos 0 2 ha hc) (by decide)
    · exact absurd (hpos 1 2 hb hc) (by decide)
  have h2 : 0 ≤ median3 (w 0) (w 1) (w 2) := by
    by_contra h
    have hm : 0 < median3 (-w 0) (-w 1) (-w 2) := by rw [median3_neg]; linarith
    rcases lt_median3_iff.mp hm with ⟨ha, hb⟩ | ⟨ha, hc⟩ | ⟨hb, hc⟩
    · exact absurd (hneg 0 1 (by linarith) (by linarith)) (by decide)
    · exact absurd (hneg 0 2 (by linarith) (by linarith)) (by decide)
    · exact absurd (hneg 1 2 (by linarith) (by linarith)) (by decide)
  exact le_antisymm h1 h2

private lemma sub_median3_cone (u : Fin 3 → ℝ) :
    (∀ i j : Fin 3, 0 < u i - median3 (u 0) (u 1) (u 2) →
      0 < u j - median3 (u 0) (u 1) (u 2) → i = j) ∧
    (∀ i j : Fin 3, u i - median3 (u 0) (u 1) (u 2) < 0 →
      u j - median3 (u 0) (u 1) (u 2) < 0 → i = j) := by
  have hpos : ∀ v : Fin 3 → ℝ, ∀ i j : Fin 3,
      median3 (v 0) (v 1) (v 2) < v i → median3 (v 0) (v 1) (v 2) < v j → i = j := fun v i j hi hj ↦
    by
      fin_cases i <;> fin_cases j <;> try rfl
      all_goals
        exact absurd (lt_median3_iff.mpr (by tauto)) (lt_irrefl (median3 (v 0) (v 1) (v 2)))
  refine ⟨fun i j hi hj ↦ hpos u i j (sub_pos.mp hi) (sub_pos.mp hj), fun i j hi hj ↦
    hpos (-u) i j ?_ ?_⟩
  · change median3 (-u 0) (-u 1) (-u 2) < -u i; rw [median3_neg]; linarith
  · change median3 (-u 0) (-u 1) (-u 2) < -u j; rw [median3_neg]; linarith

private def proj3To2 (w : Fin 3 → ℝ) : Fin 2 → ℝ := ![w 0 - w 2, w 1 - w 2]

private def lift2To3 (v : Fin 2 → ℝ) : Fin 3 → ℝ :=
  fun j ↦ (![v 0, v 1, (0 : ℝ)] : Fin 3 → ℝ) j - median3 (v 0) (v 1) 0

private lemma proj3To2_neg (w : Fin 3 → ℝ) : proj3To2 (-w) = -proj3To2 w := by
  ext i; fin_cases i <;> simp [proj3To2] <;> ring

private lemma lift2To3_smul_nonneg {r : ℝ} (hr : 0 ≤ r) (v : Fin 2 → ℝ) :
    lift2To3 (r • v) = r • lift2To3 v := by
  have hm : median3 (r * v 0) (r * v 1) 0 = r * median3 (v 0) (v 1) 0 := by
    have := median3_smul_nonneg hr (v 0) (v 1) 0; rwa [mul_zero] at this
  ext j; fin_cases j <;> simp [lift2To3, hm] <;> ring

private lemma proj3To2_lift2To3 (v : Fin 2 → ℝ) : proj3To2 (lift2To3 v) = v := by
  ext i; fin_cases i <;> simp [proj3To2, lift2To3]

private lemma lift2To3_proj3To2 {w : Fin 3 → ℝ}
    (hpos : ∀ i j : Fin 3, 0 < w i → 0 < w j → i = j)
    (hneg : ∀ i j : Fin 3, w i < 0 → w j < 0 → i = j) :
    lift2To3 (proj3To2 w) = w := by
  have hmed_shift : median3 (w 0 - w 2) (w 1 - w 2) 0 = -w 2 := by
    have h := median3_add_const (w 0) (w 1) (w 2) (-w 2)
    rw [median3_eq_zero_of_cone hpos hneg, zero_add] at h; simpa [sub_eq_add_neg] using h
  ext j; fin_cases j <;> simp [lift2To3, proj3To2, hmed_shift]

private def finProdTwoEquiv (n : ℕ) : Fin (n + 1) × Fin 2 ≃ Fin ((2 * n + 1) + 1) :=
  (finProdFinEquiv (m := n + 1) (n := 2)).trans (finCongr (by omega))

private def arrayToEuclidean (n : ℕ) (z : Fin (n + 1) → Fin 3 → ℝ) :
    EuclideanSpace ℝ (Fin ((2 * n + 1) + 1)) :=
  WithLp.toLp 2 fun k ↦ proj3To2 (z ((finProdTwoEquiv n).symm k).1) ((finProdTwoEquiv n).symm k).2

private def euclideanToArray (n : ℕ) (u : EuclideanSpace ℝ (Fin ((2 * n + 1) + 1))) :
    Fin (n + 1) → Fin 3 → ℝ :=
  fun q ↦ lift2To3 (fun b ↦ u.ofLp (finProdTwoEquiv n (q, b)))

private lemma continuous_arrayToEuclidean (n : ℕ) : Continuous (arrayToEuclidean n) := by
  have hproj : Continuous proj3To2 := continuous_pi fun i ↦ by
    fin_cases i
    · exact (continuous_apply 0).sub (continuous_apply 2)
    · exact (continuous_apply 1).sub (continuous_apply 2)
  exact (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun k ↦
    (continuous_apply ((finProdTwoEquiv n).symm k).2).comp
      (hproj.comp (continuous_apply ((finProdTwoEquiv n).symm k).1))

private lemma continuous_euclideanToArray (n : ℕ) : Continuous (euclideanToArray n) := by
  have hlift : Continuous lift2To3 := by
    have hu : Continuous (fun v : Fin 2 → ℝ ↦ (![v 0, v 1, (0 : ℝ)] : Fin 3 → ℝ)) :=
      continuous_pi fun j ↦ by
        fin_cases j
        · exact continuous_apply 0
        · exact continuous_apply 1
        · exact continuous_const
    have hmed : Continuous (fun v : Fin 2 → ℝ ↦ median3 (v 0) (v 1) 0) := by
      unfold median3; fun_prop
    exact continuous_pi fun j ↦ ((continuous_apply j).comp hu).sub hmed
  exact continuous_pi fun q ↦ hlift.comp <| continuous_pi fun b ↦
    (continuous_apply (finProdTwoEquiv n (q, b))).comp (PiLp.continuous_ofLp 2 _)

private lemma arrayToEuclidean_neg (n : ℕ) (z : Fin (n + 1) → Fin 3 → ℝ) :
    arrayToEuclidean n (-z) = -arrayToEuclidean n z := by
  ext k; simp [arrayToEuclidean, proj3To2_neg]

private lemma euclideanToArray_smul_nonneg (n : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (u : EuclideanSpace ℝ (Fin ((2 * n + 1) + 1))) :
    euclideanToArray n (r • u) = r • euclideanToArray n u := by
  ext q j
  have hfun : (fun b : Fin 2 ↦ (r • u).ofLp (finProdTwoEquiv n (q, b))) =
      r • (fun b : Fin 2 ↦ u.ofLp (finProdTwoEquiv n (q, b))) := by ext b; simp
  simp only [euclideanToArray, hfun, lift2To3_smul_nonneg hr, Pi.smul_apply]

private lemma arrayToEuclidean_euclideanToArray (n : ℕ)
    (u : EuclideanSpace ℝ (Fin ((2 * n + 1) + 1))) :
    arrayToEuclidean n (euclideanToArray n u) = u := by
  ext k; simp [arrayToEuclidean, euclideanToArray, proj3To2_lift2To3]

private lemma euclideanToArray_arrayToEuclidean {n : ℕ} {z : Fin (n + 1) → Fin 3 → ℝ}
    (hz : ∀ q : Fin (n + 1),
      (∀ i j : Fin 3, 0 < z q i → 0 < z q j → i = j) ∧
      (∀ i j : Fin 3, z q i < 0 → z q j < 0 → i = j)) :
    euclideanToArray n (arrayToEuclidean n z) = z := by
  ext q j
  have hfun : (fun b : Fin 2 ↦ (arrayToEuclidean n z).ofLp (finProdTwoEquiv n (q, b))) =
      proj3To2 (z q) := by ext b; simp [arrayToEuclidean]
  simp only [euclideanToArray, hfun, lift2To3_proj3To2 (hz q).1 (hz q).2]

private lemma l1Norm_pos_of_ne_zero {n : ℕ} {u : EuclideanSpace ℝ (Fin ((2 * n + 1) + 1))}
    (hu : u ≠ 0) :
    0 < ∑ q : Fin (n + 1), ∑ j : Fin 3, |euclideanToArray n u q j| := by
  have hne : euclideanToArray n u ≠ 0 := fun h0 ↦ hu <| by
    have h := arrayToEuclidean_euclideanToArray n u
    rw [h0] at h
    have hz : arrayToEuclidean n 0 = 0 := by
      ext k; simp only [arrayToEuclidean, Pi.zero_apply, WithLp.ofLp_toLp, PiLp.zero_apply]
      generalize ((finProdTwoEquiv n).symm k).2 = b
      fin_cases b <;> simp [proj3To2]
    exact h.symm.trans hz
  have hex : ∃ q j, euclideanToArray n u q j ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (funext fun q ↦ funext fun j ↦ hall q j)
  obtain ⟨q₀, j₀, hqj⟩ := hex
  exact Finset.sum_pos' (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    ⟨q₀, Finset.mem_univ _, Finset.sum_pos' (fun _ _ ↦ abs_nonneg _)
      ⟨j₀, Finset.mem_univ _, abs_pos.mpr hqj⟩⟩

private lemma arrayToEuclidean_ne_zero_of_mem {n : ℕ} (z : deletedJoinThreeSphere n) :
    arrayToEuclidean n z.1 ≠ 0 := fun h0 ↦ by
  have hz0 : z.1 = 0 := by
    have h := euclideanToArray_arrayToEuclidean z.2.2; rw [h0] at h
    exact h.symm.trans (by ext q j; fin_cases j <;> simp [euclideanToArray, lift2To3, median3])
  have hsum := z.2.1; rw [hz0] at hsum; simp at hsum

/-- Antipode-preserving homeomorphism from the deleted-join coordinate model
`deletedJoinThreeSphere n` onto `SphereModel (2 * n + 1)`. -/
def deletedJoinThreeHomeomorphSphereModel (n : ℕ) :
    deletedJoinThreeSphere n ≃ₜ SphereModel (2 * n + 1) :=
  let toSph : deletedJoinThreeSphere n → SphereModel (2 * n + 1) := fun z ↦
    ⟨‖arrayToEuclidean n z.1‖⁻¹ • arrayToEuclidean n z.1,
      norm_inv_smul_mem_sphereModel (arrayToEuclidean_ne_zero_of_mem z)⟩
  let l1 : EuclideanSpace ℝ (Fin ((2 * n + 1) + 1)) → ℝ := fun u ↦
    ∑ q : Fin (n + 1), ∑ j : Fin 3, |euclideanToArray n u q j|
  have hl1_pos : ∀ u : SphereModel (2 * n + 1), 0 < l1 u.1 := fun u ↦
    l1Norm_pos_of_ne_zero fun h0 ↦ by
      have h1 := mem_sphere_zero_iff_norm.mp u.2; rw [h0, norm_zero] at h1; norm_num at h1
  let fromSph : SphereModel (2 * n + 1) → deletedJoinThreeSphere n := fun u ↦
    ⟨(l1 u.1)⁻¹ • euclideanToArray n u.1, by
      have hr : 0 < (l1 u.1)⁻¹ := inv_pos.mpr (hl1_pos u)
      refine ⟨?_, fun q ↦ ⟨fun i j hi hj ↦ ?_, fun i j hi hj ↦ ?_⟩⟩
      · have hterm : ∀ q j, |((l1 u.1)⁻¹ • euclideanToArray n u.1) q j| =
            (l1 u.1)⁻¹ * |euclideanToArray n u.1 q j| := fun q j ↦ by
          simp [abs_mul, abs_of_pos hr]
        simp_rw [hterm, ← Finset.mul_sum]; exact inv_mul_cancel₀ (hl1_pos u).ne'
      · exact (sub_median3_cone _).1 i j (pos_of_mul_pos_right hi hr.le)
          (pos_of_mul_pos_right hj hr.le)
      · exact (sub_median3_cone _).2 i j (neg_of_mul_neg_right hi hr.le)
          (neg_of_mul_neg_right hj hr.le)⟩
  { toFun := toSph
    invFun := fromSph
    left_inv := fun z ↦ by
      apply Subtype.ext; set u := arrayToEuclidean n z.1
      have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr (arrayToEuclidean_ne_zero_of_mem z)
      have hE_eq : euclideanToArray n (‖u‖⁻¹ • u) = ‖u‖⁻¹ • z.1 := by
        rw [euclideanToArray_smul_nonneg n (inv_nonneg.mpr hu_pos.le),
          euclideanToArray_arrayToEuclidean z.2.2]
      have hl1_eq : l1 (‖u‖⁻¹ • u) = ‖u‖⁻¹ := by
        dsimp only [l1]; rw [hE_eq]
        have hterm : ∀ q j, |(‖u‖⁻¹ • z.1) q j| = ‖u‖⁻¹ * |z.1 q j| := fun q j ↦ by
          simp [abs_mul, abs_of_pos (inv_pos.mpr hu_pos)]
        simp_rw [hterm, ← Finset.mul_sum, z.2.1, mul_one]
      change (l1 (‖u‖⁻¹ • u))⁻¹ • euclideanToArray n (‖u‖⁻¹ • u) = z.1
      rw [hl1_eq, inv_inv, hE_eq, smul_smul, mul_inv_cancel₀ hu_pos.ne', one_smul]
    right_inv := fun u ↦ by
      apply Subtype.ext; have hr_pos : 0 < (l1 u.1)⁻¹ := inv_pos.mpr (hl1_pos u)
      have hA_eq : arrayToEuclidean n ((l1 u.1)⁻¹ • euclideanToArray n u.1) = (l1 u.1)⁻¹ • u.1 := by
        rw [← euclideanToArray_smul_nonneg n hr_pos.le, arrayToEuclidean_euclideanToArray]
      change ‖arrayToEuclidean n ((l1 u.1)⁻¹ • euclideanToArray n u.1)‖⁻¹ •
          arrayToEuclidean n ((l1 u.1)⁻¹ • euclideanToArray n u.1) = u.1
      rw [hA_eq, norm_smul, Real.norm_of_nonneg hr_pos.le, mem_sphere_zero_iff_norm.mp u.2, mul_one,
        inv_inv, smul_smul, mul_inv_cancel₀ (hl1_pos u).ne', one_smul]
    continuous_toFun := by
      have hA : Continuous (fun z : deletedJoinThreeSphere n ↦ arrayToEuclidean n z.1) :=
        (continuous_arrayToEuclidean n).comp continuous_subtype_val
      exact Continuous.subtype_mk ((hA.norm.inv₀ fun z ↦
        norm_ne_zero_iff.mpr (arrayToEuclidean_ne_zero_of_mem z)).smul hA) _
    continuous_invFun := by
      have hE : Continuous (fun u : SphereModel (2 * n + 1) ↦ euclideanToArray n u.1) :=
        (continuous_euclideanToArray n).comp continuous_subtype_val
      have hl1_cont : Continuous (fun u : SphereModel (2 * n + 1) ↦ l1 u.1) :=
        continuous_finsetSum Finset.univ fun q _ ↦
          continuous_finsetSum Finset.univ fun j _ ↦
            ((continuous_apply j).comp ((continuous_apply q).comp hE)).abs
      exact Continuous.subtype_mk ((hl1_cont.inv₀ fun u ↦ (hl1_pos u).ne').smul hE) _ }

/-- `deletedJoinThreeHomeomorphSphereModel` commutes with the antipodal involutions. -/
theorem deletedJoinThreeHomeomorphSphereModel_neg (n : ℕ) (z : deletedJoinThreeSphere n)
    (hneg : -z.1 ∈ deletedJoinThreeSphere n) :
    deletedJoinThreeHomeomorphSphereModel n ⟨-z.1, hneg⟩ =
      -deletedJoinThreeHomeomorphSphereModel n z := by
  apply Subtype.ext
  change ‖arrayToEuclidean n (-z.1)‖⁻¹ • arrayToEuclidean n (-z.1) =
    -(‖arrayToEuclidean n z.1‖⁻¹ • arrayToEuclidean n z.1)
  rw [arrayToEuclidean_neg, norm_neg, smul_neg]

end DeletedJoinSphere

/-! ### 2. Odd test map `G_φ` on `deletedJoinThreeSphere n` and its zero locus -/

section TestMapAndZeros

private lemma sum_joinThree_realization {n : ℕ}
    (x : (TauCeti.indexedJoin fun _ : Fin (n + 1) ↦ Fin 3).Realization) :
    ∑ q : Fin (n + 1), ∑ j : Fin 3, x.1 ⟨q, j⟩ = 1 := by
  rw [← Fintype.sum_sigma]
  have h := Realization.sum_eq_one (TauCeti.indexedJoin fun _ : Fin (n + 1) ↦ Fin 3) x
  rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at h

/-- Total positive-coordinate weight `∑_{q, j} max (z q j) 0`. -/
def posWeight {n : ℕ} (z : Fin (n + 1) → Fin 3 → ℝ) : ℝ :=
  ∑ q : Fin (n + 1), ∑ j : Fin 3, max (z q j) 0

/-- Total negative-coordinate weight `∑_{q, j} max (-z q j) 0`. -/
def negWeight {n : ℕ} (z : Fin (n + 1) → Fin 3 → ℝ) : ℝ :=
  ∑ q : Fin (n + 1), ∑ j : Fin 3, max (-z q j) 0

/-- Nonnegativity of `posWeight`. -/
theorem posWeight_nonneg {n : ℕ} (z : Fin (n + 1) → Fin 3 → ℝ) : 0 ≤ posWeight z :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_right _ _

/-- `negWeight (-z) = posWeight z`. -/
theorem negWeight_neg {n : ℕ} (z : Fin (n + 1) → Fin 3 → ℝ) :
    negWeight (-z) = posWeight z := by simp [negWeight, posWeight]

/-- `posWeight z + negWeight z = 1` on `deletedJoinThreeSphere n`. -/
theorem posWeight_add_negWeight_eq_one {n : ℕ} (z : deletedJoinThreeSphere n) :
    posWeight z.1 + negWeight z.1 = 1 := by
  have h : posWeight z.1 + negWeight z.1 = ∑ q : Fin (n + 1), ∑ j : Fin 3, |z.1 q j| := by
    simp only [posWeight, negWeight, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rcases le_total (z.1 q j) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h, zero_add]
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h, add_zero]
  exact h.trans z.2.1

/-- Continuity of `posWeight`. -/
theorem continuous_posWeight (n : ℕ) : Continuous (posWeight (n := n)) :=
  continuous_finsetSum Finset.univ fun q _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
    ((continuous_apply j).comp (continuous_apply q)).max continuous_const

/-- Normalized positive barycentric point in `|[3]^{*(n+1)}|`. -/
def posRealization {n : ℕ} (z : deletedJoinThreeSphere n) (ht : 0 < posWeight z.1) :
    (TauCeti.indexedJoin fun _ : Fin (n + 1) ↦ Fin 3).Realization := by
  refine ⟨Finsupp.equivFunOnFinite.symm fun v ↦ (posWeight z.1)⁻¹ * max (z.1 v.1 v.2) 0, ?_⟩
  rw [TauCeti.mem_indexedJoin_realization_iff]
  refine ⟨fun v ↦ mul_nonneg (inv_nonneg.mpr ht.le) (le_max_right _ _), ?_, fun v w hv hw hfst ↦ ?_⟩
  · rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fintype.sum_sigma]
    change ∑ q : Fin (n + 1), ∑ j : Fin 3, (posWeight z.1)⁻¹ * max (z.1 q j) 0 = 1
    simp_rw [← Finset.mul_sum]; exact inv_mul_cancel₀ ht.ne'
  · have hv' : 0 < z.1 v.1 v.2 := by
      have hm := right_ne_zero_of_mul hv
      rcases le_or_gt (z.1 v.1 v.2) 0 with h | h
      · exact absurd (max_eq_right h) hm
      · exact h
    have hw' : 0 < z.1 v.1 w.2 := by
      have hm := right_ne_zero_of_mul hw
      rcases le_or_gt (z.1 w.1 w.2) 0 with h | h
      · exact absurd (max_eq_right h) hm
      · rwa [← hfst] at h
    have h2 : v.2 = w.2 := (z.2.2 v.1).1 v.2 w.2 hv' hw'
    cases v; cases w; dsimp only at hfst h2; subst hfst; subst h2; rfl

/-- Coordinate formula for `posRealization`. -/
theorem posRealization_apply {n : ℕ} (z : deletedJoinThreeSphere n)
    (ht : 0 < posWeight z.1) (v : Σ _ : Fin (n + 1), Fin 3) :
    (posRealization z ht).1 v = (posWeight z.1)⁻¹ * max (z.1 v.1 v.2) 0 := by rfl

/-- Normalized negative barycentric point in `|[3]^{*(n+1)}|`. -/
def negRealization {n : ℕ} (z : deletedJoinThreeSphere n) (ht : 0 < negWeight z.1) :
    (TauCeti.indexedJoin fun _ : Fin (n + 1) ↦ Fin 3).Realization :=
  posRealization (deletedJoinAntipode z) ht

/-- Coordinate formula for `negRealization`. -/
theorem negRealization_apply {n : ℕ} (z : deletedJoinThreeSphere n)
    (ht : 0 < negWeight z.1) (v : Σ _ : Fin (n + 1), Fin 3) :
    (negRealization z ht).1 v = (negWeight z.1)⁻¹ * max (-z.1 v.1 v.2) 0 := by rfl

/-- `posRealization` and `negRealization` have disjoint supports. -/
theorem disjoint_support_posRealization_negRealization {n : ℕ}
    (z : deletedJoinThreeSphere n) (hpos : 0 < posWeight z.1) (hneg : 0 < negWeight z.1) :
    Disjoint (posRealization z hpos).1.support (negRealization z hneg).1.support := by
  refine Finset.disjoint_left.mpr fun v hv1 hv2 ↦ ?_
  rw [Finsupp.mem_support_iff, posRealization_apply] at hv1
  rw [Finsupp.mem_support_iff, negRealization_apply] at hv2
  have h1 : 0 < z.1 v.1 v.2 := by
    rcases le_or_gt (z.1 v.1 v.2) 0 with h | h
    · exact absurd (by simp [max_eq_right h]) hv1
    · exact h
  have h2 : 0 < -z.1 v.1 v.2 := by
    rcases le_or_gt (-z.1 v.1 v.2) 0 with h | h
    · exact absurd (by simp [max_eq_right h]) hv2
    · exact h
  linarith

/-- Continuity of `posRealization` on the open locus `0 < posWeight z`. -/
theorem continuousOn_posRealization (n : ℕ) :
    Continuous (fun z : {z : deletedJoinThreeSphere n // 0 < posWeight z.1} ↦
      posRealization z.1 z.2) := by
  have hemb :=
    (TauCeti.indexedJoin fun _ : Fin (n + 1) ↦ Fin 3).isClosedEmbedding_realization_coe
      (Set.toFinite _)
  rw [hemb.isInducing.continuous_iff]
  refine continuous_pi fun v ↦ ?_
  have ht_c : Continuous (fun z : {z : deletedJoinThreeSphere n // 0 < posWeight z.1} ↦
      posWeight z.1.1) :=
    (continuous_posWeight n).comp (continuous_subtype_val.comp continuous_subtype_val)
  have hcoord : Continuous (fun z : {z : deletedJoinThreeSphere n // 0 < posWeight z.1} ↦
      z.1.1 v.1 v.2) :=
    (continuous_apply v.2).comp ((continuous_apply v.1).comp
      (continuous_subtype_val.comp continuous_subtype_val))
  exact (ht_c.inv₀ fun z ↦ z.2.ne').mul (hcoord.max continuous_const)

private def scaledPosMap {n : ℕ}
    (φ : (TauCeti.indexedJoin fun _ : Fin (n + 1) ↦ Fin 3).Realization →
      EuclideanSpace ℝ (Fin (2 * n)))
    (z : deletedJoinThreeSphere n) : EuclideanSpace ℝ (Fin (2 * n)) :=
  if ht : 0 < posWeight z.1 then posWeight z.1 • φ (posRealization z ht) else 0

private lemma continuous_scaledPosMap {n : ℕ}
    {φ : (TauCeti.indexedJoin fun _ : Fin (n + 1) ↦ Fin 3).Realization →
      EuclideanSpace ℝ (Fin (2 * n))} (hφ : Continuous φ) :
    Continuous (scaledPosMap φ) := by
  obtain ⟨B, hB⟩ := (isCompact_univ.image hφ).isBounded.exists_norm_le
  have hB_nonneg : 0 ≤ B :=
    (norm_nonneg (φ ((TauCeti.indexedJoin fun _ : Fin (n + 1) ↦ Fin 3).vertex ⟨0, 0⟩))).trans
      (hB _ ⟨_, trivial, rfl⟩)
  rw [continuous_iff_continuousAt]; intro z₀
  by_cases ht₀ : 0 < posWeight z₀.1
  · let U : Set (deletedJoinThreeSphere n) := {z | 0 < posWeight z.1}
    have hU_open : IsOpen U :=
      isOpen_lt continuous_const ((continuous_posWeight n).comp continuous_subtype_val)
    have hcontU : Continuous (fun z : U ↦ scaledPosMap φ z.1) := by
      have heq : (fun z : U ↦ scaledPosMap φ z.1) =
          fun z : U ↦ posWeight z.1.1 • φ (posRealization z.1 z.2) := funext fun z ↦
        dite_eq_left z.2
      rw [heq]
      exact ((continuous_posWeight n).comp
        (continuous_subtype_val.comp continuous_subtype_val)).smul
        (hφ.comp (continuousOn_posRealization n))
    exact (continuousOn_iff_continuous_domRestrict.mpr hcontU).continuousAt (hU_open.mem_nhds ht₀)
  · have ht0 : posWeight z₀.1 = 0 := le_antisymm (not_lt.mp ht₀) (posWeight_nonneg z₀.1)
    rw [Metric.continuousAt_iff']; intro ε hε
    have hnhds : {z : deletedJoinThreeSphere n | posWeight z.1 < ε / (B + 1)} ∈ 𝓝 z₀ :=
      (isOpen_lt ((continuous_posWeight n).comp continuous_subtype_val) continuous_const).mem_nhds
        (by change posWeight z₀.1 < ε / (B + 1); rw [ht0]; positivity)
    filter_upwards [hnhds] with z hz
    rw [dist_eq_norm, show scaledPosMap φ z₀ = 0 by simp [scaledPosMap, ht₀], sub_zero]
    by_cases htz : 0 < posWeight z.1
    · rw [scaledPosMap, dite_eq_left htz, norm_smul, Real.norm_of_nonneg htz.le]
      calc posWeight z.1 * ‖φ (posRealization z htz)‖
          ≤ posWeight z.1 * B := mul_le_mul_of_nonneg_left (hB _ ⟨_, trivial, rfl⟩) htz.le
        _ ≤ posWeight z.1 * (B + 1) := mul_le_mul_of_nonneg_left (by linarith) htz.le
        _ < (ε / (B + 1)) * (B + 1) := mul_lt_mul_of_pos_right hz (by positivity)
        _ = ε := div_mul_cancel₀ ε (by positivity)
    · rw [scaledPosMap, dite_eq_right htz, norm_zero]; exact hε

/-- Continuous odd double-point test map on `deletedJoinThreeSphere n`. -/
def joinTestMap {n : ℕ}
    (φ : (TauCeti.indexedJoin fun _ : Fin (n + 1) ↦ Fin 3).Realization →
      EuclideanSpace ℝ (Fin (2 * n)))
    (z : deletedJoinThreeSphere n) : EuclideanSpace ℝ (Fin (2 * n + 1)) :=
  WithLp.toLp 2 <| Fin.snoc
    ((scaledPosMap φ z - scaledPosMap φ (deletedJoinAntipode z)).ofLp)
    (posWeight z.1 - negWeight z.1)

/-- Continuity of `joinTestMap`. -/
theorem continuous_joinTestMap {n : ℕ}
    {φ : (TauCeti.indexedJoin fun _ : Fin (n + 1) ↦ Fin 3).Realization →
      EuclideanSpace ℝ (Fin (2 * n))} (hφ : Continuous φ) :
    Continuous (joinTestMap φ) := by
  have hant : Continuous (deletedJoinAntipode (n := n)) :=
    Continuous.subtype_mk (continuous_neg.comp continuous_subtype_val) _
  have hvec : Continuous (fun z : deletedJoinThreeSphere n ↦
      (scaledPosMap φ z - scaledPosMap φ (deletedJoinAntipode z)).ofLp) :=
    (PiLp.continuous_ofLp 2 _).comp
      ((continuous_scaledPosMap hφ).sub ((continuous_scaledPosMap hφ).comp hant))
  have hsc : Continuous (fun z : deletedJoinThreeSphere n ↦ posWeight z.1 - negWeight z.1) :=
    ((continuous_posWeight n).comp continuous_subtype_val).sub
      (((continuous_posWeight n).comp continuous_neg).comp continuous_subtype_val)
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦ ?_)
  refine Fin.lastCases (by simpa [Fin.snoc_last] using hsc) (fun i ↦ ?_) k
  simp_rw [Fin.snoc_castSucc]
  exact (continuous_apply i).comp hvec

/-- Oddness of `joinTestMap` under `deletedJoinAntipode`. -/
theorem joinTestMap_antipode {n : ℕ}
    (φ : (TauCeti.indexedJoin fun _ : Fin (n + 1) ↦ Fin 3).Realization →
      EuclideanSpace ℝ (Fin (2 * n)))
    (z : deletedJoinThreeSphere n) :
    joinTestMap φ (deletedJoinAntipode z) = -joinTestMap φ z := by
  have hinv : deletedJoinAntipode (deletedJoinAntipode z) = z := by
    apply Subtype.ext; simp [deletedJoinAntipode]
  ext k
  refine Fin.lastCases ?_ (fun i ↦ ?_) k
  · simp only [joinTestMap, PiLp.neg_apply, WithLp.ofLp_toLp, Fin.snoc_last, deletedJoinAntipode,
      negWeight_neg]; change negWeight z.1 - posWeight z.1 = -(posWeight z.1 - negWeight z.1); ring
  · simp only [joinTestMap, PiLp.neg_apply, WithLp.ofLp_toLp, Fin.snoc_castSucc, hinv]; simp

/-- Zero locus characterization of `joinTestMap`. -/
theorem joinTestMap_eq_zero_iff {n : ℕ}
    (φ : (TauCeti.indexedJoin fun _ : Fin (n + 1) ↦ Fin 3).Realization →
      EuclideanSpace ℝ (Fin (2 * n)))
    (z : deletedJoinThreeSphere n) :
    joinTestMap φ z = 0 ↔
      ∃ (hpos : 0 < posWeight z.1) (hneg : 0 < negWeight z.1),
        posWeight z.1 = 1 / 2 ∧ negWeight z.1 = 1 / 2 ∧
        φ (posRealization z hpos) = φ (negRealization z hneg) := by
  have hsum := posWeight_add_negWeight_eq_one z
  constructor
  · intro h0
    have hlast : posWeight z.1 - negWeight z.1 = 0 := by
      have := congrArg (fun w : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦ w.ofLp (Fin.last (2 * n))) h0
      simpa [joinTestMap] using this
    have hp : posWeight z.1 = 1 / 2 := by linarith
    have hn : negWeight z.1 = 1 / 2 := by linarith
    have hpos : 0 < posWeight z.1 := by linarith
    have hneg : 0 < negWeight z.1 := by linarith
    refine ⟨hpos, hneg, hp, hn, ?_⟩
    have hdiff : scaledPosMap φ z - scaledPosMap φ (deletedJoinAntipode z) = 0 := by
      ext i
      have := congrArg (fun w : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦ w.ofLp i.castSucc) h0
      simpa [joinTestMap] using this
    have heq := sub_eq_zero.mp hdiff
    have h1 : scaledPosMap φ z = (1 / 2 : ℝ) • φ (posRealization z hpos) := by
      rw [scaledPosMap, dite_eq_left hpos, hp]
    have h2 : scaledPosMap φ (deletedJoinAntipode z) = (1 / 2 : ℝ) • φ (negRealization z hneg) := by
      have hpos' : 0 < posWeight (deletedJoinAntipode z).1 := hneg
      rw [scaledPosMap, dite_eq_left hpos']
      change negWeight z.1 • φ (negRealization z hneg) = _; rw [hn]
    rw [h1, h2] at heq; exact smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0) heq
  · rintro ⟨hpos, hneg, hp, hn, hφeq⟩
    ext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · simp only [joinTestMap, WithLp.ofLp_toLp, Fin.snoc_last, PiLp.zero_apply]; linarith
    · simp only [joinTestMap, WithLp.ofLp_toLp, Fin.snoc_castSucc, PiLp.zero_apply]
      have hpos' : 0 < posWeight (deletedJoinAntipode z).1 := hneg
      have h1 : scaledPosMap φ z = (1 / 2 : ℝ) • φ (posRealization z hpos) := by
        rw [scaledPosMap, dite_eq_left hpos, hp]
      have h2 : scaledPosMap φ (deletedJoinAntipode z) =
          (1 / 2 : ℝ) • φ (negRealization z hneg) := by
        rw [scaledPosMap, dite_eq_left hpos']
        change negWeight z.1 • φ (negRealization z hneg) = _; rw [hn]
      rw [h1, h2, hφeq, sub_self]; rfl

/-- Convex mixing of disjoint-support points in `|[3]^{*(n+1)}|` into `deletedJoinThreeSphere n`. -/
def mixToDeletedJoin {n : ℕ} (x y : (TauCeti.indexedJoin fun _ : Fin (n + 1) ↦ Fin 3).Realization)
    (hdisj : Disjoint x.1.support y.1.support) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    deletedJoinThreeSphere n :=
  ⟨fun q j ↦ t * x.1 ⟨q, j⟩ - (1 - t) * y.1 ⟨q, j⟩, by
    have ht1_pos : 0 < 1 - t := sub_pos.mpr ht1
    have hzero : ∀ q j, x.1 ⟨q, j⟩ = 0 ∨ y.1 ⟨q, j⟩ = 0 := fun q j ↦ by
      by_contra h; push Not at h
      exact Finset.disjoint_left.mp hdisj
        (Finsupp.mem_support_iff.mpr h.1) (Finsupp.mem_support_iff.mpr h.2)
    have habs : ∀ q j, |t * x.1 ⟨q, j⟩ - (1 - t) * y.1 ⟨q, j⟩| =
        t * x.1 ⟨q, j⟩ + (1 - t) * y.1 ⟨q, j⟩ := fun q j ↦ by
      rcases hzero q j with hx | hy
      · rw [hx, mul_zero, zero_sub, zero_add, abs_neg,
          abs_of_nonneg (mul_nonneg ht1_pos.le (Realization.nonneg _ y _))]
      · rw [hy, mul_zero, sub_zero, add_zero,
          abs_of_nonneg (mul_nonneg ht0.le (Realization.nonneg _ x _))]
    refine ⟨?_, fun q ↦ ⟨fun i j hi hj ↦ ?_, fun i j hi hj ↦ ?_⟩⟩
    · simp_rw [habs, Finset.sum_add_distrib, ← Finset.mul_sum,
        sum_joinThree_realization x, sum_joinThree_realization y]; ring
    · have hi' : 0 < x.1 ⟨q, i⟩ :=
        pos_of_mul_pos_right (by linarith [mul_nonneg ht1_pos.le (Realization.nonneg _ y ⟨q, i⟩)])
          ht0.le
      have hj' : 0 < x.1 ⟨q, j⟩ :=
        pos_of_mul_pos_right (by linarith [mul_nonneg ht1_pos.le (Realization.nonneg _ y ⟨q, j⟩)])
          ht0.le
      by_contra hne
      rcases TauCeti.realization_apply_eq_zero_of_fst_eq (x := x)
          (v := ⟨q, i⟩) (w := ⟨q, j⟩) rfl (fun h ↦ hne (by injection h)) with h | h <;> linarith
    · have hi' : 0 < y.1 ⟨q, i⟩ :=
        pos_of_mul_pos_right (by linarith [mul_nonneg ht0.le (Realization.nonneg _ x ⟨q, i⟩)])
          ht1_pos.le
      have hj' : 0 < y.1 ⟨q, j⟩ :=
        pos_of_mul_pos_right (by linarith [mul_nonneg ht0.le (Realization.nonneg _ x ⟨q, j⟩)])
          ht1_pos.le
      by_contra hne
      rcases TauCeti.realization_apply_eq_zero_of_fst_eq (x := y)
          (v := ⟨q, i⟩) (w := ⟨q, j⟩) rfl (fun h ↦ hne (by injection h)) with h | h <;> linarith⟩

/-- Positive weight of `mixToDeletedJoin`. -/
theorem posWeight_mixToDeletedJoin {n : ℕ}
    (x y : (TauCeti.indexedJoin fun _ : Fin (n + 1) ↦ Fin 3).Realization)
    (hdisj : Disjoint x.1.support y.1.support) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    posWeight (mixToDeletedJoin x y hdisj t ht0 ht1).1 = t := by
  have ht1_pos : 0 < 1 - t := sub_pos.mpr ht1
  have hterm : ∀ q j, max (t * x.1 ⟨q, j⟩ - (1 - t) * y.1 ⟨q, j⟩) 0 = t * x.1 ⟨q, j⟩ :=
    fun q j ↦ by
      by_cases hx : x.1 ⟨q, j⟩ = 0
      · rw [hx, mul_zero, zero_sub]
        exact max_eq_right (by linarith [mul_nonneg ht1_pos.le (Realization.nonneg _ y ⟨q, j⟩)])
      · have hy : y.1 ⟨q, j⟩ = 0 := Finsupp.notMem_support_iff.mp fun hy ↦
          Finset.disjoint_left.mp hdisj (Finsupp.mem_support_iff.mpr hx) hy
        rw [hy, mul_zero, sub_zero]
        exact max_eq_left (mul_nonneg ht0.le (Realization.nonneg _ x ⟨q, j⟩))
  change ∑ q : Fin (n + 1), ∑ j : Fin 3, max (t * x.1 ⟨q, j⟩ - (1 - t) * y.1 ⟨q, j⟩) 0 = t
  simp_rw [hterm, ← Finset.mul_sum, sum_joinThree_realization x, mul_one]

/-- Negative weight of `mixToDeletedJoin`. -/
theorem negWeight_mixToDeletedJoin {n : ℕ}
    (x y : (TauCeti.indexedJoin fun _ : Fin (n + 1) ↦ Fin 3).Realization)
    (hdisj : Disjoint x.1.support y.1.support) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    negWeight (mixToDeletedJoin x y hdisj t ht0 ht1).1 = 1 - t := by
  have h := posWeight_add_negWeight_eq_one (mixToDeletedJoin x y hdisj t ht0 ht1)
  rw [posWeight_mixToDeletedJoin] at h; linarith

/-- Positive barycentric point of `mixToDeletedJoin`. -/
theorem posRealization_mixToDeletedJoin {n : ℕ}
    (x y : (TauCeti.indexedJoin fun _ : Fin (n + 1) ↦ Fin 3).Realization)
    (hdisj : Disjoint x.1.support y.1.support) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (hpos : 0 < posWeight (mixToDeletedJoin x y hdisj t ht0 ht1).1) :
    posRealization (mixToDeletedJoin x y hdisj t ht0 ht1) hpos = x := by
  have ht1_pos : 0 < 1 - t := sub_pos.mpr ht1
  apply Subtype.ext; ext ⟨q, j⟩
  rw [posRealization_apply, posWeight_mixToDeletedJoin]
  change t⁻¹ * max (t * x.1 ⟨q, j⟩ - (1 - t) * y.1 ⟨q, j⟩) 0 = x.1 ⟨q, j⟩
  by_cases hx : x.1 ⟨q, j⟩ = 0
  · rw [hx, mul_zero, zero_sub,
      max_eq_right (by linarith [mul_nonneg ht1_pos.le (Realization.nonneg _ y ⟨q, j⟩)]), mul_zero]
  · have hy : y.1 ⟨q, j⟩ = 0 := Finsupp.notMem_support_iff.mp fun hy ↦
      Finset.disjoint_left.mp hdisj (Finsupp.mem_support_iff.mpr hx) hy
    rw [hy, mul_zero, sub_zero, max_eq_left (mul_nonneg ht0.le (Realization.nonneg _ x ⟨q, j⟩)),
      ← mul_assoc, inv_mul_cancel₀ ht0.ne', one_mul]

/-- Negative barycentric point of `mixToDeletedJoin`. -/
theorem negRealization_mixToDeletedJoin {n : ℕ}
    (x y : (TauCeti.indexedJoin fun _ : Fin (n + 1) ↦ Fin 3).Realization)
    (hdisj : Disjoint x.1.support y.1.support) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (hneg : 0 < negWeight (mixToDeletedJoin x y hdisj t ht0 ht1).1) :
    negRealization (mixToDeletedJoin x y hdisj t ht0 ht1) hneg = y := by
  have ht1_pos : 0 < 1 - t := sub_pos.mpr ht1
  apply Subtype.ext; ext ⟨q, j⟩
  rw [negRealization_apply, negWeight_mixToDeletedJoin]
  change (1 - t)⁻¹ * max (-(t * x.1 ⟨q, j⟩ - (1 - t) * y.1 ⟨q, j⟩)) 0 = y.1 ⟨q, j⟩
  by_cases hy : y.1 ⟨q, j⟩ = 0
  · rw [hy, mul_zero, sub_zero,
      max_eq_right (by linarith [mul_nonneg ht0.le (Realization.nonneg _ x ⟨q, j⟩)]), mul_zero]
  · have hx : x.1 ⟨q, j⟩ = 0 := Finsupp.notMem_support_iff.mp fun hx ↦
      Finset.disjoint_left.mp hdisj hx (Finsupp.mem_support_iff.mpr hy)
    rw [hx, mul_zero, zero_sub, neg_neg,
      max_eq_left (mul_nonneg ht1_pos.le (Realization.nonneg _ y ⟨q, j⟩)),
      ← mul_assoc, inv_mul_cancel₀ ht1_pos.ne', one_mul]

/-- Recovery of `z` from `posRealization` and `negRealization` via `mixToDeletedJoin`. -/
theorem mixToDeletedJoin_pos_neg {n : ℕ} (z : deletedJoinThreeSphere n)
    (hpos : 0 < posWeight z.1) (hneg : 0 < negWeight z.1) :
    mixToDeletedJoin (posRealization z hpos) (negRealization z hneg)
      (disjoint_support_posRealization_negRealization z hpos hneg) (posWeight z.1) hpos
      (by linarith [posWeight_add_negWeight_eq_one z]) = z := by
  apply Subtype.ext; ext q j
  have h1t : 1 - posWeight z.1 = negWeight z.1 := by linarith [posWeight_add_negWeight_eq_one z]
  change posWeight z.1 * (posRealization z hpos).1 ⟨q, j⟩ -
      (1 - posWeight z.1) * (negRealization z hneg).1 ⟨q, j⟩ = z.1 q j
  rw [h1t, posRealization_apply, negRealization_apply,
    ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul,
    ← mul_assoc, mul_inv_cancel₀ hneg.ne', one_mul]
  rcases le_total (z.1 q j) 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring

/-- Swapping arguments of `mixToDeletedJoin` at weight `1 / 2` applies `deletedJoinAntipode`. -/
theorem mixToDeletedJoin_half_swap {n : ℕ}
    (x y : (TauCeti.indexedJoin fun _ : Fin (n + 1) ↦ Fin 3).Realization)
    (hdisj : Disjoint x.1.support y.1.support) :
    mixToDeletedJoin y x hdisj.symm (1 / 2) (by norm_num) (by norm_num) =
      deletedJoinAntipode (mixToDeletedJoin x y hdisj (1 / 2) (by norm_num) (by norm_num)) := by
  apply Subtype.ext; ext q j
  change (1 / 2 : ℝ) * y.1 ⟨q, j⟩ - (1 - 1 / 2) * x.1 ⟨q, j⟩ =
    -((1 / 2 : ℝ) * x.1 ⟨q, j⟩ - (1 - 1 / 2) * y.1 ⟨q, j⟩); ring

/-- Every face of `[3]^{*(n+1)}` has cardinality at most `n + 1`. -/
theorem card_face_le_joinThree {n : ℕ} {s : Finset (Σ _ : Fin (n + 1), Fin 3)}
    (hs : s ∈ (TauCeti.indexedJoin fun _ : Fin (n + 1) ↦ Fin 3)) : s.card ≤ n + 1 := by
  have h1 := TauCeti.card_image_fst_eq_of_mem_indexedJoin hs
  have h2 : (@Finset.image _ _ (Classical.decEq _) Sigma.fst s).card ≤
      Fintype.card (Fin (n + 1)) := Finset.card_le_univ _
  rw [Fintype.card_fin] at h2; exact h1.symm.trans_le h2

end TestMapAndZeros


/-- Underlying array of `deletedJoinAntipode z`. -/
@[simp]
theorem deletedJoinAntipode_val {n : ℕ} (z : deletedJoinThreeSphere n) :
    (deletedJoinAntipode z).1 = -z.1 := by
  rfl

/-- Coordinate formula for `mixToDeletedJoin`. -/
@[simp]
theorem mixToDeletedJoin_apply {n : ℕ}
    (x y : (TauCeti.indexedJoin fun _ : Fin (n + 1) ↦ Fin 3).Realization)
    (hdisj : Disjoint x.1.support y.1.support) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (q : Fin (n + 1)) (j : Fin 3) :
    (mixToDeletedJoin x y hdisj t ht0 ht1).1 q j =
      t * x.1 ⟨q, j⟩ - (1 - t) * y.1 ⟨q, j⟩ := by
  rfl

/-- Coordinate formula for `joinTestMap` on the first `2 * n` coordinates when `posWeight` and
`negWeight` are strictly positive. -/
theorem joinTestMap_of_pos {n : ℕ}
    (φ : (TauCeti.indexedJoin fun _ : Fin (n + 1) ↦ Fin 3).Realization →
      EuclideanSpace ℝ (Fin (2 * n)))
    (z : deletedJoinThreeSphere n) (hp : 0 < posWeight z.1) (hn : 0 < negWeight z.1) :
    joinTestMap φ z =
      WithLp.toLp 2 (Fin.snoc
        ((posWeight z.1 • φ (posRealization z hp) -
          negWeight z.1 • φ (negRealization z hn)).ofLp)
        (posWeight z.1 - negWeight z.1)) := by
  have hpos' : 0 < posWeight (deletedJoinAntipode z).1 := hn
  simp only [joinTestMap, scaledPosMap, dite_eq_left hp, dite_eq_left hpos']; rfl

end AlgebraicTopology
