module

public import PaperLib.Algebra.ClusterAlgebra.ScatteringChamber

import PaperLib.Algebra.ClusterScattering.ScatteringMutation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unimodular Lifting and Cluster-Chamber Disjointness

Using the cluster-chamber constancy and facet wall-crossing theorems from
`PaperLib.Algebra.ClusterAlgebra.ScatteringChamber`, this module establishes:

* `PaperLib.ClusterAlgebra.ySeedAtWord_unimodularLift_map_inl_full`: block structure of the lifted
  tropical `Y`-seed under mutable mutations `w.map Sum.inl`.
* `PaperLib.ClusterAlgebra.exists_lift_mem_clusterCone`: lifting a point in `clusterCone d B₀ w`
  to the unimodular lift `unimodularLiftMatrix B₀`.
* `PaperLib.ClusterAlgebra.exists_clusterCone_ek_sign`: every cluster chamber of an arbitrary
  skew-symmetrizable matrix lies strictly on one side of each coordinate hyperplane `e_k^⊥`.
* `PaperLib.ClusterAlgebra.clusterCone_eq_of_inter_nonempty`: any two intersecting open cluster
  cones coincide and have row-permuted `c`-matrices.

## References

* M. Gross, P. Hacking, S. Keel, and M. Kontsevich, *Canonical bases for cluster algebras*,
  J. Amer. Math. Soc. **31** (2018), no. 2, 497--608, Theorem 1.24 and Section 5.
  DOI: `10.1090/jams/890`.
-/

public section

namespace PaperLib.ClusterAlgebra

open Matrix TauCeti

private lemma cVectorSign_inl_of_inr_zero' {I : Type*} [Fintype I] {c : I ⊕ I → ℤ}
    (hr : ∀ j : I, c (Sum.inr j) = 0) :
    cVectorSign c = cVectorSign (fun j : I ↦ c (Sum.inl j)) := by
  by_cases h : ∃ j : I, 0 < c (Sum.inl j)
  · rw [cVectorSign_eq_one_iff.mpr h, cVectorSign_eq_one_iff]
    obtain ⟨j, hj⟩ := h
    exact ⟨Sum.inl j, hj⟩
  · have hle : ∀ j : I, c (Sum.inl j) ≤ 0 := fun j ↦ not_lt.mp fun hj ↦ h ⟨j, hj⟩
    rw [cVectorSign_eq_neg_one_iff.mpr hle, cVectorSign_eq_neg_one_iff]
    rintro (j | j)
    · exact hle j
    · simp [hr j]

/-- Block structure of `ySeedAtWord (unimodularLiftMatrix B₀) (w.map Sum.inl)` along mutable
mutations `w : List I`: the `inl-inl` blocks match `ySeedAtWord B₀ w`, the `inl-inr` block of
`cMatrix` vanishes, and the `inr-inr` block of `cMatrix` stays the identity matrix `1`. -/
theorem ySeedAtWord_unimodularLift_map_inl_full {I : Type*} [Fintype I] [DecidableEq I]
    (B₀ : Matrix I I ℤ) (w : List I) :
    (∀ i j : I, (ySeedAtWord (unimodularLiftMatrix B₀) (w.map Sum.inl)).exchange
        (Sum.inl i) (Sum.inl j) = (ySeedAtWord B₀ w).exchange i j) ∧
    (∀ i j : I, (ySeedAtWord (unimodularLiftMatrix B₀) (w.map Sum.inl)).cMatrix
        (Sum.inl i) (Sum.inl j) = (ySeedAtWord B₀ w).cMatrix i j) ∧
    (∀ i j : I, (ySeedAtWord (unimodularLiftMatrix B₀) (w.map Sum.inl)).cMatrix
        (Sum.inl i) (Sum.inr j) = 0) ∧
    (∀ i j : I, (ySeedAtWord (unimodularLiftMatrix B₀) (w.map Sum.inl)).cMatrix
        (Sum.inr i) (Sum.inr j) = (1 : Matrix I I ℤ) i j) := by
  induction w using List.reverseRecOn with
  | nil =>
    refine ⟨fun i j ↦ rfl, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
    · simp [Matrix.one_apply]
    · simp
    · simp [Matrix.one_apply]
  | append_singleton u k ih =>
    rcases ih with ⟨hB, hC, hC0, hCrr⟩
    rw [List.map_append, List.map_singleton, ySeedAtWord_append_singleton,
      ySeedAtWord_append_singleton]
    have hsign : cVectorSign ((ySeedAtWord (unimodularLiftMatrix B₀) (u.map Sum.inl)).cMatrix
        (Sum.inl k)) = cVectorSign ((ySeedAtWord B₀ u).cMatrix k) := by
      rw [cVectorSign_inl_of_inr_zero' (fun j ↦ hC0 k j)]
      congr 1; ext j; exact hC k j
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
    · simp only [TropicalYSeed.mutate_exchange]
      by_cases hi : i = k
      · subst hi
        rw [squareMatrixMutation_apply_row, squareMatrixMutation_apply_row, hB]
      · by_cases hj : j = k
        · subst hj
          rw [squareMatrixMutation_apply_col, squareMatrixMutation_apply_col, hB]
        · have hi' : (Sum.inl i : I ⊕ I) ≠ Sum.inl k := fun h ↦ hi (Sum.inl.inj h)
          have hj' : (Sum.inl j : I ⊕ I) ≠ Sum.inl k := fun h ↦ hj (Sum.inl.inj h)
          rw [squareMatrixMutation_apply_of_ne hi' hj', squareMatrixMutation_apply_of_ne hi hj,
            hB i j, hB i k, hB k j]
    · simp only [TropicalYSeed.mutate_cMatrix, cMatrixMutation_apply]
      by_cases hi : i = k
      · subst hi; simp [hC]
      · have hi' : (Sum.inl i : I ⊕ I) ≠ Sum.inl k := fun h ↦ hi (Sum.inl.inj h)
        simp only [hi, hi', ↓reduceIte, hsign, hB k i, hC i j, hC k j]
    · simp only [TropicalYSeed.mutate_cMatrix, cMatrixMutation_apply]
      by_cases hi : i = k
      · subst hi; simp [hC0]
      · have hi' : (Sum.inl i : I ⊕ I) ≠ Sum.inl k := fun h ↦ hi (Sum.inl.inj h)
        simp only [hi', ↓reduceIte, hC0 i j, hC0 k j, mul_zero, add_zero]
    · simp only [TropicalYSeed.mutate_cMatrix, cMatrixMutation_apply]
      have hne : (Sum.inr i : I ⊕ I) ≠ Sum.inl k := Sum.inr_ne_inl
      simp only [hne, ↓reduceIte, hC0 k j, hCrr i j, mul_zero, add_zero]

/-- Weighted pairing of an `inl` row of the lifted `c`-matrix with `Sum.elim q r` equals the
base pairing with `q`. -/
theorem weightedDotQ_unimodularLift_inl {I : Type*} [Fintype I] [DecidableEq I]
    (B₀ : Matrix I I ℤ) (d : I → ℤ) (w : List I) (i : I) (q r : I → ℚ) :
    weightedDotQ (unimodularLiftSymmetrizer d)
        (ratRow (ySeedAtWord (unimodularLiftMatrix B₀) (w.map Sum.inl)).cMatrix (Sum.inl i))
        (Sum.elim q r) =
      weightedDotQ d (ratRow (ySeedAtWord B₀ w).cMatrix i) q := by
  have hfull := ySeedAtWord_unimodularLift_map_inl_full B₀ w
  rw [weightedDotQ_def, weightedDotQ_def, Fintype.sum_sum_type]
  have h2 : ∑ j : I,
      (unimodularLiftSymmetrizer d (Sum.inr j) : ℚ) *
        ratRow (ySeedAtWord (unimodularLiftMatrix B₀) (w.map Sum.inl)).cMatrix
          (Sum.inl i) (Sum.inr j) *
        Sum.elim q r (Sum.inr j) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [ratRow_apply, hfull.2.2.1 i j]
  rw [h2, add_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [unimodularLiftSymmetrizer_inl, ratRow_apply, hfull.2.1 i j]

/-- Lifting any point `q : I → ℚ` to `Sum.elim q (fun _ ↦ M)` for sufficiently large `M` makes all
`inr`-row pairings positive simultaneously for a finite family of words. -/
theorem exists_large_inr_pos {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} (hd : ∀ i, 0 < d i) (q : I → ℚ) (ws : List (List I)) :
    ∃ M : ℚ, ∀ w ∈ ws, ∀ i : I,
      0 < weightedDotQ (unimodularLiftSymmetrizer d)
        (ratRow (ySeedAtWord (unimodularLiftMatrix B₀) (w.map Sum.inl)).cMatrix (Sum.inr i))
        (Sum.elim q (fun _ ↦ M)) := by
  let f : List I → I → ℚ := fun w i ↦
    ∑ j : I, (d j : ℚ) *
      ((ySeedAtWord (unimodularLiftMatrix B₀) (w.map Sum.inl)).cMatrix (Sum.inr i) (Sum.inl j) :
        ℚ) * q j
  have hpair : ∀ (w : List I) (i : I) (M : ℚ),
      weightedDotQ (unimodularLiftSymmetrizer d)
        (ratRow (ySeedAtWord (unimodularLiftMatrix B₀) (w.map Sum.inl)).cMatrix (Sum.inr i))
        (Sum.elim q (fun _ ↦ M)) = f w i + (d i : ℚ) * M := by
    intro w i M
    have hrr := (ySeedAtWord_unimodularLift_map_inl_full B₀ w).2.2.2
    rw [weightedDotQ_def, Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ by
        simp [unimodularLiftSymmetrizer_inl, ratRow_apply]
    · rw [Finset.sum_eq_single i]
      · simp [unimodularLiftSymmetrizer_inr, ratRow_apply, hrr i i]
      · intro j _ hji
        simp [unimodularLiftSymmetrizer_inr, ratRow_apply, hrr i j, Ne.symm hji]
      · intro h; exact absurd (Finset.mem_univ i) h
  let M : ℚ := 1 + ∑ w ∈ ws.toFinset, ∑ i : I, |f w i|
  refine ⟨M, fun w hw i ↦ ?_⟩
  rw [hpair w i M]
  have h1 : |f w i| ≤ ∑ i' : I, |f w i'| :=
    Finset.single_le_sum (f := fun i' ↦ |f w i'|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
  have h2 : (∑ i' : I, |f w i'|) ≤ ∑ w' ∈ ws.toFinset, ∑ i' : I, |f w' i'| :=
    Finset.single_le_sum (f := fun w' ↦ ∑ i' : I, |f w' i'|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (List.mem_toFinset.mpr hw)
  have hM_ge : |f w i| + 1 ≤ M := by linarith
  have hdi : (1 : ℚ) ≤ (d i : ℚ) := by
    have : 1 ≤ d i := hd i
    exact_mod_cast this
  have hM_pos : 0 < M := by linarith [abs_nonneg (f w i)]
  have hdiM : M ≤ (d i : ℚ) * M := by nlinarith
  linarith [neg_abs_le (f w i)]

/-- Lifting a point `q ∈ clusterCone d B₀ w` to `Sum.elim q (fun _ ↦ M)` places it in the lifted
cluster cone for sufficiently large `M`. -/
theorem exists_lift_mem_clusterCone {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} (hd : ∀ i, 0 < d i) {w : List I} {q : I → ℚ}
    (hq : q ∈ clusterCone d B₀ w) :
    ∃ M : ℚ, Sum.elim q (fun _ ↦ M) ∈
      clusterCone (unimodularLiftSymmetrizer d) (unimodularLiftMatrix B₀) (w.map Sum.inl) := by
  obtain ⟨M, hM⟩ := exists_large_inr_pos (B₀ := B₀) hd q [w]
  refine ⟨M, mem_clusterCone_iff.mpr ?_⟩
  rintro (i | i)
  · rw [weightedDotQ_unimodularLift_inl]
    exact (mem_clusterCone_iff.mp hq) i
  · exact hM w (by simp) i

/-- Every cluster cone of an arbitrary skew-symmetrizable matrix `(B₀, d)` lies strictly on one
side of each coordinate hyperplane `e_k^⊥`. -/
theorem exists_clusterCone_ek_sign {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d) (w : List I) (k : I) :
    ∃ ε : Bool, ∀ q ∈ clusterCone d B₀ w, if ε then 0 < q k else q k < 0 := by
  have hBlift := isSkewSymmetrizer_unimodularLiftMatrix hB₀
  have hUlift := isUnit_det_unimodularLiftMatrix B₀
  obtain ⟨ε, hε⟩ := exists_ek_sign_of_cone_const hBlift hUlift (w.map Sum.inl) (Sum.inl k)
    (canonicalDiagram_const_on_clusterCone hBlift hUlift (w.map Sum.inl) le_rfl)
  refine ⟨ε, fun q hq ↦ ?_⟩
  obtain ⟨M, hM⟩ := exists_lift_mem_clusterCone hB₀.pos hq
  simpa using hε (Sum.elim q (fun _ ↦ M)) hM

private lemma weightedDotQ_add_right {I : Type*} [Fintype I] (d : I → ℤ) (v x y : I → ℚ) :
    weightedDotQ d v (x + y) = weightedDotQ d v x + weightedDotQ d v y := by
  simp only [weightedDotQ_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma weightedDotQ_smul_right {I : Type*} [Fintype I] (d : I → ℤ) (v : I → ℚ) (c : ℚ)
    (x : I → ℚ) :
    weightedDotQ d v (c • x) = c * weightedDotQ d v x := by
  simp only [weightedDotQ_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma weightedDotQ_sub_right {I : Type*} [Fintype I] (d : I → ℤ) (v x y : I → ℚ) :
    weightedDotQ d v (x - y) = weightedDotQ d v x - weightedDotQ d v y := by
  rw [sub_eq_add_neg, weightedDotQ_add_right, weightedDotQ_neg_right, sub_eq_add_neg]

private lemma weightedDotQ_sub_left {I : Type*} [Fintype I] (d : I → ℤ) (u v x : I → ℚ) :
    weightedDotQ d (u - v) x = weightedDotQ d u x - weightedDotQ d v x := by
  simp only [weightedDotQ_def, Pi.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]

private lemma ratRow_cMatrix_linearIndependent {I : Type*} [Fintype I] [DecidableEq I]
    (B₀ : Matrix I I ℤ) (w : List I) {i j : I} (hij : i ≠ j) {α β : ℚ} (hα : α ≠ 0) :
    α • ratRow (ySeedAtWord B₀ w).cMatrix i - β • ratRow (ySeedAtWord B₀ w).cMatrix j ≠ 0 := by
  intro h0
  set C := (ySeedAtWord B₀ w).cMatrix
  set CQ : Matrix I I ℚ := C.map (Int.cast : ℤ → ℚ)
  have hdet : CQ.det ≠ 0 := by
    have hZ : C.det = (-1 : ℤ) ^ w.length := det_cMatrix_ySeedAtWord B₀ w
    have hmap : CQ.det = (C.det : ℚ) := (RingHom.map_det (Int.castRingHom ℚ) C).symm
    rw [hmap, hZ]
    push_cast
    exact pow_ne_zero _ (by norm_num)
  let ei : I → ℚ := Pi.single i (1 : ℚ)
  let ej : I → ℚ := Pi.single j (1 : ℚ)
  let v : I → ℚ := α • ei - β • ej
  have hvCQ : Matrix.vecMul v CQ = 0 := by
    ext m
    have hm := congr_fun h0 m
    simp only [Matrix.vecMul, dotProduct, v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, ratRow_apply, CQ, Matrix.map_apply] at hm ⊢
    simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hi : ∑ r : I, ei r * (C r m : ℚ) = (C i m : ℚ) := by
      rw [Finset.sum_eq_single i]
      · simp [ei]
      · intro r _ hri; simp [ei, Pi.single_eq_of_ne hri]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hj : ∑ r : I, ej r * (C r m : ℚ) = (C j m : ℚ) := by
      rw [Finset.sum_eq_single j]
      · simp [ej]
      · intro r _ hrj; simp [ej, Pi.single_eq_of_ne hrj]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hi, hj]
    exact hm
  have hv0 : v = 0 := by
    have h1 := congr_arg (fun u ↦ Matrix.vecMul u CQ⁻¹) hvCQ
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv CQ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.vecMul_one, Matrix.zero_vecMul] at h1
    exact h1
  have hvi := congr_fun hv0 i
  have hα0 : α = 0 := by
    simpa [v, ei, ej, hij] using hvi
  exact hα hα0

private theorem clusterCone_subset_of_inter_nonempty_unimodular {I : Type*} [Fintype I]
    [DecidableEq I] {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (w₁ w₂ : List I)
    {p : I → ℚ} (hp₁ : p ∈ clusterCone d B₀ w₁) (hp₂ : p ∈ clusterCone d B₀ w₂) :
    clusterCone d B₀ w₁ ⊆ clusterCone d B₀ w₂ := by
  classical
  intro q hq₁
  by_contra hq₂
  set C₁ := (ySeedAtWord B₀ w₁).cMatrix
  set C₂ := (ySeedAtWord B₀ w₂).cMatrix
  have hnotall : ∃ i : I, weightedDotQ d (ratRow C₂ i) q ≤ 0 := by
    by_contra hall; push Not at hall
    exact hq₂ (mem_clusterCone_iff.mpr hall)
  obtain ⟨iStar, hiStar⟩ := hnotall
  have hp_iStar : 0 < weightedDotQ d (ratRow C₂ iStar) p := (mem_clusterCone_iff.mp hp₂) iStar
  let M_denom : ℚ := 1 + ∑ r : I, |weightedDotQ d (ratRow C₁ r) (q - p)|
  have hM_pos : 0 < M_denom := by
    have hnn : 0 ≤ ∑ r : I, |weightedDotQ d (ratRow C₁ r) (q - p)| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  have hmin_pos : ∃ m : ℚ, 0 < m ∧ ∀ r : I, m ≤ weightedDotQ d (ratRow C₁ r) q := by
    have hne : (Finset.univ : Finset I).Nonempty := ⟨iStar, Finset.mem_univ iStar⟩
    let S := (Finset.univ : Finset I).image fun r ↦ weightedDotQ d (ratRow C₁ r) q
    have hSne : S.Nonempty := hne.image _
    refine ⟨S.min' hSne, ?_, fun r ↦
      Finset.min'_le S _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩)⟩
    rw [Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨r, _, rfl⟩
    exact (mem_clusterCone_iff.mp hq₁) r
  obtain ⟨m, hm_pos, hm_le⟩ := hmin_pos
  let δ : ℚ := m / (2 * M_denom)
  have hδ_pos : 0 < δ := div_pos hm_pos (by linarith)
  let q₁ : I → ℚ := q + δ • (q - p)
  have hq₁_cone : q₁ ∈ clusterCone d B₀ w₁ := by
    refine mem_clusterCone_iff.mpr fun r ↦ ?_
    rw [weightedDotQ_add_right, weightedDotQ_smul_right]
    have hle : |weightedDotQ d (ratRow C₁ r) (q - p)| ≤ M_denom := by
      have h1 := Finset.single_le_sum (f := fun r ↦ |weightedDotQ d (ratRow C₁ r) (q - p)|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ r)
      linarith
    have hmul : δ * |weightedDotQ d (ratRow C₁ r) (q - p)| ≤ m / 2 := by
      have h1 : δ * |weightedDotQ d (ratRow C₁ r) (q - p)| ≤ δ * M_denom :=
        mul_le_mul_of_nonneg_left hle hδ_pos.le
      have h2 : δ * M_denom = m / 2 := by
        dsimp only [δ]; field_simp [hM_pos.ne']
      linarith
    have h3 := neg_abs_le (weightedDotQ d (ratRow C₁ r) (q - p))
    have h4 : -(m / 2) ≤ δ * weightedDotQ d (ratRow C₁ r) (q - p) := by nlinarith
    linarith [hm_le r]
  have hq₁_iStar : weightedDotQ d (ratRow C₂ iStar) q₁ < 0 := by
    rw [weightedDotQ_add_right, weightedDotQ_smul_right, weightedDotQ_sub_right]
    nlinarith
  let P : Finset (I → ℚ) :=
    insert (-ratRow C₂ iStar) (Finset.univ.image (ratRow C₁))
  let pairSet : Finset (I × I) := (Finset.univ.product Finset.univ).filter fun x ↦ x.1 ≠ x.2
  let T : Finset (I → ℚ) := pairSet.image fun x ↦
    weightedDotQ d (ratRow C₂ x.2) p • ratRow C₂ x.1 -
      weightedDotQ d (ratRow C₂ x.1) p • ratRow C₂ x.2
  obtain ⟨q₂, hq₂P, hq₂T⟩ := exists_small_perturb hB₀.pos q₁ P T
    (fun v hv ↦ by
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · rw [weightedDotQ_neg_left]; linarith
      · rcases Finset.mem_image.mp hv' with ⟨r, _, rfl⟩
        exact (mem_clusterCone_iff.mp hq₁_cone) r)
    (fun t ht ↦ by
      rcases Finset.mem_image.mp ht with ⟨⟨i, j⟩, hij, rfl⟩
      have hne : i ≠ j := (Finset.mem_filter.mp hij).2
      exact ratRow_cMatrix_linearIndependent B₀ w₂ hne ((mem_clusterCone_iff.mp hp₂) j).ne')
  have hq₂_cone : q₂ ∈ clusterCone d B₀ w₁ :=
    mem_clusterCone_iff.mpr fun r ↦
      hq₂P (ratRow C₁ r)
        (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩))
  have hq₂_iStar : weightedDotQ d (ratRow C₂ iStar) q₂ < 0 := by
    have h := hq₂P (-ratRow C₂ iStar) (Finset.mem_insert_self _ _)
    rw [weightedDotQ_neg_left] at h; linarith
  let negIdx : Finset I := Finset.univ.filter fun i ↦ weightedDotQ d (ratRow C₂ i) q₂ < 0
  have hneg_ne : negIdx.Nonempty := ⟨iStar, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq₂_iStar⟩⟩
  let tVal : I → ℚ := fun i ↦
    weightedDotQ d (ratRow C₂ i) p /
      (weightedDotQ d (ratRow C₂ i) p - weightedDotQ d (ratRow C₂ i) q₂)
  obtain ⟨i₀, hi₀_mem, hi₀_min⟩ := Finset.exists_min_image negIdx tVal hneg_ne
  have hi₀_neg : weightedDotQ d (ratRow C₂ i₀) q₂ < 0 := (Finset.mem_filter.mp hi₀_mem).2
  have hi₀_pos : 0 < weightedDotQ d (ratRow C₂ i₀) p := (mem_clusterCone_iff.mp hp₂) i₀
  have hden₀ : 0 < weightedDotQ d (ratRow C₂ i₀) p - weightedDotQ d (ratRow C₂ i₀) q₂ := by
    linarith
  set t₀ : ℚ := tVal i₀
  have ht₀_pos : 0 < t₀ := div_pos hi₀_pos hden₀
  have ht₀_lt : t₀ < 1 := by
    dsimp only [t₀, tVal]
    rw [div_lt_iff₀ hden₀]; linarith
  let q₀ : I → ℚ := (1 - t₀) • p + t₀ • q₂
  have hq₀_c1 : q₀ ∈ clusterCone d B₀ w₁ := by
    refine mem_clusterCone_iff.mpr fun r ↦ ?_
    rw [weightedDotQ_add_right, weightedDotQ_smul_right, weightedDotQ_smul_right]
    have h1 := (mem_clusterCone_iff.mp hp₁) r
    have h2 := (mem_clusterCone_iff.mp hq₂_cone) r
    nlinarith
  have hq₀_facet : q₀ ∈ clusterFacet d B₀ w₂ i₀ := by
    refine mem_clusterFacet_iff.mpr ⟨?_, fun j hj ↦ ?_⟩
    · rw [weightedDotQ_add_right, weightedDotQ_smul_right, weightedDotQ_smul_right]
      dsimp only [t₀, tVal]
      field_simp [hden₀.ne']
      ring
    · rw [weightedDotQ_add_right, weightedDotQ_smul_right, weightedDotQ_smul_right]
      have hjp : 0 < weightedDotQ d (ratRow C₂ j) p := (mem_clusterCone_iff.mp hp₂) j
      by_cases hjneg : weightedDotQ d (ratRow C₂ j) q₂ < 0
      · have hjmem : j ∈ negIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjneg⟩
        have hle : t₀ ≤ tVal j := hi₀_min j hjmem
        have hdenj : 0 < weightedDotQ d (ratRow C₂ j) p - weightedDotQ d (ratRow C₂ j) q₂ := by
          linarith
        have hne_t : t₀ ≠ tVal j := by
          intro heq
          have hcross : weightedDotQ d (ratRow C₂ i₀) p *
              (weightedDotQ d (ratRow C₂ j) p - weightedDotQ d (ratRow C₂ j) q₂) =
            weightedDotQ d (ratRow C₂ j) p *
              (weightedDotQ d (ratRow C₂ i₀) p - weightedDotQ d (ratRow C₂ i₀) q₂) := by
            dsimp only [t₀, tVal] at heq
            exact (div_eq_div_iff hden₀.ne' hdenj.ne').mp heq
          have hT := hq₂T _ (Finset.mem_image.mpr
            ⟨(i₀, j), Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hj.symm⟩, rfl⟩)
          rw [weightedDotQ_sub_left, weightedDotQ_smul_left, weightedDotQ_smul_left] at hT
          apply hT; linarith
        have hlt : t₀ < tVal j := lt_of_le_of_ne hle hne_t
        have hlt' : t₀ * (weightedDotQ d (ratRow C₂ j) p - weightedDotQ d (ratRow C₂ j) q₂) <
            weightedDotQ d (ratRow C₂ j) p := by
          dsimp only [tVal] at hlt
          exact (lt_div_iff₀ hdenj).mp hlt
        linarith
      · push Not at hjneg
        nlinarith
  set c := C₂ i₀
  set a := absVec c
  have hc_ne : c ≠ 0 := ySeedAtWord_cMatrix_ne_zero B₀ w₂ i₀
  have hsc : IsSignCoherentVec c :=
    ((hasSignCoherentYSeedPattern_iff_forall_word B₀).mp
      (grossHackingKeelKontsevich_signCoherence_proof hB₀)) w₂ i₀
  have hprim : IsPrimVec a := isPrimVec_absVec_cMatrix B₀ w₂ i₀
  let L := expDeg a
  have hL : 1 ≤ L := expDeg_pos_of_ne_zero hprim.1
  have ha_mem : a ∈ primVecs I L := mem_primVecs.mpr ⟨le_rfl, hprim⟩
  have hq₀_a : dotQ d a q₀ = 0 :=
    (dotQ_absVec_eq_zero_iff d hc_ne hsc q₀).mpr (mem_clusterFacet_iff.mp hq₀_facet).1
  let P_wall : Finset (I → ℚ) :=
    Finset.univ.image (ratRow C₁) ∪ (Finset.univ.erase i₀).image (ratRow C₂)
  let T_wall : Finset (I → ℚ) := ((primVecs I L).erase a).image toRatVec
  obtain ⟨p₀, hp₀_a, hp₀_P, hp₀_T⟩ :=
    exists_wall_point_avoiding hB₀.pos hprim.1 hq₀_a P_wall T_wall
      (fun v hv ↦ by
        rcases Finset.mem_union.mp hv with hv1 | hv2
        · rcases Finset.mem_image.mp hv1 with ⟨r, _, rfl⟩
          exact ((mem_clusterCone_iff.mp hq₀_c1) r).ne'
        · rcases Finset.mem_image.mp hv2 with ⟨r, hr, rfl⟩
          exact ((mem_clusterFacet_iff.mp hq₀_facet).2 r (Finset.mem_erase.mp hr).1).ne')
      (fun t ht ↦ by
        rcases Finset.mem_image.mp ht with ⟨b, hb, rfl⟩
        obtain ⟨hba, hbA⟩ := Finset.mem_erase.mp hb
        exact toRatVec_ne_smul_of_prim hprim (primVecs_isPrimVec b hbA) hba)
  have hp₀_c1 : p₀ ∈ clusterCone d B₀ w₁ :=
    mem_clusterCone_iff.mpr fun r ↦
      (hp₀_P _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩))).1
        ((mem_clusterCone_iff.mp hq₀_c1) r)
  have hp₀_facet : p₀ ∈ clusterFacet d B₀ w₂ i₀ :=
    mem_clusterFacet_iff.mpr
      ⟨(dotQ_absVec_eq_zero_iff d hc_ne hsc p₀).mp hp₀_a, fun r hr ↦
        (hp₀_P _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨r, Finset.mem_erase.mpr ⟨hr, Finset.mem_univ _⟩, rfl⟩))).1
          ((mem_clusterFacet_iff.mp hq₀_facet).2 r hr)⟩
  have hp₀_av : ∀ b ∈ primVecs I L, b ≠ a → dotQ d b p₀ ≠ 0 := fun b hb hba ↦
    hp₀_T (toRatVec b) (Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨hba, hb⟩, rfl⟩)
  let Q_str : Finset (I → ℚ) := Finset.univ.image (ratRow C₁) ∪ T_wall
  obtain ⟨r₁, r₂, hr₁_a, hr₂_a, hstr⟩ :=
    exists_wall_straddle hB₀.pos hprim.1 hp₀_a Q_str
      (fun t ht ↦ by
        rcases Finset.mem_union.mp ht with ht1 | ht2
        · rcases Finset.mem_image.mp ht1 with ⟨r, _, rfl⟩
          exact ((mem_clusterCone_iff.mp hp₀_c1) r).ne'
        · exact hp₀_T t ht2)
  have hr₁_c1 : r₁ ∈ clusterCone d B₀ w₁ :=
    mem_clusterCone_iff.mpr fun r ↦
      ((hstr _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩))).1
        ((mem_clusterCone_iff.mp hp₀_c1) r)).1
  have hr₂_c1 : r₂ ∈ clusterCone d B₀ w₁ :=
    mem_clusterCone_iff.mpr fun r ↦
      ((hstr _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩))).1
        ((mem_clusterCone_iff.mp hp₀_c1) r)).2
  have hr₁_ne : ∀ b ∈ primVecs I L, dotQ d b r₁ ≠ 0 := fun b hb ↦ by
    by_cases hba : b = a
    · rw [hba]; exact hr₁_a.ne'
    · have hs := hstr (toRatVec b) (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨hba, hb⟩, rfl⟩))
      rw [weightedDotQ_toRatVec, weightedDotQ_toRatVec, weightedDotQ_toRatVec] at hs
      rcases lt_or_gt_of_ne (hp₀_av b hb hba) with h | h
      · exact (hs.2 h).1.ne
      · exact (hs.1 h).1.ne'
  have hr₂_ne : ∀ b ∈ primVecs I L, dotQ d b r₂ ≠ 0 := fun b hb ↦ by
    by_cases hba : b = a
    · rw [hba]; exact hr₂_a.ne
    · have hs := hstr (toRatVec b) (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨hba, hb⟩, rfl⟩))
      rw [weightedDotQ_toRatVec, weightedDotQ_toRatVec, weightedDotQ_toRatVec] at hs
      rcases lt_or_gt_of_ne (hp₀_av b hb hba) with h | h
      · exact (hs.2 h).2.ne
      · exact (hs.1 h).2.ne'
  let σ₁ := chamberOfPoint (primVecs I L) d hr₁_ne
  let σ₂ := chamberOfPoint (primVecs I L) d hr₂_ne
  have hadj : Adjacent (primVecs I L) d a σ₁ σ₂ := by
    refine ⟨ha_mem, by rw [chamberOfPoint_sign hr₁_ne ha_mem]; simp [hr₁_a],
      by rw [chamberOfPoint_sign hr₂_ne ha_mem]; simp [not_lt.mpr hr₂_a.le], fun b hb hba ↦ ?_⟩
    rw [chamberOfPoint_sign hr₁_ne hb, chamberOfPoint_sign hr₂_ne hb]
    have hs := hstr (toRatVec b) (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨hba, hb⟩, rfl⟩))
    rw [weightedDotQ_toRatVec, weightedDotQ_toRatVec, weightedDotQ_toRatVec] at hs
    rcases lt_or_gt_of_ne (hp₀_av b hb hba) with h | h
    · simp [not_lt.mpr (hs.2 h).1.le, not_lt.mpr (hs.2 h).2.le]
    · simp [(hs.1 h).1, (hs.1 h).2]
  have hsigns : ∀ b ∈ primVecs I L, b ≠ a → σ₁.sign b = decide (0 < dotQ d b p₀) :=
    fun b hb hba ↦ by
      rw [chamberOfPoint_sign hr₁_ne hb]
      have hs := hstr (toRatVec b) (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨hba, hb⟩, rfl⟩))
      rw [weightedDotQ_toRatVec, weightedDotQ_toRatVec, weightedDotQ_toRatVec] at hs
      rcases lt_or_gt_of_ne (hp₀_av b hb hba) with h | h
      · simp [not_lt.mpr h.le, not_lt.mpr (hs.2 h).1.le]
      · simp [h, (hs.1 h).1]
  have heq_eval := canonicalDiagram_const_on_clusterCone hB₀ hU w₁ hL hr₁_c1 hr₂_c1 hr₁_ne hr₂_ne
  have hlog :=
    canonicalDiagram_clusterFacet_log_eq hB₀ hU w₂ i₀ le_rfl hp₀_facet hp₀_av hadj hsigns
  have h1 : (((canonicalDiagram hB₀ hU L).eval σ₁)⁻¹ *
      (canonicalDiagram hB₀ hU L).eval σ₂) = 1 := by
    rw [heq_eval, inv_mul_cancel]
  rw [h1, logMap_one hB₀ hU] at hlog
  have hzero := congr_arg (fun X : ScatteringLie I L ↦ X.coeff a) hlog
  rw [ScatteringLie.zero_coeff, rayWallLie_coeff_self _ _ hprim.1 le_rfl] at hzero
  exact inv_ne_zero (by exact_mod_cast (hB₀.pos i₀).ne') hzero.symm

private lemma eq_of_isPrimVec_pos_smul {I : Type*} [Fintype I] {a b : I → ℕ}
    (ha : IsPrimVec a) (hb : IsPrimVec b) {t : ℚ} (ht : 0 < t)
    (heq : toRatVec b = t • toRatVec a) : b = a := by
  have hnum_pos : 0 < t.num := Rat.num_pos.mpr ht
  set p : ℕ := t.num.toNat
  set q : ℕ := t.den
  have hp_cast : (p : ℤ) = t.num := Int.toNat_of_nonneg hnum_pos.le
  have hrel : ∀ i : I, q * b i = p * a i := by
    intro i
    have hi := congr_fun heq i
    simp only [Pi.smul_apply, smul_eq_mul, toRatVec_apply] at hi
    have hq0 : (q : ℚ) ≠ 0 := by positivity
    have hmul : (q : ℚ) * (b i : ℚ) = (p : ℚ) * (a i : ℚ) := by
      rw [hi, ← mul_assoc]
      have htq : (q : ℚ) * t = (p : ℚ) := by
        have h1 : t = (t.num : ℚ) / (t.den : ℚ) := (Rat.num_div_den t).symm
        rw [h1, mul_div_cancel₀ _ hq0]
        exact_mod_cast hp_cast.symm
      rw [htq]
    exact_mod_cast hmul
  have hp_dvd : ∀ i : I, p ∣ q * b i := fun i ↦ ⟨a i, hrel i⟩
  have hcop : Nat.Coprime p q := by
    have h := t.reduced
    have habs : t.num.natAbs = p := by omega
    rwa [habs] at h
  have hp_dvd_b : ∀ i : I, p ∣ b i := fun i ↦ hcop.dvd_of_dvd_mul_left (hp_dvd i)
  have hp_dvd_gcd_b : p ∣ Finset.univ.gcd b := Finset.dvd_gcd fun i _ ↦ hp_dvd_b i
  rw [hb.2] at hp_dvd_gcd_b
  have hp1 : p = 1 := Nat.eq_one_of_dvd_one hp_dvd_gcd_b
  have hq_dvd : ∀ i : I, q ∣ p * a i := fun i ↦ ⟨b i, (hrel i).symm⟩
  have hq_dvd_a : ∀ i : I, q ∣ a i := fun i ↦ hcop.symm.dvd_of_dvd_mul_left (hq_dvd i)
  have hq_dvd_gcd_a : q ∣ Finset.univ.gcd a := Finset.dvd_gcd fun i _ ↦ hq_dvd_a i
  rw [ha.2] at hq_dvd_gcd_a
  have hq1 : q = 1 := Nat.eq_one_of_dvd_one hq_dvd_gcd_a
  ext i
  have h := hrel i
  rw [hp1, hq1, one_mul, one_mul] at h
  exact h

private lemma exists_perm_cMatrix_of_clusterCone_eq {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d) (w₁ w₂ : List I)
    (heq : clusterCone d B₀ w₁ = clusterCone d B₀ w₂) :
    ∃ σ : Equiv.Perm I, ∀ i : I,
      (ySeedAtWord B₀ w₁).cMatrix i = (ySeedAtWord B₀ w₂).cMatrix (σ i) := by
  classical
  set C₁ := (ySeedAtWord B₀ w₁).cMatrix
  set C₂ := (ySeedAtWord B₀ w₂).cMatrix
  have hsc := (hasSignCoherentYSeedPattern_iff_forall_word B₀).mp
    (grossHackingKeelKontsevich_signCoherence_proof hB₀)
  obtain ⟨p₁, hp₁⟩ := clusterCone_nonempty hB₀.pos B₀ w₁
  have hp₂ : p₁ ∈ clusterCone d B₀ w₂ := heq ▸ hp₁
  have hmatch : ∀ i : I, ∃ j : I, C₁ i = C₂ j := by
    intro i
    obtain ⟨q₀, hq₀⟩ := clusterFacet_nonempty hB₀.pos B₀ w₁ i
    have hci_ne : C₁ i ≠ 0 := ySeedAtWord_cMatrix_ne_zero B₀ w₁ i
    have hsci : IsSignCoherentVec (C₁ i) := hsc w₁ i
    have hprimi : IsPrimVec (absVec (C₁ i)) := isPrimVec_absVec_cMatrix B₀ w₁ i
    have hq₀_a : dotQ d (absVec (C₁ i)) q₀ = 0 :=
      (dotQ_absVec_eq_zero_iff d hci_ne hsci q₀).mpr (mem_clusterFacet_iff.mp hq₀).1
    let P : Finset (I → ℚ) := (Finset.univ.erase i).image (ratRow C₁)
    let nonProp : Finset I := Finset.univ.filter fun j ↦
      ¬∃ t : ℚ, ratRow C₂ j = t • toRatVec (absVec (C₁ i))
    let T : Finset (I → ℚ) := nonProp.image (ratRow C₂)
    obtain ⟨p₀, hp₀_a, hp₀_P, hp₀_T⟩ :=
      exists_wall_point_avoiding hB₀.pos hprimi.1 hq₀_a P T
        (fun v hv ↦ by
          rcases Finset.mem_image.mp hv with ⟨r, hr, rfl⟩
          exact ((mem_clusterFacet_iff.mp hq₀).2 r (Finset.mem_erase.mp hr).1).ne')
        (fun t ht ↦ by
          rcases Finset.mem_image.mp ht with ⟨j, hj, rfl⟩
          exact fun c hc ↦ (Finset.mem_filter.mp hj).2 ⟨c, hc⟩)
    have hp₀_f : p₀ ∈ clusterFacet d B₀ w₁ i :=
      mem_clusterFacet_iff.mpr
        ⟨(dotQ_absVec_eq_zero_iff d hci_ne hsci p₀).mp hp₀_a, fun r hr ↦
          (hp₀_P _ (Finset.mem_image.mpr ⟨r, Finset.mem_erase.mpr ⟨hr, Finset.mem_univ _⟩, rfl⟩)).1
            ((mem_clusterFacet_iff.mp hq₀).2 r hr)⟩
    have hge0 : ∀ j : I, 0 ≤ weightedDotQ d (ratRow C₂ j) p₀ := by
      intro j
      by_contra hlt
      push Not at hlt
      have hp₂j : 0 < weightedDotQ d (ratRow C₂ j) p₁ := (mem_clusterCone_iff.mp hp₂) j
      let t : ℚ := (-weightedDotQ d (ratRow C₂ j) p₀) /
        (2 * (weightedDotQ d (ratRow C₂ j) p₁ - weightedDotQ d (ratRow C₂ j) p₀))
      have hden : 0 < weightedDotQ d (ratRow C₂ j) p₁ - weightedDotQ d (ratRow C₂ j) p₀ := by
        linarith
      have ht_pos : 0 < t := div_pos (by linarith) (by linarith)
      have ht_lt : t < 1 := by
        dsimp only [t]; rw [div_lt_iff₀ (by linarith)]; linarith
      let r : I → ℚ := (1 - t) • p₀ + t • p₁
      have hr1 : r ∈ clusterCone d B₀ w₁ := by
        refine mem_clusterCone_iff.mpr fun k ↦ ?_
        rw [weightedDotQ_add_right, weightedDotQ_smul_right, weightedDotQ_smul_right]
        have hk1 : 0 < weightedDotQ d (ratRow C₁ k) p₁ := (mem_clusterCone_iff.mp hp₁) k
        by_cases hki : k = i
        · subst hki
          rw [(mem_clusterFacet_iff.mp hp₀_f).1]; nlinarith
        · have hk0 := (mem_clusterFacet_iff.mp hp₀_f).2 k hki
          nlinarith
      have hr2j : 0 < weightedDotQ d (ratRow C₂ j) r :=
        (mem_clusterCone_iff.mp (heq ▸ hr1)) j
      rw [weightedDotQ_add_right, weightedDotQ_smul_right, weightedDotQ_smul_right] at hr2j
      have hcalc : (1 - t) * weightedDotQ d (ratRow C₂ j) p₀ + t * weightedDotQ d (ratRow C₂ j) p₁ =
          weightedDotQ d (ratRow C₂ j) p₀ / 2 := by
        dsimp only [t]; field_simp [hden.ne']; ring
      linarith
    have hex0 : ∃ j : I, weightedDotQ d (ratRow C₂ j) p₀ = 0 := by
      by_contra hall; push Not at hall
      have hp₀_c2 : p₀ ∈ clusterCone d B₀ w₂ :=
        mem_clusterCone_iff.mpr fun j ↦ lt_of_le_of_ne (hge0 j) (Ne.symm (hall j))
      have hp₀_c1 : p₀ ∈ clusterCone d B₀ w₁ := heq.symm ▸ hp₀_c2
      linarith [(mem_clusterCone_iff.mp hp₀_c1) i, (mem_clusterFacet_iff.mp hp₀_f).1]
    obtain ⟨j, hj0⟩ := hex0
    have hprop : ∃ t : ℚ, ratRow C₂ j = t • toRatVec (absVec (C₁ i)) := by
      by_contra hnp
      have hne := hp₀_T (ratRow C₂ j)
        (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnp⟩, rfl⟩)
      exact hne hj0
    obtain ⟨t, ht⟩ := hprop
    have hcj_ne : C₂ j ≠ 0 := ySeedAtWord_cMatrix_ne_zero B₀ w₂ j
    have hscj : IsSignCoherentVec (C₂ j) := hsc w₂ j
    have hprimj : IsPrimVec (absVec (C₂ j)) := isPrimVec_absVec_cMatrix B₀ w₂ j
    have hci_eq := cVec_eq_sign_smul_absVec hci_ne hsci
    have hcj_eq := cVec_eq_sign_smul_absVec hcj_ne hscj
    have hrat_i : ratRow C₁ i = (cVectorSign (C₁ i) : ℚ) • toRatVec (absVec (C₁ i)) := by
      ext m
      have hm := congr_fun hci_eq m
      rw [ratRow_apply, hm, Pi.smul_apply, smul_eq_mul, toIntVec_apply, Pi.smul_apply, smul_eq_mul,
        toRatVec_apply]
      push_cast; rfl
    have hrat_j : ratRow C₂ j = (cVectorSign (C₂ j) : ℚ) • toRatVec (absVec (C₂ j)) := by
      ext m
      have hm := congr_fun hcj_eq m
      rw [ratRow_apply, hm, Pi.smul_apply, smul_eq_mul, toIntVec_apply, Pi.smul_apply, smul_eq_mul,
        toRatVec_apply]
      push_cast; rfl
    set s₁ : ℤ := cVectorSign (C₁ i)
    set s₂ : ℤ := cVectorSign (C₂ j)
    have hs₁ : s₁ = 1 ∨ s₁ = -1 := cVectorSign_eq_one_or_neg_one (C₁ i)
    have hs₂ : s₂ = 1 ∨ s₂ = -1 := cVectorSign_eq_one_or_neg_one (C₂ j)
    have hs₂_sq : (s₂ : ℚ) * (s₂ : ℚ) = 1 := by rcases hs₂ with h | h <;> simp [h]
    have hrel_rat : toRatVec (absVec (C₂ j)) = ((s₂ : ℚ) * t) • toRatVec (absVec (C₁ i)) := by
      rw [← one_smul ℚ (toRatVec (absVec (C₂ j))), ← hs₂_sq, mul_smul, ← hrat_j, ht, smul_smul]
    have ht_sign : 0 < (s₁ : ℚ) * t := by
      have hp1i : 0 < weightedDotQ d (ratRow C₁ i) p₁ := (mem_clusterCone_iff.mp hp₁) i
      have hp1j : 0 < weightedDotQ d (ratRow C₂ j) p₁ := (mem_clusterCone_iff.mp hp₂) j
      rw [hrat_i, weightedDotQ_smul_left] at hp1i
      rw [ht, weightedDotQ_smul_left] at hp1j
      rcases hs₁ with h | h
      · simp only [h, Int.cast_one, one_mul] at hp1i ⊢
        nlinarith
      · simp only [h, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hp1i ⊢
        nlinarith
    have hs_pos : 0 < (s₂ : ℚ) * t := by
      have hne_j : absVec (C₂ j) ≠ 0 := hprimj.1
      have hex : ∃ m : I, absVec (C₂ j) m ≠ 0 := by
        by_contra hall; push Not at hall; exact hne_j (funext hall)
      obtain ⟨m, hm⟩ := hex
      have hm_rel := congr_fun hrel_rat m
      simp only [toRatVec_apply, Pi.smul_apply, smul_eq_mul] at hm_rel
      have hpos_lhs : (0 : ℚ) < (absVec (C₂ j) m : ℚ) := by
        exact_mod_cast Nat.pos_of_ne_zero hm
      have hnn_a : (0 : ℚ) ≤ (absVec (C₁ i) m : ℚ) := Nat.cast_nonneg _
      nlinarith
    have hs_eq : s₁ = s₂ := by
      rcases hs₁ with h1 | h1 <;> rcases hs₂ with h2 | h2
      · rw [h1, h2]
      · exfalso
        simp only [h1, h2, Int.cast_one, Int.cast_neg, one_mul, neg_mul] at ht_sign hs_pos
        linarith
      · exfalso
        simp only [h1, h2, Int.cast_one, Int.cast_neg, one_mul, neg_mul] at ht_sign hs_pos
        linarith
      · rw [h1, h2]
    have habs_eq : absVec (C₂ j) = absVec (C₁ i) :=
      eq_of_isPrimVec_pos_smul hprimi hprimj hs_pos hrel_rat
    refine ⟨j, ?_⟩
    rw [hci_eq, hcj_eq, habs_eq, hs_eq]
  choose f hf using hmatch
  have hf_inj : Function.Injective f := by
    intro i₁ i₂ heq_f
    by_contra hne
    have hrow : ratRow C₁ i₁ = ratRow C₁ i₂ := by
      ext m; simp [ratRow_apply, hf i₁, hf i₂, heq_f]
    have h0 : (1 : ℚ) • ratRow C₁ i₁ - (1 : ℚ) • ratRow C₁ i₂ = 0 := by
      rw [one_smul, one_smul, hrow, sub_self]
    exact ratRow_cMatrix_linearIndependent B₀ w₁ hne one_ne_zero h0
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj), hf⟩

/-- **Cluster-chamber disjointness**: for any skew-symmetrizable matrix `(B₀, d)` (not necessarily
unimodular) and any two mutation words `w₁, w₂ : List I`, if the open cluster cones
`clusterCone d B₀ w₁` and `clusterCone d B₀ w₂` intersect, then they are equal and their
`c`-matrices coincide up to row permutation. -/
theorem clusterCone_eq_of_inter_nonempty {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d) (w₁ w₂ : List I)
    (hinter : (clusterCone d B₀ w₁ ∩ clusterCone d B₀ w₂).Nonempty) :
    clusterCone d B₀ w₁ = clusterCone d B₀ w₂ ∧
      ∃ σ : Equiv.Perm I, ∀ i : I,
        (ySeedAtWord B₀ w₁).cMatrix i = (ySeedAtWord B₀ w₂).cMatrix (σ i) := by
  obtain ⟨p, hp₁, hp₂⟩ := hinter
  have hBlift := isSkewSymmetrizer_unimodularLiftMatrix hB₀
  have hUlift := isUnit_det_unimodularLiftMatrix B₀
  obtain ⟨M, hM⟩ := exists_large_inr_pos (B₀ := B₀) hB₀.pos p [w₁, w₂]
  have hplift₁ : Sum.elim p (fun _ ↦ M) ∈
      clusterCone (unimodularLiftSymmetrizer d) (unimodularLiftMatrix B₀) (w₁.map Sum.inl) := by
    refine mem_clusterCone_iff.mpr ?_
    rintro (i | i)
    · rw [weightedDotQ_unimodularLift_inl]; exact (mem_clusterCone_iff.mp hp₁) i
    · exact hM w₁ (by simp) i
  have hplift₂ : Sum.elim p (fun _ ↦ M) ∈
      clusterCone (unimodularLiftSymmetrizer d) (unimodularLiftMatrix B₀) (w₂.map Sum.inl) := by
    refine mem_clusterCone_iff.mpr ?_
    rintro (i | i)
    · rw [weightedDotQ_unimodularLift_inl]; exact (mem_clusterCone_iff.mp hp₂) i
    · exact hM w₂ (by simp) i
  have hsub₁₂ := clusterCone_subset_of_inter_nonempty_unimodular hBlift hUlift
    (w₁.map Sum.inl) (w₂.map Sum.inl) hplift₁ hplift₂
  have hsub₂₁ := clusterCone_subset_of_inter_nonempty_unimodular hBlift hUlift
    (w₂.map Sum.inl) (w₁.map Sum.inl) hplift₂ hplift₁
  have hcone_eq : clusterCone d B₀ w₁ = clusterCone d B₀ w₂ := by
    ext q
    constructor
    · intro hq₁
      obtain ⟨Mq, hMq⟩ := exists_lift_mem_clusterCone hB₀.pos hq₁
      have hq₂ := hsub₁₂ hMq
      refine mem_clusterCone_iff.mpr fun i ↦ ?_
      rw [← weightedDotQ_unimodularLift_inl B₀ d w₂ i q (fun _ ↦ Mq)]
      exact (mem_clusterCone_iff.mp hq₂) (Sum.inl i)
    · intro hq₂
      obtain ⟨Mq, hMq⟩ := exists_lift_mem_clusterCone hB₀.pos hq₂
      have hq₁ := hsub₂₁ hMq
      refine mem_clusterCone_iff.mpr fun i ↦ ?_
      rw [← weightedDotQ_unimodularLift_inl B₀ d w₁ i q (fun _ ↦ Mq)]
      exact (mem_clusterCone_iff.mp hq₁) (Sum.inl i)
  exact ⟨hcone_eq, exists_perm_cMatrix_of_clusterCone_eq hB₀ w₁ w₂ hcone_eq⟩

end PaperLib.ClusterAlgebra
