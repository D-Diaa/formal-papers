module

public import PaperLib.Statistics.HighDimensional.SparseRegression

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Greedy Shell-Partitioning from Restricted Isometry to Restricted Eigenvalues

This module proves the greedy shell-partitioning implication from the Restricted Isometry
Property (RIP) of order $2|S|$ to the Restricted Eigenvalue (RE) condition on the compatibility
cone $\mathcal{C}(S, \alpha)$ under standard Lean axioms.

Given a design matrix $X \in \mathbb{R}^{M \times J}$ satisfying
`PaperLib.Matrix.HasRestrictedIsometry` of order $2|S|$ with distortion $\delta \ge 0$ and cone
aperture $\alpha \ge 0$ obeying $(1 + 2\sqrt{2}\alpha)\delta < 1$, partitioning the inactive
coordinates $S^c$ into shells of cardinality at most $|S|$ sorted in nonincreasing magnitude yields:

- `PaperLib.Matrix.satisfiesRestrictedEigenvalue_of_hasRestrictedIsometry`: `X` satisfies
  `PaperLib.Matrix.SatisfiesRestrictedEigenvalue X S α` with scale
  $\sqrt{(1 - (1 + 2\sqrt{2}\alpha)\delta) / (1 + \alpha^2)}$.
- `PaperLib.Matrix.hasRestrictedEigenvalue_of_hasRestrictedIsometry`: `X` satisfies
  `PaperLib.Matrix.HasRestrictedEigenvalue X S α
  ((1 - (1 + 2 * Real.sqrt 2 * α) * δ) / (1 + α ^ 2))`.

## Main results

- `PaperLib.Matrix.satisfiesRestrictedEigenvalue_of_hasRestrictedIsometry`
- `PaperLib.Matrix.hasRestrictedEigenvalue_of_hasRestrictedIsometry`

## References

- E. J. Candès and T. Tao (2005), *Decoding by Linear Programming*,
  IEEE Trans. Inform. Theory 51(12), 4203–4215, `doi:10.1109/tit.2005.858979`.
- P. J. Bickel, Y. Ritov, and A. B. Tsybakov (2009), *Simultaneous analysis of Lasso and Dantzig
  selector*, Ann. Statist. 37(4), 1705–1732, `doi:10.1214/08-aos620`.
- S. Foucart and H. Rauhut (2013), *A Mathematical Introduction to Compressive Sensing*,
  Birkhäuser, `doi:10.1007/978-0-8176-4948-7`.
- M. J. Wainwright (2019), *High-Dimensional Statistics: A Non-Asymptotic Viewpoint*,
  Cambridge University Press, `doi:10.1017/9781108627771`.

## Tags

restricted isometry property, restricted eigenvalue condition, shell partitioning,
compatibility cone
-/

public section

open _root_.Matrix

namespace PaperLib

namespace Matrix

section ShellHelpers

private def restrictVec {J : Type*} [DecidableEq J] (T : Finset J) (v : J → ℝ) : J → ℝ :=
  fun j ↦ if j ∈ T then v j else 0

private lemma restrictVec_apply {J : Type*} [DecidableEq J] (T : Finset J) (v : J → ℝ) (j : J) :
    restrictVec T v j = if j ∈ T then v j else 0 := rfl

private lemma restrictVec_eq_zero_of_not_mem {J : Type*} [DecidableEq J] {T : Finset J}
    {v : J → ℝ} {j : J} (hj : j ∉ T) : restrictVec T v j = 0 := by
  simp [restrictVec, hj]

private lemma restrictVec_add_compl {J : Type*} [Fintype J] [DecidableEq J] (T : Finset J)
    (v : J → ℝ) : restrictVec T v + restrictVec Tᶜ v = v := by
  ext j; by_cases hj : j ∈ T <;> simp [restrictVec, hj]

private lemma restrictVec_union_of_disjoint {J : Type*} [DecidableEq J] {A B : Finset J}
    (hAB : Disjoint A B) (v : J → ℝ) :
    restrictVec (A ∪ B) v = restrictVec A v + restrictVec B v := by
  ext j; by_cases hA : j ∈ A <;> by_cases hB : j ∈ B
  · exact (Finset.disjoint_left.mp hAB hA hB).elim
  · simp [restrictVec, hA, hB]
  · simp [restrictVec, hA, hB]
  · simp [restrictVec, hA, hB]

private lemma restrictVec_list_sum_apply {J : Type*} [DecidableEq J] (v : J → ℝ) :
    ∀ L : List (Finset J), L.Pairwise Disjoint → ∀ j : J,
      (L.map fun B ↦ restrictVec B v).sum j = if ∃ B ∈ L, j ∈ B then v j else 0
  | [], _, j => by simp
  | B :: rest, hpair, j => by
      rw [List.pairwise_cons] at hpair
      rw [List.map_cons, List.sum_cons, Pi.add_apply, restrictVec_apply,
        restrictVec_list_sum_apply v rest hpair.2 j]
      by_cases hjB : j ∈ B
      · have hnot : ¬ ∃ B' ∈ rest, j ∈ B' := fun ⟨B', hB', hjB'⟩ ↦
          Finset.disjoint_left.mp (hpair.1 B' hB') hjB hjB'
        simp [hjB, hnot]
      · simp [hjB]

private lemma vecL2NormSq_restrictVec {J : Type*} [Fintype J] [DecidableEq J] (T : Finset J)
    (v : J → ℝ) : Matrix.vecL2NormSq (restrictVec T v) = ∑ j ∈ T, v j ^ 2 := by
  rw [Matrix.vecL2NormSq_def]
  have h0 : ∀ j ∈ (Finset.univ : Finset J),
      (restrictVec T v j) ^ 2 = if j ∈ T then v j ^ 2 else 0 :=
    fun j _ ↦ by by_cases hj : j ∈ T <;> simp [restrictVec, hj]
  rw [Finset.sum_congr rfl h0, ← Finset.sum_filter]
  exact Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl

private lemma vecL2NormSq_restrictVec_union {J : Type*} [Fintype J] [DecidableEq J]
    {A B : Finset J} (hAB : Disjoint A B) (v : J → ℝ) :
    Matrix.vecL2NormSq (restrictVec (A ∪ B) v) =
      Matrix.vecL2NormSq (restrictVec A v) + Matrix.vecL2NormSq (restrictVec B v) := by
  rw [vecL2NormSq_restrictVec, vecL2NormSq_restrictVec, vecL2NormSq_restrictVec,
    Finset.sum_union hAB]

private lemma vecL2NormSq_restrictVec_list {J : Type*} [Fintype J] [DecidableEq J] (v : J → ℝ) :
    ∀ (L : List (Finset J)) (R : Finset J),
      (∀ B ∈ L, B ⊆ R) → L.Pairwise Disjoint → (∀ j ∈ R, ∃ B ∈ L, j ∈ B) →
      Matrix.vecL2NormSq (restrictVec R v) =
        (L.map fun B ↦ Matrix.vecL2NormSq (restrictVec B v)).sum
  | [], R, _, _, hcov => by
      have hR : R = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦ by
        obtain ⟨_, hm, _⟩ := hcov j hj; exact (List.not_mem_nil hm).elim
      simp [hR, vecL2NormSq_restrictVec]
  | B :: rest, R, hsub, hpair, hcov => by
      rw [List.pairwise_cons] at hpair
      have hBR : B ⊆ R := hsub B (List.mem_cons_self ..)
      have hsplit : R = B ∪ (R \ B) := (Finset.union_sdiff_of_subset hBR).symm
      have hdisj : Disjoint B (R \ B) := Finset.disjoint_sdiff
      have hrest_sub : ∀ B' ∈ rest, B' ⊆ R \ B := fun B' hB' j hj ↦ Finset.mem_sdiff.mpr
        ⟨hsub B' (List.mem_cons_of_mem _ hB') hj,
          fun hjB ↦ Finset.disjoint_left.mp (hpair.1 B' hB') hjB hj⟩
      have hrest_cov : ∀ j ∈ R \ B, ∃ B' ∈ rest, j ∈ B' := fun j hj ↦ by
        obtain ⟨B', hB', hjB'⟩ := hcov j (Finset.mem_sdiff.mp hj).1
        rcases List.mem_cons.mp hB' with rfl | hB''
        · exact False.elim ((Finset.mem_sdiff.mp hj).2 hjB')
        · exact ⟨B', hB'', hjB'⟩
      rw [List.map_cons, List.sum_cons,
        ← vecL2NormSq_restrictVec_list v rest (R \ B) hrest_sub hpair.2 hrest_cov,
        ← vecL2NormSq_restrictVec_union hdisj v, ← hsplit]

private lemma vecL1NormOn_le_sqrt_card_mul_sqrt_vecL2NormSq {J : Type*} [Fintype J] [DecidableEq J]
    (T : Finset J) (v : J → ℝ) :
    Matrix.vecL1NormOn T v ≤
      Real.sqrt T.card * Real.sqrt (Matrix.vecL2NormSq (restrictVec T v)) := by
  have h1 : Matrix.vecL1NormOn T v = Matrix.vecL1NormOn T (restrictVec T v) := by
    rw [Matrix.vecL1NormOn_def, Matrix.vecL1NormOn_def]
    exact Finset.sum_congr rfl fun j hj ↦ by simp [restrictVec, hj]
  have hsq : (Matrix.vecL1NormOn T v) ^ 2 ≤
      T.card * Matrix.vecL2NormSq (restrictVec T v) := by
    rw [h1]; exact Matrix.sq_vecL1NormOn_le_card_mul_vecL2NormSq T (restrictVec T v)
  rw [← Real.sqrt_sq (Matrix.vecL1NormOn_nonneg T v), ← Real.sqrt_mul (Nat.cast_nonneg _)]
  exact Real.sqrt_le_sqrt hsq

private lemma list_sum_sq_le_sq_sum (xs : List ℝ) (hxs : ∀ x ∈ xs, 0 ≤ x) :
    (xs.map (· ^ 2)).sum ≤ xs.sum ^ 2 := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
      have hx : 0 ≤ x := hxs x (List.mem_cons_self ..)
      have hrest : ∀ y ∈ rest, 0 ≤ y := fun y hy ↦ hxs y (List.mem_cons_of_mem _ hy)
      have hsum : 0 ≤ rest.sum := List.sum_nonneg hrest
      have ih' := ih hrest
      simp only [List.map_cons, List.sum_cons]
      nlinarith [mul_nonneg hx hsum]

private noncomputable def designInner {M J : Type*} [Fintype M] [Fintype J]
    (X : Matrix M J ℝ) (u v : J → ℝ) : ℝ :=
  (1 / (Fintype.card M : ℝ)) * ∑ i : M, X.mulVec u i * X.mulVec v i

private lemma designInner_add_left {M J : Type*} [Fintype M] [Fintype J]
    (X : Matrix M J ℝ) (u₁ u₂ v : J → ℝ) :
    designInner X (u₁ + u₂) v = designInner X u₁ v + designInner X u₂ v := by
  simp only [designInner, Matrix.mulVec_add, Pi.add_apply, add_mul, Finset.sum_add_distrib,
    mul_add]

private lemma designInner_add_right {M J : Type*} [Fintype M] [Fintype J]
    (X : Matrix M J ℝ) (u v₁ v₂ : J → ℝ) :
    designInner X u (v₁ + v₂) = designInner X u v₁ + designInner X u v₂ := by
  simp only [designInner, Matrix.mulVec_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma designInner_smul_left {M J : Type*} [Fintype M] [Fintype J]
    (X : Matrix M J ℝ) (c : ℝ) (u v : J → ℝ) :
    designInner X (c • u) v = c * designInner X u v := by
  simp only [designInner, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  have hsum : ∑ i : M, c * X.mulVec u i * X.mulVec v i =
      c * ∑ i : M, X.mulVec u i * X.mulVec v i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]; ring

private lemma designInner_smul_right {M J : Type*} [Fintype M] [Fintype J]
    (X : Matrix M J ℝ) (c : ℝ) (u v : J → ℝ) :
    designInner X u (c • v) = c * designInner X u v := by
  simp only [designInner, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  have hsum : ∑ i : M, X.mulVec u i * (c * X.mulVec v i) =
      c * ∑ i : M, X.mulVec u i * X.mulVec v i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]; ring

private lemma designInner_list_sum_right {M J : Type*} [Fintype M] [Fintype J]
    (X : Matrix M J ℝ) (u : J → ℝ) (L : List (J → ℝ)) :
    designInner X u L.sum = (L.map fun v ↦ designInner X u v).sum := by
  induction L with
  | nil => simp [designInner]
  | cons x xs ih =>
      rw [List.sum_cons, designInner_add_right, ih, List.map_cons, List.sum_cons]

private lemma designNormSq_add {M J : Type*} [Fintype M] [Fintype J]
    (X : Matrix M J ℝ) (u v : J → ℝ) :
    designNormSq X (u + v) = designNormSq X u + 2 * designInner X u v + designNormSq X v := by
  simp only [Matrix.designNormSq_def, designInner, Matrix.mulVec_add, Pi.add_apply]
  have hpt : ∀ i : M, (X.mulVec u i + X.mulVec v i) ^ 2 =
      X.mulVec u i ^ 2 + 2 * (X.mulVec u i * X.mulVec v i) + X.mulVec v i ^ 2 :=
    fun i ↦ by ring
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]; ring

private lemma designNormSq_add_sub {M J : Type*} [Fintype M] [Fintype J]
    (X : Matrix M J ℝ) (u v : J → ℝ) :
    4 * designInner X u v = designNormSq X (u + v) - designNormSq X (u - v) := by
  simp only [Matrix.designNormSq_def, designInner, Matrix.mulVec_add, Matrix.mulVec_sub,
    Pi.add_apply, Pi.sub_apply]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  have hsum : ∑ i : M, ((X.mulVec u i + X.mulVec v i) ^ 2 -
      (X.mulVec u i - X.mulVec v i) ^ 2) = 4 * ∑ i : M, X.mulVec u i * X.mulVec v i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]; ring

private lemma vecL2NormSq_add_of_disjoint {J : Type*} [Fintype J]
    {A B : Finset J} (hAB : Disjoint A B) {u v : J → ℝ}
    (hu : ∀ j ∉ A, u j = 0) (hv : ∀ j ∉ B, v j = 0) :
    Matrix.vecL2NormSq (u + v) = Matrix.vecL2NormSq u + Matrix.vecL2NormSq v := by
  simp only [Matrix.vecL2NormSq_def, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hjA : j ∈ A
  · simp [hv j (Finset.disjoint_left.mp hAB hjA)]
  · simp [hu j hjA]

private lemma vecL2NormSq_sub_of_disjoint {J : Type*} [Fintype J]
    {A B : Finset J} (hAB : Disjoint A B) {u v : J → ℝ}
    (hu : ∀ j ∉ A, u j = 0) (hv : ∀ j ∉ B, v j = 0) :
    Matrix.vecL2NormSq (u - v) = Matrix.vecL2NormSq u + Matrix.vecL2NormSq v := by
  have hv' : ∀ j ∉ B, (-v) j = 0 := fun j hj ↦ by simp [hv j hj]
  simpa only [sub_eq_add_neg, Matrix.vecL2NormSq_neg] using
    vecL2NormSq_add_of_disjoint hAB hu hv'

private lemma rip_inner_prod_le {M J : Type*} [Fintype M] [Fintype J] [DecidableEq J]
    {X : Matrix M J ℝ} {s : ℕ} {δ : ℝ} (hRIP : HasRestrictedIsometry X s δ)
    {A B : Finset J} (hAB : Disjoint A B) (hcard : (A ∪ B).card ≤ s)
    {u v : J → ℝ} (hu : ∀ j ∉ A, u j = 0) (hv : ∀ j ∉ B, v j = 0) :
    |designInner X u v| ≤
      δ * Real.sqrt (Matrix.vecL2NormSq u) * Real.sqrt (Matrix.vecL2NormSq v) := by
  by_cases hu0 : Matrix.vecL2NormSq u = 0
  · simp [Matrix.vecL2NormSq_eq_zero_iff.mp hu0, designInner]
  by_cases hv0 : Matrix.vecL2NormSq v = 0
  · simp [Matrix.vecL2NormSq_eq_zero_iff.mp hv0, designInner]
  have hu_pos : 0 < Matrix.vecL2NormSq u :=
    lt_of_le_of_ne (Matrix.vecL2NormSq_nonneg u) (Ne.symm hu0)
  have hv_pos : 0 < Matrix.vecL2NormSq v :=
    lt_of_le_of_ne (Matrix.vecL2NormSq_nonneg v) (Ne.symm hv0)
  set nu := Real.sqrt (Matrix.vecL2NormSq u)
  set nv := Real.sqrt (Matrix.vecL2NormSq v)
  have hnu : 0 < nu := Real.sqrt_pos.mpr hu_pos
  have hnv : 0 < nv := Real.sqrt_pos.mpr hv_pos
  set u' := nu⁻¹ • u
  set v' := nv⁻¹ • v
  have hu'_sq : Matrix.vecL2NormSq u' = 1 := by
    rw [Matrix.vecL2NormSq_smul, inv_pow, Real.sq_sqrt hu_pos.le, inv_mul_cancel₀ hu_pos.ne']
  have hv'_sq : Matrix.vecL2NormSq v' = 1 := by
    rw [Matrix.vecL2NormSq_smul, inv_pow, Real.sq_sqrt hv_pos.le, inv_mul_cancel₀ hv_pos.ne']
  have hu'_supp : ∀ j ∉ A, u' j = 0 := fun j hj ↦ by simp [u', hu j hj]
  have hv'_supp : ∀ j ∉ B, v' j = 0 := fun j hj ↦ by simp [v', hv j hj]
  have hadd_supp : ∀ j ∉ A ∪ B, (u' + v') j = 0 := fun j hj ↦ by
    simp [hu'_supp j fun h ↦ hj (Finset.mem_union_left B h),
      hv'_supp j fun h ↦ hj (Finset.mem_union_right A h)]
  have hsub_supp : ∀ j ∉ A ∪ B, (u' - v') j = 0 := fun j hj ↦ by
    simp [hu'_supp j fun h ↦ hj (Finset.mem_union_left B h),
      hv'_supp j fun h ↦ hj (Finset.mem_union_right A h)]
  have hadd_norm : Matrix.vecL2NormSq (u' + v') = 2 := by
    rw [vecL2NormSq_add_of_disjoint hAB hu'_supp hv'_supp, hu'_sq, hv'_sq]; norm_num
  have hsub_norm : Matrix.vecL2NormSq (u' - v') = 2 := by
    rw [vecL2NormSq_sub_of_disjoint hAB hu'_supp hv'_supp, hu'_sq, hv'_sq]; norm_num
  obtain ⟨haddL, haddU⟩ := hRIP (A ∪ B) hcard (u' + v') hadd_supp
  obtain ⟨hsubL, hsubU⟩ := hRIP (A ∪ B) hcard (u' - v') hsub_supp
  rw [hadd_norm] at haddL haddU
  rw [hsub_norm] at hsubL hsubU
  have hunit : |designInner X u' v'| ≤ δ := by
    have h4 := designNormSq_add_sub X u' v'
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hscale : designInner X u v = (nu * nv) * designInner X u' v' := by
    have h1 : designInner X u' v' = nu⁻¹ * (nv⁻¹ * designInner X u v) := by
      simp only [u', v', designInner_smul_left, designInner_smul_right]; ring
    rw [h1]; field_simp [hnu.ne', hnv.ne']
  rw [hscale, abs_mul, abs_of_pos (mul_pos hnu hnv)]
  exact (mul_le_mul_of_nonneg_left hunit (mul_pos hnu hnv).le).trans_eq (by ring)

private lemma exists_top_subset {J : Type*} [DecidableEq J] (s : ℕ) (v : J → ℝ) (R : Finset J) :
    ∃ B : Finset J, B ⊆ R ∧ B.card = min s R.card ∧
      ∀ i ∈ B, ∀ j ∈ R \ B, |v j| ≤ |v i| := by
  induction s with
  | zero =>
      exact ⟨∅, Finset.empty_subset R, by simp, fun _ hi ↦ (Finset.notMem_empty _ hi).elim⟩
  | succ s ih =>
      obtain ⟨B, hBR, hBcard, hBmax⟩ := ih
      by_cases hEmpty : (R \ B) = ∅
      · have hBeq : B = R :=
          Finset.Subset.antisymm hBR (Finset.sdiff_eq_empty_iff_subset.mp hEmpty)
        have hle : R.card ≤ s := min_eq_right_iff.mp
          (hBcard.symm.trans (congrArg Finset.card hBeq))
        refine ⟨B, hBR, ?_, hBmax⟩
        rw [hBcard, min_eq_right hle, min_eq_right (hle.trans (Nat.le_succ s))]
      · obtain ⟨x, hx⟩ := Finset.exists_max_image (R \ B) (fun j ↦ |v j|)
          (Finset.nonempty_iff_ne_empty.mpr hEmpty)
        have hxR : x ∈ R := (Finset.mem_sdiff.mp hx.1).1
        have hxB : x ∉ B := (Finset.mem_sdiff.mp hx.1).2
        have hB_lt : B.card < R.card := Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨hBR, fun h ↦ hxB (h ▸ hxR)⟩)
        have hs_lt : s < R.card := by
          rw [hBcard] at hB_lt
          exact lt_of_not_ge fun h ↦ by rw [min_eq_right h] at hB_lt; exact lt_irrefl _ hB_lt
        refine ⟨insert x B, Finset.insert_subset hxR hBR, ?_, fun i hi j hj ↦ ?_⟩
        · rw [Finset.card_insert_of_notMem hxB, hBcard, min_eq_left hs_lt.le, min_eq_left hs_lt]
        · have hj' : j ∈ R \ B := Finset.mem_sdiff.mpr
            ⟨(Finset.mem_sdiff.mp hj).1,
              fun hjB ↦ (Finset.mem_sdiff.mp hj).2 (Finset.mem_insert_of_mem hjB)⟩
          rcases Finset.mem_insert.mp hi with rfl | hiB
          · exact hx.2 j hj'
          · exact hBmax i hiB j hj'

private lemma shell_partition_bound_aux {J : Type*} [Fintype J] [DecidableEq J] {s : ℕ} (hs : 0 < s)
    (v : J → ℝ) (R : Finset J) :
    ∃ L : List (Finset J),
      (∀ B ∈ L, B ⊆ R ∧ B.card ≤ s) ∧ L.Pairwise Disjoint ∧
      (∀ j ∈ R, ∃ B ∈ L, j ∈ B) ∧
      (L.tail.map fun B ↦ Real.sqrt (Matrix.vecL2NormSq (restrictVec B v))).sum ≤
        Matrix.vecL1NormOn R v / Real.sqrt s := by
  induction hcard : R.card using Nat.strong_induction_on generalizing R with
  | ind k ih =>
      by_cases hR : R = ∅
      · exact ⟨[], by simp [hR], List.Pairwise.nil, by simp [hR], by simp [hR]⟩
      by_cases hle : R.card ≤ s
      · refine ⟨[R], fun B hB ↦ ?_, List.pairwise_singleton _ _,
          fun j hj ↦ ⟨R, by simp, hj⟩,
          div_nonneg (Matrix.vecL1NormOn_nonneg R v) (Real.sqrt_nonneg _)⟩
        rw [List.mem_singleton.mp hB]; exact ⟨Finset.Subset.rfl, hle⟩
      have hlt : s < R.card := Nat.lt_of_not_ge hle
      obtain ⟨B₁, hB₁_sub, hB₁_card, hB₁_max⟩ := exists_top_subset s v R
      have hB₁_eq : B₁.card = s := by rw [hB₁_card, min_eq_left hlt.le]
      set R' : Finset J := R \ B₁
      have hR'_card : R'.card < k := by
        rw [← hcard, Finset.card_sdiff_of_subset hB₁_sub, hB₁_eq]; omega
      have hR'_ne : R'.Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_sdiff_of_subset hB₁_sub, hB₁_eq]; omega)
      obtain ⟨L', hL'_sub, hL'_disj, hL'_cov, hL'_sum⟩ := ih R'.card hR'_card R' rfl
      cases L' with
      | nil =>
          obtain ⟨j₀, hj₀⟩ := hR'_ne
          obtain ⟨_, hmem, _⟩ := hL'_cov j₀ hj₀
          exact (List.not_mem_nil hmem).elim
      | cons B₂ rest =>
          have hB₂_sub : B₂ ⊆ R' := (hL'_sub B₂ (List.mem_cons_self ..)).1
          have hB₂_card : B₂.card ≤ s := (hL'_sub B₂ (List.mem_cons_self ..)).2
          have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
          have hB₂_le : Real.sqrt (Matrix.vecL2NormSq (restrictVec B₂ v)) ≤
              Matrix.vecL1NormOn B₁ v / Real.sqrt s := by
            have hpt : ∀ j ∈ B₂, |v j| ≤ Matrix.vecL1NormOn B₁ v / s := fun j hj ↦ by
              rw [le_div_iff₀ hs_pos]
              have hsum := Finset.card_nsmul_le_sum B₁ (fun i ↦ |v i|) |v j| fun i hi ↦
                hB₁_max i hi j (hB₂_sub hj)
              simp only [nsmul_eq_mul, hB₁_eq] at hsum
              rw [Matrix.vecL1NormOn_def]; linarith
            have hsq : Matrix.vecL2NormSq (restrictVec B₂ v) ≤
                (Matrix.vecL1NormOn B₁ v / Real.sqrt s) ^ 2 := by
              rw [vecL2NormSq_restrictVec, div_pow, Real.sq_sqrt hs_pos.le]
              calc ∑ j ∈ B₂, v j ^ 2
                _ ≤ ∑ _j ∈ B₂, (Matrix.vecL1NormOn B₁ v / s) ^ 2 :=
                    Finset.sum_le_sum fun j hj ↦ by
                      rw [← sq_abs (v j)]
                      exact pow_le_pow_left₀ (abs_nonneg _) (hpt j hj) 2
                _ = B₂.card * (Matrix.vecL1NormOn B₁ v / s) ^ 2 := by simp
                _ ≤ s * (Matrix.vecL1NormOn B₁ v / s) ^ 2 :=
                    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hB₂_card) (sq_nonneg _)
                _ = (Matrix.vecL1NormOn B₁ v) ^ 2 / s := by field_simp [hs_pos.ne']
            exact (Real.sqrt_le_sqrt hsq).trans_eq
              (Real.sqrt_sq (div_nonneg (Matrix.vecL1NormOn_nonneg B₁ v) (Real.sqrt_nonneg _)))
          refine ⟨B₁ :: B₂ :: rest, ?_, ?_, ?_, ?_⟩
          · intro B hB; rcases List.mem_cons.mp hB with rfl | hB'
            · exact ⟨hB₁_sub, hB₁_eq.le⟩
            · exact ⟨(hL'_sub B hB').1.trans Finset.sdiff_subset, (hL'_sub B hB').2⟩
          · refine List.pairwise_cons.mpr ⟨fun B hB ↦ ?_, hL'_disj⟩
            exact Finset.disjoint_left.mpr fun j hjB₁ hjB ↦
              (Finset.mem_sdiff.mp ((hL'_sub B hB).1 hjB)).2 hjB₁
          · intro j hj; by_cases hjB₁ : j ∈ B₁
            · exact ⟨B₁, List.mem_cons_self .., hjB₁⟩
            · obtain ⟨B, hB, hjB⟩ := hL'_cov j (Finset.mem_sdiff.mpr ⟨hj, hjB₁⟩)
              exact ⟨B, List.mem_cons_of_mem _ hB, hjB⟩
          · have hsplit : Matrix.vecL1NormOn B₁ v + Matrix.vecL1NormOn R' v =
                Matrix.vecL1NormOn R v := by
              rw [Matrix.vecL1NormOn_def, Matrix.vecL1NormOn_def, Matrix.vecL1NormOn_def,
                ← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hB₁_sub]
            rw [List.tail_cons, List.map_cons, List.sum_cons]
            rw [List.tail_cons] at hL'_sum
            exact (add_le_add hB₂_le hL'_sum).trans_eq (by rw [← add_div, hsplit])

private lemma shell_partition_bound {J : Type*} [Fintype J] [DecidableEq J] {S : Finset J}
    (hS : 0 < S.card) {α : ℝ} (hα : 0 ≤ α) {Δ : J → ℝ} (hΔ : Δ ∈ Matrix.compatibilityCone S α) :
    ∃ (T₀ : Finset J) (tail : List (Finset J)),
      Disjoint S T₀ ∧ T₀.card ≤ S.card ∧
      (∀ B ∈ tail, B.card ≤ S.card ∧ Disjoint S B ∧ Disjoint T₀ B) ∧
      Δ = restrictVec (S ∪ T₀) Δ + (tail.map fun B ↦ restrictVec B Δ).sum ∧
      Matrix.vecL2NormSq Δ = Matrix.vecL2NormSq (restrictVec (S ∪ T₀) Δ) +
        (tail.map fun B ↦ Matrix.vecL2NormSq (restrictVec B Δ)).sum ∧
      (tail.map fun B ↦ Real.sqrt (Matrix.vecL2NormSq (restrictVec B Δ))).sum ≤
        α * Real.sqrt (Matrix.vecL2NormSq (restrictVec S Δ)) := by
  obtain ⟨L, hL_sub, hL_disj, hL_cov, hL_sum⟩ := shell_partition_bound_aux hS Δ Sᶜ
  set T₀ : Finset J := L.headD ∅
  set tail : List (Finset J) := L.tail
  have hT₀_sub : T₀ ⊆ Sᶜ := by
    cases L with
    | nil => exact Finset.empty_subset _
    | cons B _ => exact (hL_sub B (List.mem_cons_self ..)).1
  have hT₀_card : T₀.card ≤ S.card := by
    cases L with
    | nil => simp [T₀]
    | cons B _ => exact (hL_sub B (List.mem_cons_self ..)).2
  have hdisj : Disjoint S T₀ :=
    Finset.disjoint_right.mpr fun j hj ↦ Finset.mem_compl.mp (hT₀_sub hj)
  have hL_eq : restrictVec Sᶜ Δ = (L.map fun B ↦ restrictVec B Δ).sum := by
    ext j; rw [restrictVec_list_sum_apply Δ L hL_disj j, restrictVec_apply]
    by_cases hj : j ∈ Sᶜ
    · simp [hj, hL_cov j hj]
    · have hnot : ¬ ∃ B ∈ L, j ∈ B := fun ⟨B, hB, hjB⟩ ↦ hj ((hL_sub B hB).1 hjB)
      simp [hj, hnot]
  have hht : (L.map fun B ↦ restrictVec B Δ).sum =
      restrictVec T₀ Δ + (tail.map fun B ↦ restrictVec B Δ).sum := by
    cases L with
    | nil => ext j; simp [T₀, tail, restrictVec]
    | cons _ _ => simp [T₀, tail]
  have hL_l2 : Matrix.vecL2NormSq (restrictVec Sᶜ Δ) =
      (L.map fun B ↦ Matrix.vecL2NormSq (restrictVec B Δ)).sum :=
    vecL2NormSq_restrictVec_list Δ L Sᶜ (fun B hB ↦ (hL_sub B hB).1) hL_disj hL_cov
  have hht_l2 : (L.map fun B ↦ Matrix.vecL2NormSq (restrictVec B Δ)).sum =
      Matrix.vecL2NormSq (restrictVec T₀ Δ) +
        (tail.map fun B ↦ Matrix.vecL2NormSq (restrictVec B Δ)).sum := by
    cases L with
    | nil => simp [T₀, tail, vecL2NormSq_restrictVec]
    | cons _ _ => simp [T₀, tail]
  refine ⟨T₀, tail, hdisj, hT₀_card, ?_, ?_, ?_, ?_⟩
  · intro B hB; cases L with
    | nil => exact (List.not_mem_nil hB).elim
    | cons _ _ =>
        simp only [tail, List.tail_cons] at hB
        have hB' := hL_sub B (List.mem_cons_of_mem _ hB)
        exact ⟨hB'.2, Finset.disjoint_right.mpr fun j hj ↦ Finset.mem_compl.mp (hB'.1 hj),
          (List.pairwise_cons.mp hL_disj).1 B hB⟩
  · calc Δ = restrictVec S Δ + restrictVec Sᶜ Δ := (restrictVec_add_compl S Δ).symm
      _ = restrictVec S Δ + (restrictVec T₀ Δ + (tail.map fun B ↦ restrictVec B Δ).sum) := by
          rw [hL_eq, hht]
      _ = restrictVec (S ∪ T₀) Δ + (tail.map fun B ↦ restrictVec B Δ).sum := by
          rw [restrictVec_union_of_disjoint hdisj Δ, add_assoc]
  · calc Matrix.vecL2NormSq Δ
      _ = Matrix.vecL2NormSq (restrictVec (S ∪ Sᶜ) Δ) := by
          rw [Finset.union_compl]; congr 1; ext j; simp [restrictVec]
      _ = Matrix.vecL2NormSq (restrictVec S Δ) + Matrix.vecL2NormSq (restrictVec Sᶜ Δ) :=
          vecL2NormSq_restrictVec_union disjoint_compl_right Δ
      _ = Matrix.vecL2NormSq (restrictVec S Δ) + Matrix.vecL2NormSq (restrictVec T₀ Δ) +
            (tail.map fun B ↦ Matrix.vecL2NormSq (restrictVec B Δ)).sum := by
          rw [hL_l2, hht_l2, add_assoc]
      _ = Matrix.vecL2NormSq (restrictVec (S ∪ T₀) Δ) +
            (tail.map fun B ↦ Matrix.vecL2NormSq (restrictVec B Δ)).sum := by
          rw [vecL2NormSq_restrictVec_union hdisj Δ]
  · have hsqrt_pos : (0 : ℝ) < Real.sqrt S.card := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hS)
    have hcone := Matrix.mem_compatibilityCone_iff.mp hΔ
    rw [Matrix.vecL1NormCompl_eq_vecL1NormOn_compl] at hcone
    calc (tail.map fun B ↦ Real.sqrt (Matrix.vecL2NormSq (restrictVec B Δ))).sum
      _ ≤ Matrix.vecL1NormOn Sᶜ Δ / Real.sqrt S.card := hL_sum
      _ ≤ (α * Matrix.vecL1NormOn S Δ) / Real.sqrt S.card :=
          div_le_div_of_nonneg_right hcone hsqrt_pos.le
      _ ≤ (α * (Real.sqrt S.card * Real.sqrt (Matrix.vecL2NormSq (restrictVec S Δ)))) /
            Real.sqrt S.card :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (vecL1NormOn_le_sqrt_card_mul_sqrt_vecL2NormSq S Δ) hα) hsqrt_pos.le
      _ = α * Real.sqrt (Matrix.vecL2NormSq (restrictVec S Δ)) := by
          field_simp [hsqrt_pos.ne']

end ShellHelpers

/-- **Greedy shell-partitioning implication (scale form)**: if `X` satisfies the restricted
isometry property of order `2 * S.card` with distortion `δ ≥ 0` and `(1 + 2 * √2 * α) * δ < 1`
for `α ≥ 0`, then `X` satisfies `SatisfiesRestrictedEigenvalue X S α` with constant
`√((1 - (1 + 2 * √2 * α) * δ) / (1 + α ^ 2))`. -/
theorem satisfiesRestrictedEigenvalue_of_hasRestrictedIsometry
    {M J : Type*} [Fintype M] [Fintype J]
    {X : Matrix M J ℝ} {S : Finset J} {α δ : ℝ}
    (hα : 0 ≤ α) (hδ0 : 0 ≤ δ)
    (hRIP : HasRestrictedIsometry X (2 * S.card) δ)
    (hδ : (1 + 2 * Real.sqrt 2 * α) * δ < 1) :
    SatisfiesRestrictedEigenvalue X S α
      (Real.sqrt ((1 - (1 + 2 * Real.sqrt 2 * α) * δ) / (1 + α ^ 2))) := by
  set num : ℝ := 1 - (1 + 2 * Real.sqrt 2 * α) * δ
  set den : ℝ := 1 + α ^ 2
  have hnum_pos : 0 < num := sub_pos.mpr hδ
  have hden_pos : 0 < den := by positivity
  have hkap_nonneg : 0 ≤ num / den := div_nonneg hnum_pos.le hden_pos.le
  refine satisfiesRestrictedEigenvalue_iff.mpr ⟨Real.sqrt_nonneg _, fun Δ hΔ ↦ ?_⟩
  rw [Real.sq_sqrt hkap_nonneg]
  by_cases hS : S.card = 0
  · have hS_empty : S = ∅ := Finset.card_eq_zero.mp hS
    have hcone := Matrix.mem_compatibilityCone_iff.mp hΔ
    rw [hS_empty, Matrix.vecL1NormCompl_empty, Matrix.vecL1NormOn_empty, mul_zero] at hcone
    have hΔ0 : Δ = 0 := Matrix.vecL1Norm_eq_zero_iff.mp
      (le_antisymm hcone (Matrix.vecL1Norm_nonneg Δ))
    simp [hΔ0]
  · classical
    obtain ⟨T₀, tail, hT₀_disj, hT₀_card, htail_prop, h_decomp, h_l2_decomp, h_tail_sum⟩ :=
      shell_partition_bound (Nat.pos_of_ne_zero hS) hα hΔ
    set u₀ : J → ℝ := restrictVec S Δ
    set u₁ : J → ℝ := restrictVec T₀ Δ
    set u₀₁ : J → ℝ := restrictVec (S ∪ T₀) Δ
    set w : J → ℝ := (tail.map fun B ↦ restrictVec B Δ).sum
    set norm_u₀₁ : ℝ := Real.sqrt (Matrix.vecL2NormSq u₀₁)
    have hu₀₁_split : u₀₁ = u₀ + u₁ := restrictVec_union_of_disjoint hT₀_disj Δ
    have hu₀₁_l2 : Matrix.vecL2NormSq u₀₁ =
        Matrix.vecL2NormSq u₀ + Matrix.vecL2NormSq u₁ :=
      vecL2NormSq_restrictVec_union hT₀_disj Δ
    have hu₀_le_u₀₁ : Matrix.vecL2NormSq u₀ ≤ Matrix.vecL2NormSq u₀₁ := by
      linarith [Matrix.vecL2NormSq_nonneg u₁]
    have hnorm_u₀_le : Real.sqrt (Matrix.vecL2NormSq u₀) ≤ norm_u₀₁ :=
      Real.sqrt_le_sqrt hu₀_le_u₀₁
    have hl2_Δ_le : Matrix.vecL2NormSq Δ ≤ den * Matrix.vecL2NormSq u₀₁ := by
      have hsq_list : (tail.map fun B ↦ Matrix.vecL2NormSq (restrictVec B Δ)).sum ≤
          ((tail.map fun B ↦ Real.sqrt (Matrix.vecL2NormSq (restrictVec B Δ))).sum) ^ 2 := by
        have hmap : (tail.map fun B ↦ Matrix.vecL2NormSq (restrictVec B Δ)) =
            ((tail.map fun B ↦ Real.sqrt (Matrix.vecL2NormSq (restrictVec B Δ))).map
              (· ^ 2)) := by
          rw [List.map_map]
          refine List.map_congr_left fun B _ ↦ ?_
          exact (Real.sq_sqrt (Matrix.vecL2NormSq_nonneg _)).symm
        rw [hmap]
        exact list_sum_sq_le_sq_sum _ fun x hx ↦ by
          rcases List.mem_map.mp hx with ⟨B, _, rfl⟩; exact Real.sqrt_nonneg _
      have htail_sq : (tail.map fun B ↦ Matrix.vecL2NormSq (restrictVec B Δ)).sum ≤
          α ^ 2 * Matrix.vecL2NormSq u₀₁ := by
        calc (tail.map fun B ↦ Matrix.vecL2NormSq (restrictVec B Δ)).sum
          _ ≤ ((tail.map fun B ↦ Real.sqrt (Matrix.vecL2NormSq (restrictVec B Δ))).sum) ^ 2 :=
              hsq_list
          _ ≤ (α * Real.sqrt (Matrix.vecL2NormSq u₀)) ^ 2 :=
              pow_le_pow_left₀ (List.sum_nonneg fun x hx ↦ by
                rcases List.mem_map.mp hx with ⟨B, _, rfl⟩; exact Real.sqrt_nonneg _)
                h_tail_sum 2
          _ = α ^ 2 * Matrix.vecL2NormSq u₀ := by
              rw [mul_pow, Real.sq_sqrt (Matrix.vecL2NormSq_nonneg u₀)]
          _ ≤ α ^ 2 * Matrix.vecL2NormSq u₀₁ :=
              mul_le_mul_of_nonneg_left hu₀_le_u₀₁ (sq_nonneg α)
      rw [h_l2_decomp]
      calc Matrix.vecL2NormSq u₀₁ +
            (tail.map fun B ↦ Matrix.vecL2NormSq (restrictVec B Δ)).sum
        _ ≤ Matrix.vecL2NormSq u₀₁ + α ^ 2 * Matrix.vecL2NormSq u₀₁ :=
            add_le_add le_rfl htail_sq
        _ = den * Matrix.vecL2NormSq u₀₁ := by simp only [den]; ring
    have hrip_u₀₁ : (1 - δ) * Matrix.vecL2NormSq u₀₁ ≤ designNormSq X u₀₁ := by
      have hcard01 : (S ∪ T₀).card ≤ 2 * S.card := by
        rw [Finset.card_union_of_disjoint hT₀_disj]; omega
      exact (hRIP (S ∪ T₀) hcard01 u₀₁
        fun j hj ↦ restrictVec_eq_zero_of_not_mem hj).1
    have hnorm01_sum : Real.sqrt (Matrix.vecL2NormSq u₀) + Real.sqrt (Matrix.vecL2NormSq u₁) ≤
        Real.sqrt 2 * norm_u₀₁ := by
      have hsq : (Real.sqrt (Matrix.vecL2NormSq u₀) + Real.sqrt (Matrix.vecL2NormSq u₁)) ^ 2 ≤
          (Real.sqrt 2 * norm_u₀₁) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt zero_le_two,
          Real.sq_sqrt (Matrix.vecL2NormSq_nonneg u₀₁), hu₀₁_l2]
        have ha : Real.sqrt (Matrix.vecL2NormSq u₀) ^ 2 = Matrix.vecL2NormSq u₀ :=
          Real.sq_sqrt (Matrix.vecL2NormSq_nonneg u₀)
        have hb : Real.sqrt (Matrix.vecL2NormSq u₁) ^ 2 = Matrix.vecL2NormSq u₁ :=
          Real.sq_sqrt (Matrix.vecL2NormSq_nonneg u₁)
        nlinarith [sq_nonneg (Real.sqrt (Matrix.vecL2NormSq u₀) -
          Real.sqrt (Matrix.vecL2NormSq u₁))]
      exact (sq_le_sq₀ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp hsq
    have hcross_w : |designInner X u₀₁ w| ≤
        Real.sqrt 2 * α * δ * Matrix.vecL2NormSq u₀₁ := by
      have hinner_w : designInner X u₀₁ w =
          (tail.map fun B ↦ designInner X u₀₁ (restrictVec B Δ)).sum := by
        rw [show w = (tail.map fun B ↦ restrictVec B Δ).sum from rfl,
          designInner_list_sum_right, List.map_map]; rfl
      have hterm : ∀ B ∈ tail, |designInner X u₀₁ (restrictVec B Δ)| ≤
          (δ * Real.sqrt 2 * norm_u₀₁) *
            Real.sqrt (Matrix.vecL2NormSq (restrictVec B Δ)) := by
        intro B hB
        obtain ⟨hB_card, hB_S, hB_T₀⟩ := htail_prop B hB
        have hb0 := rip_inner_prod_le hRIP hB_S
          (by rw [Finset.card_union_of_disjoint hB_S]; omega)
          (fun j hj ↦ restrictVec_eq_zero_of_not_mem hj)
          (fun j hj ↦ restrictVec_eq_zero_of_not_mem hj) (u := u₀) (v := restrictVec B Δ)
        have hb1 := rip_inner_prod_le hRIP hB_T₀
          (by rw [Finset.card_union_of_disjoint hB_T₀]; omega)
          (fun j hj ↦ restrictVec_eq_zero_of_not_mem hj)
          (fun j hj ↦ restrictVec_eq_zero_of_not_mem hj) (u := u₁) (v := restrictVec B Δ)
        calc |designInner X u₀₁ (restrictVec B Δ)|
          _ = |designInner X u₀ (restrictVec B Δ) +
                designInner X u₁ (restrictVec B Δ)| := by
              rw [hu₀₁_split, designInner_add_left]
          _ ≤ |designInner X u₀ (restrictVec B Δ)| +
                |designInner X u₁ (restrictVec B Δ)| := abs_add_le _ _
          _ ≤ δ * Real.sqrt (Matrix.vecL2NormSq u₀) *
                Real.sqrt (Matrix.vecL2NormSq (restrictVec B Δ)) +
                δ * Real.sqrt (Matrix.vecL2NormSq u₁) *
                  Real.sqrt (Matrix.vecL2NormSq (restrictVec B Δ)) := add_le_add hb0 hb1
          _ = δ * (Real.sqrt (Matrix.vecL2NormSq u₀) + Real.sqrt (Matrix.vecL2NormSq u₁)) *
                Real.sqrt (Matrix.vecL2NormSq (restrictVec B Δ)) := by ring
          _ ≤ δ * (Real.sqrt 2 * norm_u₀₁) *
                Real.sqrt (Matrix.vecL2NormSq (restrictVec B Δ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm01_sum hδ0)
                (Real.sqrt_nonneg _)
          _ = (δ * Real.sqrt 2 * norm_u₀₁) *
                Real.sqrt (Matrix.vecL2NormSq (restrictVec B Δ)) := by ring
      have hlist_abs : ∀ (xs : List (Finset J)) (f : Finset J → ℝ),
          |(xs.map f).sum| ≤ (xs.map fun B ↦ |f B|).sum := by
        intro xs f; induction xs with
        | nil => simp
        | cons x xs ih =>
            simp only [List.map_cons, List.sum_cons]
            exact (abs_add_le _ _).trans (add_le_add le_rfl ih)
      have hlist_mul : ∀ (xs : List (Finset J)) (c : ℝ) (f g : Finset J → ℝ),
          (∀ B ∈ xs, f B ≤ c * g B) → (xs.map f).sum ≤ c * (xs.map g).sum := by
        intro xs c f g hfg; induction xs with
        | nil => simp
        | cons x xs ih =>
            simp only [List.map_cons, List.sum_cons, mul_add]
            exact add_le_add (hfg x (List.mem_cons_self ..))
              (ih fun B hB ↦ hfg B (List.mem_cons_of_mem _ hB))
      have hc_nonneg : 0 ≤ δ * Real.sqrt 2 * norm_u₀₁ :=
        mul_nonneg (mul_nonneg hδ0 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
      calc |designInner X u₀₁ w|
        _ = |(tail.map fun B ↦ designInner X u₀₁ (restrictVec B Δ)).sum| := by
            rw [hinner_w]
        _ ≤ (tail.map fun B ↦ |designInner X u₀₁ (restrictVec B Δ)|).sum := hlist_abs _ _
        _ ≤ (δ * Real.sqrt 2 * norm_u₀₁) *
              (tail.map fun B ↦ Real.sqrt (Matrix.vecL2NormSq (restrictVec B Δ))).sum :=
            hlist_mul tail _ _ _ hterm
        _ ≤ (δ * Real.sqrt 2 * norm_u₀₁) * (α * Real.sqrt (Matrix.vecL2NormSq u₀)) :=
            mul_le_mul_of_nonneg_left h_tail_sum hc_nonneg
        _ ≤ (δ * Real.sqrt 2 * norm_u₀₁) * (α * norm_u₀₁) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm_u₀_le hα) hc_nonneg
        _ = Real.sqrt 2 * α * δ * Matrix.vecL2NormSq u₀₁ := by
            have hsq : norm_u₀₁ * norm_u₀₁ = Matrix.vecL2NormSq u₀₁ := by
              simpa only [sq] using Real.sq_sqrt (Matrix.vecL2NormSq_nonneg u₀₁)
            calc (δ * Real.sqrt 2 * norm_u₀₁) * (α * norm_u₀₁)
              _ = Real.sqrt 2 * α * δ * (norm_u₀₁ * norm_u₀₁) := by ring
              _ = Real.sqrt 2 * α * δ * Matrix.vecL2NormSq u₀₁ := by rw [hsq]
    have hdes_ge : num * Matrix.vecL2NormSq u₀₁ ≤ designNormSq X Δ := by
      have h_exp : designNormSq X Δ =
          designNormSq X u₀₁ + 2 * designInner X u₀₁ w + designNormSq X w := by
        rw [h_decomp, designNormSq_add]
      have hw_nonneg : 0 ≤ designNormSq X w := Matrix.designNormSq_nonneg X w
      have hneg_abs : -(Real.sqrt 2 * α * δ * Matrix.vecL2NormSq u₀₁) ≤
          designInner X u₀₁ w := (abs_le.mp hcross_w).1
      calc num * Matrix.vecL2NormSq u₀₁
        _ = (1 - δ) * Matrix.vecL2NormSq u₀₁ -
              2 * (Real.sqrt 2 * α * δ * Matrix.vecL2NormSq u₀₁) := by simp only [num]; ring
        _ ≤ designNormSq X u₀₁ + 2 * designInner X u₀₁ w + designNormSq X w := by linarith
        _ = designNormSq X Δ := h_exp.symm
    calc (num / den) * Matrix.vecL2NormSq Δ
      _ ≤ (num / den) * (den * Matrix.vecL2NormSq u₀₁) :=
          mul_le_mul_of_nonneg_left hl2_Δ_le hkap_nonneg
      _ = num * Matrix.vecL2NormSq u₀₁ := by field_simp [hden_pos.ne']
      _ ≤ designNormSq X Δ := hdes_ge

/-- **Greedy shell-partitioning implication (quadratic form)**: if `X` satisfies the restricted
isometry property of order `2 * S.card` with distortion `δ ≥ 0` and `(1 + 2 * √2 * α) * δ < 1`
for `α ≥ 0`, then `X` satisfies `PaperLib.Matrix.HasRestrictedEigenvalue X S α` with constant
`(1 - (1 + 2 * √2 * α) * δ) / (1 + α ^ 2)`. -/
theorem hasRestrictedEigenvalue_of_hasRestrictedIsometry
    {M J : Type*} [Fintype M] [Fintype J]
    {X : Matrix M J ℝ} {S : Finset J} {α δ : ℝ}
    (hα : 0 ≤ α) (hδ0 : 0 ≤ δ)
    (hRIP : HasRestrictedIsometry X (2 * S.card) δ)
    (hδ : (1 + 2 * Real.sqrt 2 * α) * δ < 1) :
    HasRestrictedEigenvalue X S α ((1 - (1 + 2 * Real.sqrt 2 * α) * δ) / (1 + α ^ 2)) := by
  have hre := satisfiesRestrictedEigenvalue_of_hasRestrictedIsometry hα hδ0 hRIP hδ
  have hnonneg : 0 ≤ (1 - (1 + 2 * Real.sqrt 2 * α) * δ) / (1 + α ^ 2) :=
    div_nonneg (sub_nonneg.mpr hδ.le) (by positivity)
  simpa only [Real.sq_sqrt hnonneg] using hre.hasRestrictedEigenvalue

example :
    let S : Finset (Fin 2) := {0}
    let v : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else 3
    v ≠ 0 ∧ v ∈ Matrix.compatibilityCone S 3 ∧
      SatisfiesRestrictedEigenvalue Matrix.hadamardTwo S 3
        (Real.sqrt ((1 - (1 + 2 * Real.sqrt 2 * 3) * 0) / (1 + 3 ^ 2))) ∧
      HasRestrictedEigenvalue Matrix.hadamardTwo S 3
        ((1 - (1 + 2 * Real.sqrt 2 * 3) * 0) / (1 + 3 ^ 2)) := by
  intro S v
  have hv_ne : v ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    norm_num [v] at h0
  have hv_cone : v ∈ Matrix.compatibilityCone S 3 := by
    rw [Matrix.mem_compatibilityCone_iff, Matrix.vecL1NormCompl_def, Matrix.vecL1Norm_def,
      Matrix.vecL1NormOn_def]
    simp only [Fin.sum_univ_two, Finset.sum_singleton, v, S]
    norm_num
  have hRIP : HasRestrictedIsometry Matrix.hadamardTwo (2 * S.card) 0 :=
    Matrix.hadamardTwo_hasRestrictedIsometry_zero _
  have hδ : (1 + 2 * Real.sqrt 2 * (3 : ℝ)) * (0 : ℝ) < 1 := by norm_num
  refine ⟨hv_ne, hv_cone,
    satisfiesRestrictedEigenvalue_of_hasRestrictedIsometry (by norm_num) le_rfl hRIP hδ,
    hasRestrictedEigenvalue_of_hasRestrictedIsometry (by norm_num) le_rfl hRIP hδ⟩

end Matrix

end PaperLib
