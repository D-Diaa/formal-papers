module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul

import PaperLib.Optimization.IntegerProgramming.Motzkin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Active-Coordinate Polyhedral Separation via Motzkin's Transposition Theorem

This module derives active-coordinate polyhedral separation over arbitrary linearly ordered fields
and in Euclidean standard-form polyhedra from Motzkin's transposition theorem of the alternative
(`Matrix.exists_forall_mulVec_lt_zero_and_le_zero_iff` in
`PaperLib.Optimization.IntegerProgramming.Motzkin`).

Given a standard-form polyhedron `P = {x ≥ 0 | M *ᵥ x = c}` admitting a strictly positive Slater
point `x₁ > 0`, and any boundary point `x₀` satisfying `M *ᵥ x₀ = c` with active coordinate set
`A = {j | x₀ j = 0}`, every subset `J ⊆ A` satisfies a quantitative separation dichotomy:
either `J` is nonempty and dominates some remaining active coordinate `j₀ ∈ A \ J` uniformly across
`P` (`x j₀ ≤ C * max_{j ∈ J} x j`), or there is a kernel direction `p` (`M *ᵥ p = 0`) vanishing on
`J` and bounded away from zero on `A \ J` (`p j ≥ 1`), with a uniform constant `C ≥ 1` valid over
all `J ⊆ A` in `EuclideanSpace ℝ n`.

## Main declarations

- `Matrix.exists_polyhedral_active_separation_of_subset`: per-subset active-coordinate Motzkin
  separation alternative over an arbitrary linearly ordered field `K`.
- `Matrix.exists_polyhedral_active_separation`: uniform-constant active-coordinate polyhedral
  separation lemma over `EuclideanSpace ℝ n`.
- `Matrix.exists_nontrivial_polyhedral_active_separation_witness`,
  `Matrix.exists_polyhedral_active_separation_slater_counterexample`: concrete nontrivial positive
  and Slater-sharpness witnesses.
-/

public section

namespace Matrix

section PolyhedralActiveSeparation

private lemma exists_pos_mulVec_and_mulVec_eq_zero_iff
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {m₁ m₃ n : Type*} [Fintype m₁] [Fintype m₃] [Fintype n]
    (A : Matrix m₁ n K) (C : Matrix m₃ n K) :
    (∃ x : n → K, (∀ i, 0 < (A *ᵥ x) i) ∧ C *ᵥ x = 0) ↔
      ¬ ∃ (y₁ : m₁ → K) (y₃ : m₃ → K),
        0 ≤ y₁ ∧ y₁ ≠ 0 ∧ Aᵀ *ᵥ y₁ + Cᵀ *ᵥ y₃ = 0 := by
  let B : Matrix (m₃ ⊕ m₃) n K :=
    Matrix.of fun r c ↦ Sum.elim (fun k ↦ C k c) (fun k ↦ -C k c) r
  have hB_inl (x : n → K) (k : m₃) : (B *ᵥ x) (Sum.inl k) = (C *ᵥ x) k := by
    simp [B, mulVec, dotProduct]
  have hB_inr (x : n → K) (k : m₃) : (B *ᵥ x) (Sum.inr k) = -(C *ᵥ x) k := by
    simp [B, mulVec, dotProduct, Finset.sum_neg_distrib]
  have hprimal :
      (∃ x : n → K, (∀ i, 0 < (A *ᵥ x) i) ∧ C *ᵥ x = 0) ↔
        ∃ x : n → K, (∀ i, ((-A) *ᵥ x) i < 0) ∧ B *ᵥ x ≤ 0 := by
    refine exists_congr fun x ↦ ?_
    constructor
    · rintro ⟨hxA, hxC⟩
      refine ⟨fun i ↦ ?_, fun r ↦ ?_⟩
      · simpa [neg_mulVec, Pi.neg_apply, neg_lt_zero] using hxA i
      · cases r with
        | inl k =>
          have hk : (C *ᵥ x) k = 0 := congrFun hxC k
          simpa [hB_inl] using hk.le
        | inr k =>
          have hk : (C *ᵥ x) k = 0 := congrFun hxC k
          simp [hB_inr, hk]
    · rintro ⟨hxA, hxB⟩
      refine ⟨fun i ↦ ?_, funext fun k ↦ le_antisymm ?_ ?_⟩
      · simpa [neg_mulVec, Pi.neg_apply, neg_lt_zero] using hxA i
      · simpa [hB_inl] using hxB (Sum.inl k)
      · exact neg_nonpos.mp (by simpa [hB_inr] using hxB (Sum.inr k))
  have hBt (z : m₃ ⊕ m₃ → K) :
      Bᵀ *ᵥ z = Cᵀ *ᵥ ((fun k ↦ z (Sum.inl k)) - fun k ↦ z (Sum.inr k)) := by
    ext c
    simp only [B, mulVec, dotProduct, transpose_apply, of_apply, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr, neg_mul, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib]
    ring
  rw [hprimal, (-A).exists_forall_mulVec_lt_zero_and_le_zero_iff B]
  constructor
  · intro h ⟨y₁, y₃, hy₁0, hy₁_ne, hsum⟩
    let z : m₃ ⊕ m₃ → K := Sum.elim (fun k ↦ max (-y₃ k) 0) (fun k ↦ max (y₃ k) 0)
    have hz0 : 0 ≤ z := fun r ↦ by
      cases r with
      | inl k => exact le_max_right (-y₃ k) 0
      | inr k => exact le_max_right (y₃ k) 0
    have hz_sub : (fun k ↦ z (Sum.inl k)) - (fun k ↦ z (Sum.inr k)) = -y₃ := by
      ext k
      simp only [Pi.sub_apply, Pi.neg_apply, z, Sum.elim_inl, Sum.elim_inr]
      rcases le_total 0 (y₃ k) with hk | hk
      · rw [max_eq_right (neg_nonpos.mpr hk), max_eq_left hk, zero_sub]
      · rw [max_eq_left (neg_nonneg.mpr hk), max_eq_right hk, sub_zero]
    have hAB : (-A)ᵀ *ᵥ y₁ + Bᵀ *ᵥ z = 0 := by
      rw [hBt z, hz_sub, transpose_neg, neg_mulVec, mulVec_neg]
      ext c
      have hc := congrFun hsum c
      simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hc ⊢
      linarith
    exact hy₁_ne (h y₁ z hy₁0 hz0 hAB)
  · intro h y₁ z hy₁0 hz0 hAB
    by_contra hy₁_ne
    let y₃ : m₃ → K := fun k ↦ z (Sum.inr k) - z (Sum.inl k)
    have hsum : Aᵀ *ᵥ y₁ + Cᵀ *ᵥ y₃ = 0 := by
      rw [hBt z, transpose_neg, neg_mulVec] at hAB
      ext c
      have hc := congrFun hAB c
      simp only [y₃, Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hc ⊢
      have hneg : (Cᵀ *ᵥ (fun k ↦ z (Sum.inr k) - z (Sum.inl k))) c =
          -(Cᵀ *ᵥ ((fun k ↦ z (Sum.inl k)) - fun k ↦ z (Sum.inr k))) c := by
        simp only [mulVec, dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
        ring
      rw [hneg]
      linarith
    exact h ⟨y₁, y₃, hy₁0, hy₁_ne, hsum⟩

/-- **Per-subset active-coordinate polyhedral separation (ordered-field Motzkin form).**
Let `K` be a linearly ordered field, `M : Matrix m n K`, `c : m → K`, and `x₀ : n → K` satisfy
`M *ᵥ x₀ = c`, with active index set `A := {j : n | x₀ j = 0}`. For every subset `J ⊆ A`,
either:
1. `J.Nonempty` and there exist `j₀ ∈ A \ J` and a scalar `C ≥ 0` such that
   `x j₀ ≤ C * J.sup' hJ x` for every `x ≥ 0` with `M *ᵥ x = c`, or
2. there exists `p : n → K` with `M *ᵥ p = 0`, `p j = 0` for `j ∈ J`, and `1 ≤ p j` for
   `j ∈ A \ J`. -/
theorem exists_polyhedral_active_separation_of_subset
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {m n : Type*} [Finite m] [Fintype n] [DecidableEq n]
    (M : Matrix m n K) (c : m → K) (x₀ : n → K)
    (hx₀_eq : M *ᵥ x₀ = c)
    (hslater : ∃ x₁ : n → K, (∀ j, 0 < x₁ j) ∧ M *ᵥ x₁ = c)
    (J : Finset n) (hJA : J ⊆ Finset.univ.filter fun j ↦ x₀ j = 0) :
    (∃ (hJ : J.Nonempty), ∃ j₀ ∈ (Finset.univ.filter fun j ↦ x₀ j = 0) \ J, ∃ C : K, 0 ≤ C ∧
      ∀ x : n → K, 0 ≤ x → M *ᵥ x = c → x j₀ ≤ C * J.sup' hJ x) ∨
    (∃ p : n → K, M *ᵥ p = 0 ∧ (∀ j ∈ J, p j = 0) ∧
      ∀ j ∈ (Finset.univ.filter fun j ↦ x₀ j = 0) \ J, 1 ≤ p j) := by
  classical
  let _ : Fintype m := Fintype.ofFinite m
  let A : Finset n := Finset.univ.filter fun j ↦ x₀ j = 0
  let B : Finset n := A \ J
  change (∃ (hJ : J.Nonempty), ∃ j₀ ∈ B, ∃ C : K, 0 ≤ C ∧
      ∀ x : n → K, 0 ≤ x → M *ᵥ x = c → x j₀ ≤ C * J.sup' hJ x) ∨
    (∃ p : n → K, M *ᵥ p = 0 ∧ (∀ j ∈ J, p j = 0) ∧ ∀ j ∈ B, 1 ≤ p j)
  by_cases hB : B = ∅
  · right
    refine ⟨0, mulVec_zero M, fun _ _ ↦ rfl, fun j hj ↦ ?_⟩
    rw [hB] at hj
    exact (Finset.notMem_empty j hj).elim
  · have hB_ne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr hB
    let S₁ : Matrix {j : n // j ∈ B} n K :=
      Matrix.of fun j k ↦ if k = j.1 then (1 : K) else 0
    let S₃ : Matrix (m ⊕ {j : n // j ∈ J}) n K :=
      Matrix.of fun r k ↦ Sum.elim (fun i ↦ M i k)
        (fun j ↦ if k = j.1 then (1 : K) else 0) r
    have hmotzkin := exists_pos_mulVec_and_mulVec_eq_zero_iff S₁ S₃
    by_cases hp :
        ∃ p : n → K, (∀ j : {j : n // j ∈ B}, 0 < (S₁ *ᵥ p) j) ∧ S₃ *ᵥ p = 0
    · right
      rcases hp with ⟨p, hp1, hp3⟩
      let q : K := B.inf' hB_ne (fun j ↦ p j)
      have hS₁ (j : {j : n // j ∈ B}) : (S₁ *ᵥ p) j = p j.1 := by
        simp [S₁, mulVec, dotProduct]
      have hq_pos : 0 < q := by
        obtain ⟨j₀, hj₀B, hj₀⟩ := Finset.exists_mem_eq_inf' hB_ne (fun j ↦ p j)
        change 0 < B.inf' hB_ne (fun j ↦ p j)
        rw [hj₀]
        simpa [hS₁ ⟨j₀, hj₀B⟩] using hp1 ⟨j₀, hj₀B⟩
      refine ⟨q⁻¹ • p, ?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
      · have hMp : M *ᵥ p = 0 := by
          ext i
          have hi := congrFun hp3 (Sum.inl i)
          simpa [S₃, mulVec, dotProduct] using hi
        rw [mulVec_smul, hMp, smul_zero]
      · have hpj : p j = 0 := by
          have hj' := congrFun hp3 (Sum.inr ⟨j, hj⟩)
          simpa [S₃, mulVec, dotProduct] using hj'
        simp [Pi.smul_apply, smul_eq_mul, hpj]
      · rw [Pi.smul_apply, smul_eq_mul]
        have hle : q ≤ p j := Finset.inf'_le (fun k ↦ p k) hj
        have hmul : q⁻¹ * q ≤ q⁻¹ * p j := mul_le_mul_of_nonneg_left hle (inv_pos.mpr hq_pos).le
        have hinv : q⁻¹ * q = 1 := inv_mul_cancel₀ hq_pos.ne'
        exact hinv ▸ hmul
    · left
      have hdual := (not_iff_not.mpr hmotzkin).mp hp
      rw [not_not] at hdual
      rcases hdual with ⟨y₁, y₃, hy₁0, hy₁_ne, hsum⟩
      let η : m → K := fun i ↦ y₃ (Sum.inl i)
      let θ : {j : n // j ∈ J} → K := fun j ↦ y₃ (Sum.inr j)
      let w : n → K := fun k ↦
        (if hkB : k ∈ B then y₁ ⟨k, hkB⟩ else 0) +
          (if hkJ : k ∈ J then θ ⟨k, hkJ⟩ else 0)
      have hw_of_mem_B {k : n} (hkB : k ∈ B) : w k = y₁ ⟨k, hkB⟩ := by
        have hkJ : k ∉ J := (Finset.mem_sdiff.mp hkB).2
        simp [w, hkB, hkJ]
      have hMw : Mᵀ *ᵥ η + w = 0 := by
        ext k
        have h1 : (S₁ᵀ *ᵥ y₁) k = if hkB : k ∈ B then y₁ ⟨k, hkB⟩ else 0 := by
          simp only [S₁, mulVec, dotProduct, transpose_apply, of_apply]
          split_ifs with hkB
          · rw [Finset.sum_eq_single ⟨k, hkB⟩]
            · simp
            · rintro ⟨j, hj⟩ _ hne
              have : k ≠ j := fun h ↦ hne (Subtype.ext h.symm)
              simp [this]
            · intro hmem
              exact (hmem (Finset.mem_univ _)).elim
          · refine Finset.sum_eq_zero fun ⟨j, hj⟩ _ ↦ ?_
            have : k ≠ j := fun h ↦ hkB (h ▸ hj)
            simp [this]
        have h3 : (S₃ᵀ *ᵥ y₃) k =
            (Mᵀ *ᵥ η) k + if hkJ : k ∈ J then θ ⟨k, hkJ⟩ else 0 := by
          simp only [S₃, mulVec, dotProduct, transpose_apply, of_apply,
            Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
          congr 1
          split_ifs with hkJ
          · rw [Finset.sum_eq_single ⟨k, hkJ⟩]
            · simp [θ]
            · rintro ⟨j, hj⟩ _ hne
              have : k ≠ j := fun h ↦ hne (Subtype.ext h.symm)
              simp [this]
            · intro hmem
              exact (hmem (Finset.mem_univ _)).elim
          · refine Finset.sum_eq_zero fun ⟨j, hj⟩ _ ↦ ?_
            have : k ≠ j := fun h ↦ hkJ (h ▸ hj)
            simp [this]
        have hk' : (S₁ᵀ *ᵥ y₁) k + (S₃ᵀ *ᵥ y₃) k = 0 := congrFun hsum k
        rw [h1, h3] at hk'
        simpa [w, Pi.add_apply, add_assoc, add_comm, add_left_comm] using hk'
      have hpairing (x : n → K) (hx_eq : M *ᵥ x = c) :
          w ⬝ᵥ x = -(η ⬝ᵥ c) := by
        have hadj : (Mᵀ *ᵥ η) ⬝ᵥ x = η ⬝ᵥ (M *ᵥ x) := by
          simp only [mulVec, dotProduct, transpose_apply, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        have hsum0 : (Mᵀ *ᵥ η + w) ⬝ᵥ x = 0 := by
          rw [hMw, zero_dotProduct]
        rw [add_dotProduct, hadj, hx_eq] at hsum0
        exact eq_neg_of_add_eq_zero_right hsum0
      have hy₁_ex : ∃ j₀ : {j : n // j ∈ B}, 0 < y₁ j₀ := by
        by_contra hnone
        push Not at hnone
        apply hy₁_ne
        ext j
        exact le_antisymm (hnone j) (hy₁0 j)
      rcases hy₁_ex with ⟨⟨j₀, hj₀B⟩, hj₀_pos⟩
      have hwx₀ : w ⬝ᵥ x₀ = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hkA : k ∈ A
        · have hkx₀ : x₀ k = 0 := (Finset.mem_filter.mp hkA).2
          rw [hkx₀, mul_zero]
        · have hkB : k ∉ B := fun hk ↦ hkA (Finset.mem_sdiff.mp hk).1
          have hkJ : k ∉ J := fun hk ↦ hkA (hJA hk)
          simp [w, hkB, hkJ]
      have hηc : η ⬝ᵥ c = 0 := by
        have h := hpairing x₀ hx₀_eq
        rw [hwx₀] at h
        exact neg_eq_zero.mp h.symm
      have hwx_zero (x : n → K) (hx_eq : M *ᵥ x = c) : w ⬝ᵥ x = 0 := by
        rw [hpairing x hx_eq, hηc, neg_zero]
      have hJ_ne : J.Nonempty := by
        by_contra hJ_empty
        rw [Finset.not_nonempty_iff_eq_empty] at hJ_empty
        rcases hslater with ⟨x₁, hx₁_pos, hx₁_eq⟩
        have hwx₁ : w ⬝ᵥ x₁ = 0 := hwx_zero x₁ hx₁_eq
        have hsum_pos : 0 < w ⬝ᵥ x₁ := by
          refine Finset.sum_pos' (fun k _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
          · by_cases hkB : k ∈ B
            · have hw_nonneg : 0 ≤ w k := by
                rw [hw_of_mem_B hkB]
                exact hy₁0 ⟨k, hkB⟩
              exact mul_nonneg hw_nonneg (hx₁_pos k).le
            · have hkJ : k ∉ J := by simp [hJ_empty]
              simp [w, hkB, hkJ]
          · have hw_pos : 0 < w j₀ := by
              rw [hw_of_mem_B hj₀B]
              exact hj₀_pos
            exact mul_pos hw_pos (hx₁_pos j₀)
        exact hsum_pos.ne' hwx₁
      let C : K := (y₁ ⟨j₀, hj₀B⟩)⁻¹ * ∑ j ∈ J, |w j|
      refine ⟨hJ_ne, j₀, hj₀B, C, ?_, fun x hx0 hx_eq ↦ ?_⟩
      · exact mul_nonneg (inv_pos.mpr hj₀_pos).le
          (Finset.sum_nonneg fun j _ ↦ abs_nonneg (w j))
      · have hwx : w ⬝ᵥ x = 0 := hwx_zero x hx_eq
        have hsplit :
            w ⬝ᵥ x = (∑ k ∈ B, w k * x k) + (∑ k ∈ J, w k * x k) := by
          have hdisj : Disjoint B J := disjoint_sdiff_self_left
          have hsub : ∀ k : n, k ∉ B ∪ J → w k * x k = 0 := fun k hk ↦ by
            have hkB : k ∉ B := fun h ↦ hk (Finset.mem_union_left J h)
            have hkJ : k ∉ J := fun h ↦ hk (Finset.mem_union_right B h)
            simp [w, hkB, hkJ]
          rw [dotProduct,
            ← Finset.sum_subset (Finset.subset_univ (B ∪ J)) (fun k _ hk ↦ hsub k hk),
            Finset.sum_union hdisj]
        have hj₀_term : w j₀ * x j₀ ≤ ∑ k ∈ B, w k * x k := by
          refine Finset.single_le_sum (f := fun k ↦ w k * x k) (fun k hkB ↦ ?_) hj₀B
          have hwk_nonneg : 0 ≤ w k := by
            rw [hw_of_mem_B hkB]
            exact hy₁0 ⟨k, hkB⟩
          exact mul_nonneg hwk_nonneg (hx0 k)
        have hj₀_w : w j₀ = y₁ ⟨j₀, hj₀B⟩ := hw_of_mem_B hj₀B
        have hJ_bound : - ∑ k ∈ J, w k * x k ≤ (∑ k ∈ J, |w k|) * J.sup' hJ_ne x := by
          rw [← Finset.sum_neg_distrib, Finset.sum_mul]
          refine Finset.sum_le_sum fun k hkJ ↦ ?_
          have h1 : -(w k * x k) ≤ |w k| * x k := by
            rw [← neg_mul]
            exact mul_le_mul_of_nonneg_right (neg_le_abs (w k)) (hx0 k)
          have h2 : |w k| * x k ≤ |w k| * J.sup' hJ_ne x :=
            mul_le_mul_of_nonneg_left (Finset.le_sup' x hkJ) (abs_nonneg (w k))
          exact h1.trans h2
        have hstep : y₁ ⟨j₀, hj₀B⟩ * x j₀ ≤ (∑ k ∈ J, |w k|) * J.sup' hJ_ne x := by
          have heqB : ∑ k ∈ B, w k * x k = - ∑ k ∈ J, w k * x k := by
            linarith [hwx, hsplit]
          calc
            y₁ ⟨j₀, hj₀B⟩ * x j₀ = w j₀ * x j₀ := by rw [hj₀_w]
            _ ≤ ∑ k ∈ B, w k * x k := hj₀_term
            _ = - ∑ k ∈ J, w k * x k := heqB
            _ ≤ (∑ k ∈ J, |w k|) * J.sup' hJ_ne x := hJ_bound
        have hmul := mul_le_mul_of_nonneg_left hstep (inv_pos.mpr hj₀_pos).le
        have hinv : (y₁ ⟨j₀, hj₀B⟩)⁻¹ * (y₁ ⟨j₀, hj₀B⟩ * x j₀) = x j₀ := by
          rw [← mul_assoc, inv_mul_cancel₀ hj₀_pos.ne', one_mul]
        calc
          x j₀ = (y₁ ⟨j₀, hj₀B⟩)⁻¹ * (y₁ ⟨j₀, hj₀B⟩ * x j₀) := hinv.symm
          _ ≤ (y₁ ⟨j₀, hj₀B⟩)⁻¹ * ((∑ k ∈ J, |w k|) * J.sup' hJ_ne x) := hmul
          _ = C * J.sup' hJ_ne x := by simp [C, mul_assoc]

/-- **Active-coordinate polyhedral separation lemma (uniform-constant form).**
Let `P = {x : EuclideanSpace ℝ n | (∀ j, 0 ≤ x j) ∧ M *ᵥ x.ofLp = c}` be a polyhedron in
standard form with a Slater point `x₁` (`∀ j, 0 < x₁ j` and `M *ᵥ x₁.ofLp = c`), and let
`x₀ : EuclideanSpace ℝ n` satisfy `M *ᵥ x₀.ofLp = c` (in particular, any `x₀ ∈ P`), with active
coordinate set `A := Finset.univ.filter fun j : n ↦ x₀ j = 0`. Then there exists a constant
`C ≥ 1` (depending only on `M`, `c`, and `x₀`) such that for every subset `J ⊆ A`, at least one
of the following holds:
1. `J.Nonempty` and there exists `j₀ ∈ A \ J` such that `x j₀ ≤ C * J.sup' hJ x` for every
   `x ∈ P`; or
2. there exists `p : EuclideanSpace ℝ n` with `M *ᵥ p.ofLp = 0`, `‖p‖ ≤ C`, `p j = 0` for
   `j ∈ J`, and `1 ≤ p j` and `p j ≤ C` for `j ∈ A \ J`. -/
theorem exists_polyhedral_active_separation {m n : Type*} [Finite m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (c : m → ℝ) (x₀ : EuclideanSpace ℝ n)
    (hx₀_eq : M *ᵥ x₀.ofLp = c)
    (hslater : ∃ x₁ : EuclideanSpace ℝ n, (∀ j, 0 < x₁ j) ∧ M *ᵥ x₁.ofLp = c) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ J : Finset n, J ⊆ (Finset.univ.filter fun j ↦ x₀ j = 0) →
      (∃ (hJ : J.Nonempty), ∃ j₀ ∈ (Finset.univ.filter fun j ↦ x₀ j = 0) \ J,
        ∀ x : EuclideanSpace ℝ n, (∀ j, 0 ≤ x j) → M *ᵥ x.ofLp = c →
          x j₀ ≤ C * J.sup' hJ x) ∨
      (∃ p : EuclideanSpace ℝ n, M *ᵥ p.ofLp = 0 ∧ ‖p‖ ≤ C ∧ (∀ j ∈ J, p j = 0) ∧
        ∀ j ∈ (Finset.univ.filter fun j ↦ x₀ j = 0) \ J, 1 ≤ p j ∧ p j ≤ C) := by
  classical
  let A : Finset n := Finset.univ.filter fun j ↦ x₀ j = 0
  have hslater' : ∃ x₁ : n → ℝ, (∀ j, 0 < x₁ j) ∧ M *ᵥ x₁ = c := by
    rcases hslater with ⟨x₁, hx₁_pos, hx₁_eq⟩
    exact ⟨x₁.ofLp, hx₁_pos, hx₁_eq⟩
  have hper (J : Finset n) (hJA : J ⊆ A) :
      ∃ CJ : ℝ, 1 ≤ CJ ∧
        ((∃ (hJ : J.Nonempty), ∃ j₀ ∈ A \ J,
          ∀ x : EuclideanSpace ℝ n, (∀ j, 0 ≤ x j) → M *ᵥ x.ofLp = c →
            x j₀ ≤ CJ * J.sup' hJ x) ∨
        (∃ p : EuclideanSpace ℝ n, M *ᵥ p.ofLp = 0 ∧ ‖p‖ ≤ CJ ∧ (∀ j ∈ J, p j = 0) ∧
          ∀ j ∈ A \ J, 1 ≤ p j ∧ p j ≤ CJ)) := by
    rcases exists_polyhedral_active_separation_of_subset M c x₀.ofLp
        hx₀_eq hslater' J hJA with
      ⟨hJ, j₀, hj₀, CJ, hCJ0, hbound⟩ | ⟨p, hMp, hpJ, hpB⟩
    · refine ⟨max 1 CJ, le_max_left 1 CJ, Or.inl ⟨hJ, j₀, hj₀, fun x hx0 hx_eq ↦ ?_⟩⟩
      have hsup_nonneg : 0 ≤ J.sup' hJ (fun j ↦ x j) := by
        obtain ⟨k, hkJ⟩ := hJ
        exact (hx0 k).trans (Finset.le_sup' (fun j ↦ x j) hkJ)
      have h1 : x.ofLp j₀ ≤ CJ * J.sup' hJ x.ofLp := hbound x.ofLp hx0 hx_eq
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right 1 CJ) hsup_nonneg)
    · let p' : EuclideanSpace ℝ n := WithLp.toLp 2 p
      have hp'_norm : ∀ j : n, p' j ≤ ‖p'‖ := fun j ↦ by
        have hsq : (p' j) ^ 2 ≤ ‖p'‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq]
          exact Finset.single_le_sum (fun k _ ↦ sq_nonneg (p' k)) (Finset.mem_univ j)
        exact le_of_sq_le_sq hsq (norm_nonneg p')
      refine ⟨max 1 ‖p'‖, le_max_left 1 ‖p'‖, Or.inr ⟨p', hMp, le_max_right 1 ‖p'‖, ?_, ?_⟩⟩
      · intro j hj
        exact hpJ j hj
      · intro j hj
        exact ⟨hpB j hj, (hp'_norm j).trans (le_max_right 1 ‖p'‖)⟩
  let subs : Finset (Finset n) := A.powerset
  choose CJ hCJ1 hCJ_spec using fun J : {J : Finset n // J ∈ subs} ↦
    hper J.1 (Finset.mem_powerset.mp J.2)
  let C : ℝ := 1 + ∑ J : {J : Finset n // J ∈ subs}, CJ J
  have hC1 : 1 ≤ C := by
    have hsum_nonneg : 0 ≤ ∑ J : {J : Finset n // J ∈ subs}, CJ J :=
      Finset.sum_nonneg fun J _ ↦ zero_le_one.trans (hCJ1 J)
    linarith
  have hCJ_le (J : {J : Finset n // J ∈ subs}) : CJ J ≤ C := by
    have hsingle : CJ J ≤ ∑ J' : {J' : Finset n // J' ∈ subs}, CJ J' :=
      Finset.single_le_sum (fun J' _ ↦ zero_le_one.trans (hCJ1 J')) (Finset.mem_univ J)
    linarith
  refine ⟨C, hC1, fun J hJA ↦ ?_⟩
  let J' : {J : Finset n // J ∈ subs} := ⟨J, Finset.mem_powerset.mpr hJA⟩
  rcases hCJ_spec J' with ⟨hJ, j₀, hj₀, hbound⟩ | ⟨p, hMp, hpnorm, hpJ, hpB⟩
  · left
    refine ⟨hJ, j₀, hj₀, fun x hx0 hx_eq ↦ ?_⟩
    have hsup_nonneg : 0 ≤ J.sup' hJ (fun j ↦ x j) := by
      obtain ⟨k, hkJ⟩ := hJ
      exact (hx0 k).trans (Finset.le_sup' (fun j ↦ x j) hkJ)
    exact (hbound x hx0 hx_eq).trans (mul_le_mul_of_nonneg_right (hCJ_le J') hsup_nonneg)
  · right
    refine ⟨p, hMp, hpnorm.trans (hCJ_le J'), hpJ, fun j hj ↦ ?_⟩
    exact ⟨(hpB j hj).1, (hpB j hj).2.trans (hCJ_le J')⟩

/-- **Nontrivial witness for active-coordinate polyhedral separation** on the polyhedron
`{(x₀, x₁, x₂) ≥ 0 : x₀ + x₁ + x₂ = 1, x₀ - 2 x₁ = 0}` at `x₀ = (0, 0, 1)` (with active
coordinates `{0, 1}`): `J = {0}` satisfies Case (1) (`x 1 ≤ 4 * x 0` for all feasible `x`),
while `J = ∅` satisfies Case (2) (`p = (2, 1, -3)`). -/
theorem exists_nontrivial_polyhedral_active_separation_witness :
    ∃ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ)
      (x₀ : EuclideanSpace ℝ (Fin n)),
      (∀ j, 0 ≤ x₀ j) ∧ M *ᵥ x₀.ofLp = c ∧
      (∃ x₁ : EuclideanSpace ℝ (Fin n), (∀ j, 0 < x₁ j) ∧ M *ᵥ x₁.ofLp = c) ∧
      ∃ C : ℝ, 1 ≤ C ∧
        (∃ J₁ ⊆ (Finset.univ.filter fun j ↦ x₀ j = 0),
          ∃ hJ₁ : J₁.Nonempty, ∃ j₀ ∈ (Finset.univ.filter fun j ↦ x₀ j = 0) \ J₁,
            ∀ x : EuclideanSpace ℝ (Fin n), (∀ j, 0 ≤ x j) → M *ᵥ x.ofLp = c →
              x j₀ ≤ C * J₁.sup' hJ₁ x) ∧
        (∃ J₂ ⊆ (Finset.univ.filter fun j ↦ x₀ j = 0),
          ∃ p : EuclideanSpace ℝ (Fin n), M *ᵥ p.ofLp = 0 ∧ ‖p‖ ≤ C ∧
            (∀ j ∈ J₂, p j = 0) ∧
            ∀ j ∈ (Finset.univ.filter fun j ↦ x₀ j = 0) \ J₂, 1 ≤ p j ∧ p j ≤ C) := by
  let M : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 1, 1], ![1, -2, 0]]
  let c : Fin 2 → ℝ := ![1, 0]
  let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
  let x₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2 / 5, 1 / 5, 2 / 5]
  have hx₀_nonneg : ∀ j, 0 ≤ x₀ j := fun j ↦ by
    fin_cases j <;> simp [x₀]
  have hx₀_eq : M *ᵥ x₀.ofLp = c := by
    ext i
    fin_cases i <;> simp [M, c, x₀, mulVec, dotProduct, Fin.sum_univ_three]
  have hx₁_pos : ∀ j, 0 < x₁ j := fun j ↦ by
    fin_cases j <;> norm_num [x₁]
  have hx₁_eq : M *ᵥ x₁.ofLp = c := by
    ext i
    fin_cases i <;> simp [M, c, x₁, mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  have hA : (Finset.univ.filter fun j : Fin 3 ↦ x₀ j = 0) = {0, 1} := by
    ext j
    fin_cases j <;> simp [x₀]
  let p : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 1, -3]
  have hp_norm_sq : ‖p‖ ^ 2 = 14 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [p, Fin.sum_univ_three]
    norm_num
  have hp_norm_le : ‖p‖ ≤ 4 := by
    have hsq : ‖p‖ ^ 2 ≤ (4 : ℝ) ^ 2 := by linarith [hp_norm_sq]
    exact le_of_sq_le_sq hsq (by norm_num)
  refine ⟨2, 3, M, c, x₀, hx₀_nonneg, hx₀_eq, ⟨x₁, hx₁_pos, hx₁_eq⟩, 4, by norm_num, ?_, ?_⟩
  · refine ⟨{0}, ?_, Finset.singleton_nonempty 0, 1, ?_, fun x hx0 hx_eq ↦ ?_⟩
    · rw [hA]
      decide
    · rw [hA]
      decide
    · have hrow1 : (M *ᵥ x.ofLp) 1 = c 1 := congrFun hx_eq 1
      simp only [M, c, mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
        Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_two, Fin.isValue] at hrow1
      have hsup : ({0} : Finset (Fin 3)).sup' (Finset.singleton_nonempty 0) (fun j ↦ x j) = x 0 :=
        Finset.sup'_singleton (f := fun j ↦ x j) (b := 0)
      rw [hsup]
      have hx_rel : x 0 - 2 * x 1 = 0 := by
        simpa [sub_eq_add_neg] using hrow1
      have hx0_nonneg' : 0 ≤ x 0 := hx0 0
      linarith [hx_rel, hx0_nonneg']
  · refine ⟨∅, Finset.empty_subset _, p, ?_, hp_norm_le,
        fun _ hj ↦ (Finset.notMem_empty _ hj).elim, fun j hj ↦ ?_⟩
    · ext i
      fin_cases i <;> simp [M, p, mulVec, dotProduct, Fin.sum_univ_three]; norm_num
    · rw [hA] at hj
      have hj' : j ∈ ({0, 1} : Finset (Fin 3)) := (Finset.mem_sdiff.mp hj).1
      fin_cases j
      · simp [p]
        norm_num
      · simp [p]
      · simp at hj'

/-- **Sharpness witness for the Slater hypothesis** in `exists_polyhedral_active_separation`:
without a Slater point, e.g. for `M = [[1, 1]]`, `c = ![0]`, `x₀ = (0, 0)` (`P = {(0, 0)}`),
every `x ∈ P` satisfies `x 1 ≤ 0 = C * x 0`, so Case (1) holds for `J = {0}` even though `J = ∅`
fails both Case (1) (`J = ∅` is not nonempty) and Case (2) (`M *ᵥ p = 0` forces `p 0 + p 1 = 0`,
contradicting `p 0 ≥ 1` and `p 1 ≥ 1`). Thus the Slater hypothesis is essential for Case (2)
to be reachable when `J = ∅`. -/
theorem exists_polyhedral_active_separation_slater_counterexample :
    ∃ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ)
      (x₀ : EuclideanSpace ℝ (Fin n)),
      (∀ j, 0 ≤ x₀ j) ∧ M *ᵥ x₀.ofLp = c ∧
      ¬ (∃ x₁ : EuclideanSpace ℝ (Fin n), (∀ j, 0 < x₁ j) ∧ M *ᵥ x₁.ofLp = c) ∧
      ∀ C : ℝ, ¬ ((∃ (hJ : (∅ : Finset (Fin n)).Nonempty),
          ∃ j₀ ∈ (Finset.univ.filter fun j ↦ x₀ j = 0) \ ∅,
            ∀ x : EuclideanSpace ℝ (Fin n), (∀ j, 0 ≤ x j) → M *ᵥ x.ofLp = c →
              x j₀ ≤ C * (∅ : Finset (Fin n)).sup' hJ x) ∨
        (∃ p : EuclideanSpace ℝ (Fin n), M *ᵥ p.ofLp = 0 ∧ ‖p‖ ≤ C ∧
          (∀ j ∈ (∅ : Finset (Fin n)), p j = 0) ∧
          ∀ j ∈ (Finset.univ.filter fun j ↦ x₀ j = 0) \ ∅, 1 ≤ p j ∧ p j ≤ C)) := by
  let M : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]
  let c : Fin 1 → ℝ := ![0]
  let x₀ : EuclideanSpace ℝ (Fin 2) := 0
  have hx₀_eq : M *ᵥ x₀.ofLp = c := by
    ext i
    fin_cases i
    simp [M, c, x₀, mulVec, dotProduct]
  refine ⟨1, 2, M, c, x₀, fun _ ↦ le_rfl, hx₀_eq, ?_, fun C h ↦ ?_⟩
  · rintro ⟨x₁, hx₁_pos, hx₁_eq⟩
    have h0 : (M *ᵥ x₁.ofLp) 0 = c 0 := congrFun hx₁_eq 0
    have hsum : x₁ 0 + x₁ 1 = 0 := by
      simpa [M, c, mulVec, dotProduct, Fin.sum_univ_two] using h0
    linarith [hx₁_pos 0, hx₁_pos 1, hsum]
  · rcases h with ⟨hJ, _⟩ | ⟨p, hMp, -, -, hpB⟩
    · exact Finset.not_nonempty_empty hJ
    · have h0 : (M *ᵥ p.ofLp) 0 = 0 := congrFun hMp 0
      have hsum : p 0 + p 1 = 0 := by
        simpa [M, mulVec, dotProduct, Fin.sum_univ_two] using h0
      have hmem0 : (0 : Fin 2) ∈ (Finset.univ.filter fun j : Fin 2 ↦ x₀ j = 0) \ ∅ := by
        simp [x₀]
      have hmem1 : (1 : Fin 2) ∈ (Finset.univ.filter fun j : Fin 2 ↦ x₀ j = 0) \ ∅ := by
        simp [x₀]
      linarith [(hpB 0 hmem0).1, (hpB 1 hmem1).1, hsum]

end PolyhedralActiveSeparation

end Matrix
