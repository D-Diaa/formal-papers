module

public import PaperLib.InformationTheory.Coding.BinaryHamming

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Symmetric Binary Outer-Product Decompositions

Every symmetric binary matrix $A \in \mathbb{F}_2^{k \times k}$ admits a decomposition as a sum of
distinct rank-one symmetric outer products $\sum_{v \in S} v v^T$ with $S \subseteq \mathbb{F}_2^k
\setminus \{0\}$, governed by the diagonal and parity of $k$:

1. **Upper bounds (`InformationTheory.Coding.exists_finset_vecMulVec_eq_of_transpose_eq_of_diag`,
   `InformationTheory.Coding.exists_finset_vecMulVec_eq_of_transpose_eq`)**: if $A^T = A$ has at
   least one nonzero diagonal entry then $A = \sum_{v \in S} v v^T$ for some $S$ with
   $\lvert S \rvert \le k$; in general, $\lvert S \rvert \le k + 1$ when $k$ is even and
   $\lvert S \rvert \le k$ when $k$ is odd.
2. **Sharpness lower bounds (`InformationTheory.Coding.card_ge_of_sum_vecMulVec_mul_self_eq_one`,
   `InformationTheory.Coding.exists_symm_involution_matrix_card_ge_add_one`)**: any invertible
   symmetric binary matrix ($A^2 = I_k$) requires $\lvert S \rvert \ge k$, and when $k \ge 2$ is
   even, the block-symplectic involution with zero diagonal requires $\lvert S \rvert \ge k + 1$.

## Main declarations

* `InformationTheory.Coding.exists_finset_vecMulVec_eq_of_transpose_eq_of_diag`: outer-product
  decomposition with $\lvert S \rvert \le k$ when $A$ has a nonzero diagonal entry.
* `InformationTheory.Coding.exists_finset_vecMulVec_eq_of_transpose_eq`: outer-product
  decomposition with $\lvert S \rvert \le k + 1$ ($k$ even) or $\lvert S \rvert \le k$ ($k$ odd).
* `InformationTheory.Coding.card_ge_of_sum_vecMulVec_mul_self_eq_one`: lower bound
  $k \le \lvert S \rvert$ whenever $A^2 = I_k$.
* `InformationTheory.Coding.exists_symm_involution_matrix_card_ge_add_one`: existence of a
  zero-diagonal symmetric involution for even $k \ge 1$ requiring $\lvert S \rvert \ge k + 1$.
* `InformationTheory.Coding.symmSwapFinTwo_outerProduct_sharp`: concrete $2 \times 2$ sharpness
  witness achieving $\lvert S \rvert = 3 = k + 1$.
-/

public section

open Finset Function Matrix Set
open scoped BigOperators

namespace InformationTheory.Coding

open TauCeti (NonzeroBitVec)

private lemma zmod_two_add_self (a : ZMod 2) : a + a = 0 := by revert a; decide

private lemma zmodTwo_ne_zero_eq_one {a : ZMod 2} (h : a ≠ 0) : a = 1 := by revert a; decide

private lemma zmodTwo_ne_one_eq_zero {a : ZMod 2} (h : a ≠ 1) : a = 0 := by revert a; decide

private lemma sum_sum_eq_sum_diag_of_symm {k : ℕ} (f : Fin k → Fin k → ZMod 2)
    (hf : ∀ i j, f i j = f j i) :
    ∑ i : Fin k, ∑ j : Fin k, f i j = ∑ i : Fin k, f i i := by
  classical
  have hsplit : ∀ i : Fin k, ∑ j : Fin k, f i j =
      f i i + ∑ j ∈ Finset.univ.filter (i < ·), f i j +
        ∑ j ∈ Finset.univ.filter (· < i), f i j := fun i ↦ by
    have h1 := (Finset.add_sum_erase Finset.univ (f i) (Finset.mem_univ i)).symm
    have hpart : Finset.univ.erase i =
        Finset.univ.filter (i < ·) ∪ Finset.univ.filter (· < i) := by
      ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_filter, true_and]; exact ne_iff_gt_or_lt
    have hdisj : Disjoint (Finset.univ.filter (i < ·)) (Finset.univ.filter (· < i)) :=
      Finset.disjoint_left.mpr fun j hij hji ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij hji; omega
    rw [h1, hpart, Finset.sum_union hdisj, add_assoc]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hswap : (∑ i : Fin k, ∑ j ∈ Finset.univ.filter (· < i), f i j) =
      ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (i < ·), f i j := by
    simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with h <;> simp [hf j i]
  rw [hswap, add_assoc, zmod_two_add_self, add_zero]

private lemma sum_symmDiff_zmod_two {α : Type*} [DecidableEq α] {M : Type*}
    [AddCommGroup M] (h2 : ∀ x : M, x + x = 0) (s t : Finset α) (f : α → M) :
    ∑ x ∈ symmDiff s t, f x = (∑ x ∈ s, f x) + (∑ x ∈ t, f x) := by
  have hs : ∑ x ∈ s, f x = (∑ x ∈ s \ t, f x) + ∑ x ∈ s ∩ t, f x := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter s t), Finset.sdiff_union_inter]
  have ht : ∑ x ∈ t, f x = (∑ x ∈ t \ s, f x) + ∑ x ∈ t ∩ s, f x := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter t s), Finset.sdiff_union_inter]
  rw [symmDiff_def, Finset.sum_union disjoint_sdiff_sdiff, hs, ht, Finset.inter_comm t s]
  have hcancel : (∑ x ∈ s ∩ t, f x) + (∑ x ∈ s ∩ t, f x) = 0 := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun x _ ↦ h2 (f x)
  calc
    (∑ x ∈ s \ t, f x) + ∑ x ∈ t \ s, f x
        = (∑ x ∈ s \ t, f x) + (∑ x ∈ t \ s, f x) + 0 := (add_zero _).symm
    _ = (∑ x ∈ s \ t, f x) + (∑ x ∈ t \ s, f x) +
          ((∑ x ∈ s ∩ t, f x) + ∑ x ∈ s ∩ t, f x) := by rw [hcancel]
    _ = ((∑ x ∈ s \ t, f x) + ∑ x ∈ s ∩ t, f x) +
          ((∑ x ∈ t \ s, f x) + ∑ x ∈ s ∩ t, f x) := by abel

private def liftBitVec {k : ℕ} (i₀ : Fin (k + 1)) (c : Fin k → ZMod 2)
    (w : Fin k → ZMod 2) : Fin (k + 1) → ZMod 2 :=
  Fin.insertNth i₀ (∑ r : Fin k, c r * w r) w

private def liftNonzeroBitVec {k : ℕ} (i₀ : Fin (k + 1)) (c : Fin k → ZMod 2)
    (w : NonzeroBitVec k) : NonzeroBitVec (k + 1) :=
  ⟨liftBitVec i₀ c w.1, fun h0 ↦ w.2 (funext fun r ↦ by
    have h := congrFun h0 (i₀.succAbove r)
    simpa [liftBitVec] using h)⟩

private lemma liftNonzeroBitVec_injective {k : ℕ} (i₀ : Fin (k + 1)) (c : Fin k → ZMod 2) :
    Function.Injective (liftNonzeroBitVec i₀ c) := by
  intro u v huv
  exact NonzeroBitVec.ext (funext fun r ↦ by
    have h := congrFun (congrArg Subtype.val huv) (i₀.succAbove r)
    simpa [liftNonzeroBitVec, liftBitVec] using h)

private lemma exists_finset_vecMulVec_of_lift {k : ℕ}
    {A : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod 2)} (i₀ : Fin (k + 1)) (c : Fin k → ZMod 2)
    {B : Matrix (Fin k) (Fin k) (ZMod 2)}
    (hBB : ∀ r s : Fin k, B r s = A (i₀.succAbove r) (i₀.succAbove s))
    (hrow : ∀ s : Fin k, A i₀ (i₀.succAbove s) = ∑ r : Fin k, c r * B r s)
    (hcol : ∀ r : Fin k, A (i₀.succAbove r) i₀ = ∑ s : Fin k, B r s * c s)
    (hdiag : A i₀ i₀ = ∑ r : Fin k, ∑ s : Fin k, c r * B r s * c s)
    {S : Finset (NonzeroBitVec k)} (hS : ∑ w ∈ S, Matrix.vecMulVec w.1 w.1 = B) :
    ∃ S' : Finset (NonzeroBitVec (k + 1)),
      ∑ v ∈ S', Matrix.vecMulVec v.1 v.1 = A ∧ S'.card = S.card ∧
        ∀ v ∈ S', v.1 i₀ = ∑ r : Fin k, c r * v.1 (i₀.succAbove r) := by
  let emb : NonzeroBitVec k ↪ NonzeroBitVec (k + 1) :=
    ⟨liftNonzeroBitVec i₀ c, liftNonzeroBitVec_injective i₀ c⟩
  refine ⟨S.map emb, ?_, Finset.card_map emb, ?_⟩
  · ext a b
    have hB_entry : ∀ r s : Fin k, (∑ w ∈ S, w.1 r * w.1 s) = B r s := fun r s ↦ by
      simpa [Matrix.sum_apply, Matrix.vecMulVec_apply] using congrFun (congrFun hS r) s
    rw [Finset.sum_map]
    simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, emb, Function.Embedding.coeFn_mk,
      liftNonzeroBitVec, liftBitVec]
    revert a b
    rw [Fin.forall_iff_succAbove i₀]
    refine ⟨?_, fun r ↦ ?_⟩
    · rw [Fin.forall_iff_succAbove i₀]
      refine ⟨?_, fun s ↦ ?_⟩
      · simp only [Fin.insertNth_apply_same]
        rw [hdiag]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [← hB_entry r s, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun w _ ↦ by ring
      · simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
        rw [hrow s]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← hB_entry r s, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ ↦ by ring
    · rw [Fin.forall_iff_succAbove i₀]
      refine ⟨?_, fun s ↦ ?_⟩
      · simp only [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
        rw [hcol r]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [← hB_entry r s, Finset.sum_mul]
        refine Finset.sum_congr rfl fun w _ ↦ by ring
      · simp only [Fin.insertNth_apply_succAbove]
        rw [← hBB r s]
        exact hB_entry r s
  · rintro v hv
    rw [Finset.mem_map] at hv
    rcases hv with ⟨w, _, rfl⟩
    simp [emb, liftNonzeroBitVec, liftBitVec]

private def symmDecompBound (k : ℕ) (A : Matrix (Fin k) (Fin k) (ZMod 2)) : ℕ :=
  if (∃ i, A i i = 1) then k else if Even k then k + 1 else k

private lemma exists_finset_vecMulVec_of_pivot {k : ℕ}
    {A : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod 2)} (hA : Aᵀ = A)
    {i₀ j₀ : Fin (k + 1)} (hi0 : A i₀ i₀ = 1) (hj0 : A j₀ j₀ ≠ A i₀ j₀)
    (ih : ∀ B : Matrix (Fin k) (Fin k) (ZMod 2), Bᵀ = B →
      ∃ S : Finset (NonzeroBitVec k),
        ∑ v ∈ S, Matrix.vecMulVec v.1 v.1 = B ∧ S.card ≤ symmDecompBound k B) :
    ∃ S : Finset (NonzeroBitVec (k + 1)),
      ∑ v ∈ S, Matrix.vecMulVec v.1 v.1 = A ∧ S.card ≤ k + 1 := by
  have hne : j₀ ≠ i₀ := fun h ↦ by subst h; exact hj0 rfl
  rcases Fin.eq_self_or_eq_succAbove i₀ j₀ with h | ⟨r₀, rfl⟩
  · exact absurd h hne
  · let v : NonzeroBitVec (k + 1) := ⟨fun j ↦ A i₀ j, fun h0 ↦ by
      have h := congrFun h0 i₀; simp [hi0] at h⟩
    let B : Matrix (Fin k) (Fin k) (ZMod 2) :=
      Matrix.of fun r s ↦ A (i₀.succAbove r) (i₀.succAbove s) +
        A i₀ (i₀.succAbove r) * A i₀ (i₀.succAbove s)
    have hB : Bᵀ = B := by
      ext r s; simp only [B, Matrix.transpose_apply, Matrix.of_apply,
        mul_comm (A i₀ (i₀.succAbove s))]
      rw [← Matrix.transpose_apply A (i₀.succAbove r) (i₀.succAbove s), hA]
    have hdiagB : B r₀ r₀ = 1 := by
      simp only [B, Matrix.of_apply]
      generalize A (i₀.succAbove r₀) (i₀.succAbove r₀) = a at hj0 ⊢
      generalize A i₀ (i₀.succAbove r₀) = b at hj0 ⊢
      revert a b; decide
    obtain ⟨S', hS'_sum, hS'_card⟩ := ih B hB
    simp only [symmDecompBound, show ∃ r, B r r = 1 from ⟨r₀, hdiagB⟩, ↓reduceIte] at hS'_card
    obtain ⟨S, hS_sum, hS_card, hS_zero⟩ :=
      exists_finset_vecMulVec_of_lift i₀ 0 (A := A + Matrix.vecMulVec v.1 v.1) (B := B)
        (fun r s ↦ by simp [B, Matrix.add_apply, Matrix.vecMulVec_apply, v])
        (fun s ↦ by
          simp only [Matrix.add_apply, Matrix.vecMulVec_apply, v, hi0, one_mul, Pi.zero_apply,
            zero_mul, Finset.sum_const_zero]
          exact zmod_two_add_self _)
        (fun r ↦ by
          have hsymm : A (i₀.succAbove r) i₀ = A i₀ (i₀.succAbove r) := by
            rw [← Matrix.transpose_apply A i₀ (i₀.succAbove r), hA]
          simp only [Matrix.add_apply, Matrix.vecMulVec_apply, v, hi0, mul_one, Pi.zero_apply,
            mul_zero, Finset.sum_const_zero, hsymm]
          exact zmod_two_add_self _)
        (by
          simp only [Matrix.add_apply, Matrix.vecMulVec_apply, v, hi0, one_mul, Pi.zero_apply,
            zero_mul, Finset.sum_const_zero]
          exact zmod_two_add_self 1)
        hS'_sum
    have hv_not : v ∉ S := fun hv ↦ by
      have h0 := hS_zero v hv
      simp [v, hi0] at h0
    refine ⟨insert v S, ?_, ?_⟩
    · rw [Finset.sum_insert hv_not, hS_sum]
      ext a b
      simp only [Matrix.add_apply, Matrix.vecMulVec_apply]
      rw [add_comm (A a b), ← add_assoc, zmod_two_add_self, zero_add]
    · rw [Finset.card_insert_of_notMem hv_not, hS_card]; omega

private lemma exists_finset_vecMulVec_of_diag {k : ℕ}
    {A : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod 2)} (hA : Aᵀ = A)
    {i₀ : Fin (k + 1)} (hi0 : A i₀ i₀ = 1)
    (ih : ∀ B : Matrix (Fin k) (Fin k) (ZMod 2), Bᵀ = B →
      ∃ S : Finset (NonzeroBitVec k),
        ∑ v ∈ S, Matrix.vecMulVec v.1 v.1 = B ∧ S.card ≤ symmDecompBound k B) :
    ∃ S : Finset (NonzeroBitVec (k + 1)),
      ∑ v ∈ S, Matrix.vecMulVec v.1 v.1 = A ∧ S.card ≤ k + 1 := by
  by_cases hdiff : ∃ j : Fin (k + 1), A j j ≠ A i₀ j
  · obtain ⟨j₀, hj₀⟩ := hdiff
    exact exists_finset_vecMulVec_of_pivot hA hi0 hj₀ ih
  · push Not at hdiff
    by_cases hex1 : ∃ j₁ : Fin (k + 1), j₁ ≠ i₀ ∧ A i₀ j₁ = 1
    · obtain ⟨j₁, hj₁_ne, hj₁⟩ := hex1
      have hj₁_diag : A j₁ j₁ = 1 := (hdiff j₁).trans hj₁
      by_cases hrow_eq : ∀ m : Fin (k + 1), A i₀ m = A j₁ m
      · rcases Fin.eq_self_or_eq_succAbove i₀ j₁ with h | ⟨r₁, rfl⟩
        · exact absurd h hj₁_ne
        · let B : Matrix (Fin k) (Fin k) (ZMod 2) :=
            Matrix.of fun r s ↦ A (i₀.succAbove r) (i₀.succAbove s)
          have hB : Bᵀ = B := by
            ext r s; simp only [B, Matrix.transpose_apply, Matrix.of_apply]
            rw [← Matrix.transpose_apply A (i₀.succAbove r) (i₀.succAbove s), hA]
          obtain ⟨S', hS'_sum, hS'_card⟩ := ih B hB
          simp only [symmDecompBound,
            show ∃ r, B r r = 1 from ⟨r₁, hj₁_diag⟩, ↓reduceIte] at hS'_card
          obtain ⟨S, hS_sum, hS_card, _⟩ :=
            exists_finset_vecMulVec_of_lift i₀ (Pi.single r₁ 1) (A := A) (B := B)
              (fun r s ↦ rfl)
              (fun s ↦ by
                rw [Fintype.sum_eq_single r₁ (fun r hr ↦ by simp [hr])]
                simp [B, hrow_eq (i₀.succAbove s)])
              (fun r ↦ by
                rw [Fintype.sum_eq_single r₁ (fun s hs ↦ by simp [hs])]
                simp only [B, Matrix.of_apply, Pi.single_eq_same, mul_one]
                have hsym1 : A (i₀.succAbove r) i₀ = A i₀ (i₀.succAbove r) := by
                  rw [← Matrix.transpose_apply A i₀ (i₀.succAbove r), hA]
                have hsym2 : A (i₀.succAbove r) (i₀.succAbove r₁) =
                    A (i₀.succAbove r₁) (i₀.succAbove r) := by
                  rw [← Matrix.transpose_apply A (i₀.succAbove r₁) (i₀.succAbove r), hA]
                rw [hsym1, hsym2, hrow_eq (i₀.succAbove r)])
              (by
                rw [Fintype.sum_eq_single r₁ (fun r hr ↦ by simp [hr])]
                rw [Fintype.sum_eq_single r₁ (fun s hs ↦ by simp [hs])]
                simp [B, hi0, hj₁_diag])
              hS'_sum
          exact ⟨S, hS_sum, by omega⟩
      · push Not at hrow_eq
        obtain ⟨r₀, hr₀⟩ := hrow_eq
        have hr₀_diag : A r₀ r₀ ≠ A j₁ r₀ := by rw [hdiff r₀]; exact hr₀
        exact exists_finset_vecMulVec_of_pivot hA hj₁_diag hr₀_diag ih
    · push Not at hex1
      have h0j : ∀ j : Fin (k + 1), j ≠ i₀ → A i₀ j = 0 :=
        fun j hj ↦ zmodTwo_ne_one_eq_zero (hex1 j hj)
      have hdiag0 : ∀ j : Fin (k + 1), j ≠ i₀ → A j j = 0 :=
        fun j hj ↦ (hdiff j).trans (h0j j hj)
      by_cases hex_off : ∃ r s : Fin (k + 1), r ≠ i₀ ∧ s ≠ i₀ ∧ A r s = 1
      · obtain ⟨r, s, hr_ne, hs_ne, hrs⟩ := hex_off
        have hrs_ne : r ≠ s := fun h ↦ by subst h; simp [hdiag0 r hr_ne] at hrs
        let w : NonzeroBitVec (k + 1) :=
          ⟨fun j ↦ if j = i₀ then 1 else A r j, fun h0 ↦ by
            have h := congrFun h0 i₀; simp at h⟩
        let C : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod 2) :=
          A + Matrix.vecMulVec w.1 w.1
        have hC : Cᵀ = C := by
          ext a b; simp only [C, Matrix.transpose_apply, Matrix.add_apply, Matrix.vecMulVec_apply,
            mul_comm (w.1 b)]
          rw [← Matrix.transpose_apply A a b, hA]
        have hCrow : ∀ m : Fin (k + 1), C i₀ m = C r m := fun m ↦ by
          simp only [C, Matrix.add_apply, Matrix.vecMulVec_apply, w, ↓reduceIte, one_mul,
            hr_ne, hdiag0 r hr_ne, zero_mul, add_zero]
          rcases eq_or_ne i₀ m with rfl | hm
          · have hri0 : A r i₀ = 0 := by
              rw [← Matrix.transpose_apply A i₀ r, hA]; exact h0j r hr_ne
            simp only [hi0, hri0, ↓reduceIte]
            exact zmod_two_add_self 1
          · simp [hm.symm, h0j m hm.symm]
        have hCss : C s s = 1 := by
          simp only [C, Matrix.add_apply, Matrix.vecMulVec_apply, w, hs_ne, ↓reduceIte,
            hdiag0 s hs_ne, hrs, zero_add, mul_one]
        rcases Fin.eq_self_or_eq_succAbove i₀ r with h | ⟨r₁, rfl⟩
        · exact absurd h hr_ne
        · rcases Fin.eq_self_or_eq_succAbove i₀ s with h | ⟨s₁, rfl⟩
          · exact absurd h hs_ne
          · let B : Matrix (Fin k) (Fin k) (ZMod 2) :=
              Matrix.of fun a b ↦ C (i₀.succAbove a) (i₀.succAbove b)
            have hB : Bᵀ = B := by
              ext a b; simp only [B, Matrix.transpose_apply, Matrix.of_apply]
              rw [← Matrix.transpose_apply C (i₀.succAbove a) (i₀.succAbove b), hC]
            obtain ⟨S', hS'_sum, hS'_card⟩ := ih B hB
            simp only [symmDecompBound, show ∃ s, B s s = 1 from ⟨s₁, hCss⟩, ↓reduceIte] at hS'_card
            obtain ⟨S, hS_sum, hS_card, hS_prop⟩ :=
              exists_finset_vecMulVec_of_lift i₀ (Pi.single r₁ 1) (A := C) (B := B)
                (fun a b ↦ rfl)
                (fun b ↦ by
                  rw [Fintype.sum_eq_single r₁ (fun a ha ↦ by simp [ha])]
                  simp [B, hCrow (i₀.succAbove b)])
                (fun a ↦ by
                  rw [Fintype.sum_eq_single r₁ (fun b hb ↦ by simp [hb])]
                  simp only [B, Matrix.of_apply, Pi.single_eq_same, mul_one]
                  have hsym1 : C (i₀.succAbove a) i₀ = C i₀ (i₀.succAbove a) := by
                    rw [← Matrix.transpose_apply C i₀ (i₀.succAbove a), hC]
                  have hsym2 : C (i₀.succAbove a) (i₀.succAbove r₁) =
                      C (i₀.succAbove r₁) (i₀.succAbove a) := by
                    rw [← Matrix.transpose_apply C (i₀.succAbove r₁) (i₀.succAbove a), hC]
                  rw [hsym1, hsym2, hCrow (i₀.succAbove a)])
                (by
                  rw [Fintype.sum_eq_single r₁ (fun a ha ↦ by simp [ha])]
                  rw [Fintype.sum_eq_single r₁ (fun b hb ↦ by simp [hb])]
                  simp only [B, Matrix.of_apply, Pi.single_eq_same, mul_one]
                  have h1 : C i₀ (i₀.succAbove r₁) = C (i₀.succAbove r₁) (i₀.succAbove r₁) :=
                    hCrow (i₀.succAbove r₁)
                  have h2 : C (i₀.succAbove r₁) i₀ = C i₀ (i₀.succAbove r₁) := by
                    rw [← Matrix.transpose_apply C (i₀.succAbove r₁) i₀, hC]
                  rw [hCrow i₀, h2, h1, one_mul])
                hS'_sum
            have hw_not : w ∉ S := fun hw ↦ by
              have hp := hS_prop w hw
              rw [Fintype.sum_eq_single r₁ (fun a ha ↦ by simp [ha])] at hp
              simp [w, hr_ne, hdiag0 _ hr_ne] at hp
            refine ⟨insert w S, ?_, ?_⟩
            · rw [Finset.sum_insert hw_not, hS_sum]
              ext a b; simp only [C, Matrix.add_apply, Matrix.vecMulVec_apply]
              rw [add_comm (A a b), ← add_assoc, zmod_two_add_self, zero_add]
            · rw [Finset.card_insert_of_notMem hw_not, hS_card]; omega
      · push Not at hex_off
        have h0rs : ∀ r s : Fin (k + 1), r ≠ i₀ → s ≠ i₀ → A r s = 0 :=
          fun r s hr hs ↦ zmodTwo_ne_one_eq_zero (hex_off r s hr hs)
        let e₀ : NonzeroBitVec (k + 1) :=
          ⟨Pi.single i₀ 1, fun h ↦ by simpa using congrFun h i₀⟩
        refine ⟨{e₀}, ?_, by simp⟩
        rw [Finset.sum_singleton]; ext a b
        simp only [Matrix.vecMulVec_apply, e₀, Pi.single_apply]
        rcases eq_or_ne i₀ a with rfl | ha <;> rcases eq_or_ne i₀ b with rfl | hb
        · simp [hi0]
        · simp [hb.symm, h0j b hb.symm]
        · have hcol0 : A a i₀ = 0 := by
            rw [← Matrix.transpose_apply A i₀ a, hA]; exact h0j a ha.symm
          simp [ha.symm, hcol0]
        · simp [ha.symm, hb.symm, h0rs a b ha.symm hb.symm]

private lemma exists_ne_zero_mulVec_eq_zero_of_odd :
    ∀ k : ℕ, Odd k → ∀ A : Matrix (Fin k) (Fin k) (ZMod 2),
      Aᵀ = A → (∀ i, A i i = 0) → ∃ w : Fin k → ZMod 2, w ≠ 0 ∧ A *ᵥ w = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hkodd A hA hdiag
    rcases hkodd with ⟨m, rfl⟩
    rcases m with _ | m
    · let i0 : Fin (2 * 0 + 1) := ⟨0, by decide⟩
      refine ⟨Pi.single i0 1, fun h0 ↦ by simpa using congrFun h0 i0, ?_⟩
      ext i; have hi : i = i0 := Fin.ext (by omega)
      subst hi
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      rw [Fintype.sum_eq_single i0 (fun j hj ↦ absurd (Fin.ext (by omega)) hj),
        Pi.single_eq_same, mul_one]
      exact hdiag i0
    · let i0 : Fin (2 * (m + 1) + 1) := ⟨0, by omega⟩
      by_cases hrow0 : ∀ j, A i0 j = 0
      · refine ⟨Pi.single i0 1, fun h0 ↦ by simpa using congrFun h0 i0, ?_⟩
        ext i; simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply]
        rw [← Matrix.transpose_apply A i0 i, hA]; exact hrow0 i
      · push Not at hrow0
        obtain ⟨j₁, hj₁_ne⟩ := hrow0
        have hj₁ : A i0 j₁ = 1 := zmodTwo_ne_zero_eq_one hj₁_ne
        have hj₁_ne_i0 : j₁ ≠ i0 := fun h ↦ by subst h; simp [hdiag i0] at hj₁
        rcases Fin.eq_self_or_eq_succAbove i0 j₁ with h | ⟨r₁, rfl⟩
        · exact absurd h hj₁_ne_i0
        · let B : Matrix (Fin (2 * (m + 1) + 1)) (Fin (2 * (m + 1) + 1)) (ZMod 2) :=
            Matrix.of fun r s ↦ A r s + A r (i0.succAbove r₁) * A i0 s +
              A r i0 * A (i0.succAbove r₁) s
          have hB_symm : Bᵀ = B := by
            ext r s; simp only [B, Matrix.transpose_apply, Matrix.of_apply]
            have h1 : A s r = A r s := by rw [← Matrix.transpose_apply A r s, hA]
            have h2 : A s (i0.succAbove r₁) = A (i0.succAbove r₁) s := by
              rw [← Matrix.transpose_apply A (i0.succAbove r₁) s, hA]
            have h3 : A i0 r = A r i0 := by rw [← Matrix.transpose_apply A r i0, hA]
            have h4 : A i0 s = A s i0 := by rw [← Matrix.transpose_apply A s i0, hA]
            have h5 : A (i0.succAbove r₁) r = A r (i0.succAbove r₁) := by
              rw [← Matrix.transpose_apply A r (i0.succAbove r₁), hA]
            rw [h1, h2, h3, h4, h5]; ring
          have hB_diag : ∀ r, B r r = 0 := fun r ↦ by
            have h1 : A r (i0.succAbove r₁) * A i0 r = A r i0 * A (i0.succAbove r₁) r := by
              rw [← Matrix.transpose_apply A r i0, ← Matrix.transpose_apply A (i0.succAbove r₁) r,
                hA, mul_comm]
            simp only [B, Matrix.of_apply, hdiag r, zero_add, h1]
            exact zmod_two_add_self _
          have hB_i0 : ∀ s, B i0 s = 0 := fun s ↦ by
            simp only [B, Matrix.of_apply, hj₁, one_mul, hdiag i0, zero_mul, add_zero]
            exact zmod_two_add_self _
          have hB_j1 : ∀ s, B (i0.succAbove r₁) s = 0 := fun s ↦ by
            have hj₁' : A (i0.succAbove r₁) i0 = 1 := by
              rw [← Matrix.transpose_apply A i0 (i0.succAbove r₁), hA]; exact hj₁
            simp only [B, Matrix.of_apply, hdiag (i0.succAbove r₁), zero_mul, add_zero, hj₁',
              one_mul]
            exact zmod_two_add_self _
          let B' : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) (ZMod 2) :=
            Matrix.of fun a b ↦
              B (i0.succAbove (r₁.succAbove a)) (i0.succAbove (r₁.succAbove b))
          have hB' : B'ᵀ = B' := by
            ext a b; simp only [B', Matrix.transpose_apply, Matrix.of_apply]
            rw [← Matrix.transpose_apply B _ _, hB_symm]
          obtain ⟨w', hw', hB'w'⟩ := ih (2 * m + 1) (by omega) ⟨m, rfl⟩ B' hB' (fun a ↦ hB_diag _)
          let u₁ : Fin (2 * (m + 1)) → ZMod 2 := Fin.insertNth r₁ 0 w'
          let u : Fin (2 * (m + 1) + 1) → ZMod 2 := Fin.insertNth i0 0 u₁
          have hBu : B *ᵥ u = 0 := by
            ext r; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succAbove _ i0]
            simp only [u, Fin.insertNth_apply_same, mul_zero, zero_add, Pi.zero_apply]
            have hsum := Fin.sum_univ_succAbove (n := 2 * m + 1)
              (fun x : Fin (2 * m + 2) ↦ B r (i0.succAbove x) * u₁ x) r₁
            change ∑ x : Fin (2 * m + 2), B r (i0.succAbove x) * u₁ x = 0
            rw [hsum]
            simp only [u₁, Fin.insertNth_apply_same, mul_zero, zero_add]
            rcases Fin.eq_self_or_eq_succAbove i0 r with rfl | ⟨r', rfl⟩
            · simp [hB_i0]
            · rcases Fin.eq_self_or_eq_succAbove r₁ r' with rfl | ⟨a, rfl⟩
              · simp [hB_j1]
              · have ha := congrFun hB'w' a
                simpa [B', Matrix.mulVec, dotProduct, u, u₁] using ha
          let j₁v := i0.succAbove r₁
          let w : Fin (2 * (m + 1) + 1) → ZMod 2 :=
            fun r ↦ u r + (A *ᵥ u) j₁v * (if r = i0 then 1 else 0) +
              (A *ᵥ u) i0 * (if r = j₁v then 1 else 0)
          have hw_ne : w ≠ 0 := fun h0 ↦ hw' (funext fun a ↦ by
            have hne1 : i0.succAbove (r₁.succAbove a) ≠ i0 := Fin.succAbove_ne i0 _
            have hne2 : i0.succAbove (r₁.succAbove a) ≠ j₁v := fun h ↦
              Fin.succAbove_ne r₁ a (Fin.succAbove_right_injective h)
            have ha := congrFun h0 (i0.succAbove (r₁.succAbove a))
            simpa [w, u, u₁, hne1, hne2] using ha)
          refine ⟨w, hw_ne, ?_⟩
          ext r; have hBr := congrFun hBu r
          simp only [Matrix.mulVec, dotProduct, B, Matrix.of_apply, Pi.zero_apply] at hBr
          have hAu_eq : (A *ᵥ u) r =
              A r j₁v * (A *ᵥ u) i0 + A r i0 * (A *ᵥ u) j₁v := by
            have hsum : (∑ s, (A r s + A r j₁v * A i0 s + A r i0 * A j₁v s) * u s) =
                (A *ᵥ u) r + A r j₁v * (A *ᵥ u) i0 + A r i0 * (A *ᵥ u) j₁v := by
              simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]; rfl
            rw [hsum] at hBr
            generalize (A *ᵥ u) r = x at hBr ⊢
            generalize A r j₁v * (A *ᵥ u) i0 = y at hBr ⊢
            generalize A r i0 * (A *ᵥ u) j₁v = z at hBr ⊢
            revert x y z; decide
          have hAu_r : ∑ x, A r x * u x = (A *ᵥ u) r := rfl
          have hAu_i0 : ∑ x, A i0 x * u x = (A *ᵥ u) i0 := rfl
          have hAu_j1 : ∑ x, A j₁v x * u x = (A *ᵥ u) j₁v := rfl
          simp only [Matrix.mulVec, dotProduct, w, mul_add, Finset.sum_add_distrib,
            mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
            Pi.zero_apply]
          rw [hAu_r, hAu_i0, hAu_j1, hAu_eq]
          generalize A r j₁v * (A *ᵥ u) i0 = a
          generalize A r i0 * (A *ᵥ u) j₁v = b
          revert a b; decide

private lemma exists_finset_vecMulVec_aux :
    ∀ k : ℕ, ∀ A : Matrix (Fin k) (Fin k) (ZMod 2), Aᵀ = A →
      ∃ S : Finset (NonzeroBitVec k),
        ∑ v ∈ S, Matrix.vecMulVec v.1 v.1 = A ∧ S.card ≤ symmDecompBound k A := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | m
    · intro A _; refine ⟨∅, ?_, by simp⟩; ext i; exact i.elim0
    · have ih_m := ih m (Nat.lt_succ_self m)
      intro A hA
      by_cases hdiag : ∃ i, A i i = 1
      · obtain ⟨i₀, hi₀⟩ := hdiag
        obtain ⟨S, hS_sum, hS_card⟩ := exists_finset_vecMulVec_of_diag hA hi₀ ih_m
        exact ⟨S, hS_sum,
          by simpa [symmDecompBound, show ∃ i, A i i = 1 from ⟨i₀, hi₀⟩] using hS_card⟩
      · have hdiag0 : ∀ i, A i i = 0 := fun i ↦ by
          by_contra hne; apply hdiag; exact ⟨i, zmodTwo_ne_zero_eq_one hne⟩
        by_cases heven : Even (m + 1)
        · let e₀ : NonzeroBitVec (m + 1) :=
            ⟨Pi.single 0 1, fun h ↦ by simpa using congrFun h 0⟩
          let A₁ := A + Matrix.vecMulVec e₀.1 e₀.1
          have hA₁ : A₁ᵀ = A₁ := by
            ext i j; simp only [A₁, Matrix.transpose_apply, Matrix.add_apply,
              Matrix.vecMulVec_apply, mul_comm (e₀.1 j)]
            rw [← Matrix.transpose_apply A i j, hA]
          have h00 : A₁ 0 0 = 1 := by
            simp only [A₁, Matrix.add_apply, Matrix.vecMulVec_apply, e₀, Pi.single_eq_same, mul_one,
              hdiag0 0, zero_add]
          obtain ⟨S₁, hS₁_sum, hS₁_card⟩ := exists_finset_vecMulVec_of_diag hA₁ h00 ih_m
          refine ⟨symmDiff S₁ {e₀}, ?_, ?_⟩
          · rw [sum_symmDiff_zmod_two (fun M ↦ by
                ext i j; simp only [Matrix.add_apply]; exact zmod_two_add_self (M i j)),
              hS₁_sum, Finset.sum_singleton]
            ext i j; simp only [A₁, Matrix.add_apply, Matrix.vecMulVec_apply]
            rw [add_assoc, zmod_two_add_self, add_zero]
          · have hle : (symmDiff S₁ {e₀}).card ≤ S₁.card + ({e₀} : Finset _).card := by
              rw [symmDiff_def]
              exact (Finset.card_union_le _ _).trans (add_le_add
                (Finset.card_le_card Finset.sdiff_subset) (Finset.card_le_card Finset.sdiff_subset))
            simp only [Finset.card_singleton] at hle
            simp only [symmDecompBound, hdiag, heven, ↓reduceIte]; omega
        · obtain ⟨w, hw, hAw⟩ := exists_ne_zero_mulVec_eq_zero_of_odd (m + 1)
            (Nat.not_even_iff_odd.mp heven) A hA hdiag0
          have hexw : ∃ i₀ : Fin (m + 1), w i₀ = 1 := by
            by_contra hall; push Not at hall; apply hw; ext i
            exact zmodTwo_ne_one_eq_zero (hall i)
          obtain ⟨i₀, hi₀⟩ := hexw
          let B : Matrix (Fin m) (Fin m) (ZMod 2) :=
            Matrix.of fun r s ↦ A (i₀.succAbove r) (i₀.succAbove s)
          have hB : Bᵀ = B := by
            ext r s; simp only [B, Matrix.transpose_apply, Matrix.of_apply]
            rw [← Matrix.transpose_apply A (i₀.succAbove r) (i₀.succAbove s), hA]
          have hdiagB : ¬ (∃ r : Fin m, B r r = 1) :=
            fun ⟨r, hr⟩ ↦ hdiag ⟨i₀.succAbove r, hr⟩
          have hevenm : Even m := by_contra fun h ↦ heven (Nat.even_add_one.mpr h)
          obtain ⟨S', hS'_sum, hS'_card⟩ := ih_m B hB
          simp only [symmDecompBound, hdiagB, hevenm, ↓reduceIte] at hS'_card
          let c : Fin m → ZMod 2 := fun r ↦ w (i₀.succAbove r)
          have hrow : ∀ s : Fin m, A i₀ (i₀.succAbove s) = ∑ r : Fin m, c r * B r s := fun s ↦ by
            have hs := congrFun hAw (i₀.succAbove s)
            rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succAbove _ i₀] at hs
            simp only [hi₀, Pi.zero_apply] at hs
            have hcomm : (∑ r : Fin m, A (i₀.succAbove s) (i₀.succAbove r) * c r) =
                ∑ r : Fin m, c r * B r s := Finset.sum_congr rfl fun r _ ↦ by
              simp only [B, Matrix.of_apply, c, mul_comm]
              rw [← Matrix.transpose_apply A (i₀.succAbove r) (i₀.succAbove s), hA]
            rw [hcomm] at hs
            have hx : A i₀ (i₀.succAbove s) = A (i₀.succAbove s) i₀ := by
              rw [← Matrix.transpose_apply A (i₀.succAbove s) i₀, hA]
            rw [hx]
            generalize A (i₀.succAbove s) i₀ = x at hs ⊢
            generalize ∑ r : Fin m, c r * B r s = y at hs ⊢
            revert x y; decide
          have hcol : ∀ r : Fin m, A (i₀.succAbove r) i₀ = ∑ s : Fin m, B r s * c s := fun r ↦ by
            rw [← Matrix.transpose_apply A i₀ (i₀.succAbove r), hA, hrow r]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            simp only [B, Matrix.of_apply, mul_comm]
            rw [← Matrix.transpose_apply A (i₀.succAbove s) (i₀.succAbove r), hA]
          have hdiag_eq : A i₀ i₀ = ∑ r : Fin m, ∑ s : Fin m, c r * B r s * c s := by
            have h0 := congrFun hAw i₀
            rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succAbove _ i₀] at h0
            simp only [hdiag0 i₀, zero_mul, zero_add, Pi.zero_apply] at h0
            have hsum_eq : (∑ r : Fin m, ∑ s : Fin m, c r * B r s * c s) =
                ∑ s : Fin m, A i₀ (i₀.succAbove s) * c s := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              rw [← Finset.sum_mul, ← hrow s]
            rw [hdiag0 i₀, hsum_eq, h0]
          obtain ⟨S, hS_sum, hS_card, _⟩ :=
            exists_finset_vecMulVec_of_lift i₀ c (A := A) (B := B)
              (fun _ _ ↦ rfl) hrow hcol hdiag_eq hS'_sum
          refine ⟨S, hS_sum, ?_⟩
          simp only [symmDecompBound, hdiag, heven, ↓reduceIte]
          omega

/-- **Symmetric binary outer-product decomposition (nonzero-diagonal bound)**: every symmetric
matrix `A : Matrix (Fin k) (Fin k) (ZMod 2)` having at least one `1` on its diagonal decomposes
as `∑ v ∈ S, Matrix.vecMulVec v.1 v.1` for some `S : Finset (NonzeroBitVec k)` with
`S.card ≤ k`. -/
theorem exists_finset_vecMulVec_eq_of_transpose_eq_of_diag {k : ℕ}
    {A : Matrix (Fin k) (Fin k) (ZMod 2)} (hA : Aᵀ = A) (hdiag : ∃ i, A i i = 1) :
    ∃ S : Finset (NonzeroBitVec k),
      ∑ v ∈ S, Matrix.vecMulVec v.1 v.1 = A ∧ S.card ≤ k := by
  obtain ⟨S, hS_sum, hS_card⟩ := exists_finset_vecMulVec_aux k A hA
  exact ⟨S, hS_sum, by simpa [symmDecompBound, hdiag] using hS_card⟩

/-- **Symmetric binary outer-product decomposition**: every symmetric matrix
`A : Matrix (Fin k) (Fin k) (ZMod 2)` decomposes as `∑ v ∈ S, Matrix.vecMulVec v.1 v.1` for some
`S : Finset (NonzeroBitVec k)` with `S.card ≤ if Even k then k + 1 else k`. -/
theorem exists_finset_vecMulVec_eq_of_transpose_eq {k : ℕ}
    {A : Matrix (Fin k) (Fin k) (ZMod 2)} (hA : Aᵀ = A) :
    ∃ S : Finset (NonzeroBitVec k),
      ∑ v ∈ S, Matrix.vecMulVec v.1 v.1 = A ∧ S.card ≤ if Even k then k + 1 else k := by
  obtain ⟨S, hS_sum, hS_card⟩ := exists_finset_vecMulVec_aux k A hA
  refine ⟨S, hS_sum, hS_card.trans ?_⟩
  by_cases hdiag : ∃ i, A i i = 1 <;> by_cases heven : Even k <;>
    simp [symmDecompBound, hdiag, heven]

/-- Any outer-product decomposition `∑ v ∈ S, Matrix.vecMulVec v.1 v.1 = A` of an involutory
binary matrix (`A * A = 1`) requires at least `k` nonzero vectors. -/
theorem card_ge_of_sum_vecMulVec_mul_self_eq_one {k : ℕ}
    {A : Matrix (Fin k) (Fin k) (ZMod 2)} (hAA : A * A = 1)
    (S : Finset (NonzeroBitVec k)) (hS : ∑ v ∈ S, Matrix.vecMulVec v.1 v.1 = A) :
    k ≤ S.card := by
  by_contra hlt; push Not at hlt
  let Φ : (Fin k → ZMod 2) →ₗ[ZMod 2] (S → ZMod 2) :=
    { toFun := fun x v ↦ x ⬝ᵥ v.1.1
      map_add' := fun x y ↦ funext fun v ↦ add_dotProduct x y v.1.1
      map_smul' := fun c x ↦ funext fun v ↦ smul_dotProduct c x v.1.1 }
  have hkr := LinearMap.finrank_range_add_finrank_ker Φ
  have hle : Module.finrank (ZMod 2) (LinearMap.range Φ) ≤ S.card := by
    simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le (LinearMap.range Φ)
  have hdom : Module.finrank (ZMod 2) (Fin k → ZMod 2) = k := by
    simp [Module.finrank_fintype_fun_eq_card]
  have hker_pos : 0 < Module.finrank (ZMod 2) (LinearMap.ker Φ) := by omega
  have hker_ne : LinearMap.ker Φ ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hker_pos; omega
  obtain ⟨x, hxmem, hx0⟩ := (Submodule.ne_bot_iff _).mp hker_ne
  rw [LinearMap.mem_ker] at hxmem
  have hAx : A *ᵥ x = 0 := by
    ext i
    have hrow := congrFun hS i
    have hi : (A *ᵥ x) i = ∑ v ∈ S, v.1 i * (x ⬝ᵥ v.1) := by
      rw [Matrix.mulVec, dotProduct]
      have hAi : ∀ j : Fin k, A i j = ∑ v ∈ S, v.1 i * v.1 j := fun j ↦ by
        simpa [Matrix.sum_apply, Matrix.vecMulVec_apply] using (congrFun hrow j).symm
      simp_rw [hAi, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp_rw [mul_assoc, ← Finset.mul_sum, dotProduct, mul_comm (x _)]
    rw [hi]
    exact Finset.sum_eq_zero fun v hv ↦ by
      have hv0 : x ⬝ᵥ v.1 = 0 := congrFun hxmem ⟨v, hv⟩
      rw [hv0, mul_zero]
  have hx' : x = 0 := by
    have h1 : (1 : Matrix (Fin k) (Fin k) (ZMod 2)) *ᵥ x = 0 := by
      rw [← hAA, ← Matrix.mulVec_mulVec, hAx, Matrix.mulVec_zero]
    simpa using h1
  exact hx0 hx'

private def pairSwapFun (i : ℕ) : ℕ := if Even i then i + 1 else i - 1

private lemma pairSwapFun_invol (i : ℕ) : pairSwapFun (pairSwapFun i) = i := by
  by_cases hi : i % 2 = 0
  · have h1 : (i + 1) % 2 ≠ 0 := by omega
    simp [pairSwapFun, Nat.even_iff, hi, h1]
  · have h1 : (i - 1) % 2 = 0 := by omega
    simp only [pairSwapFun, Nat.even_iff, hi, h1, ↓reduceIte]; omega

private lemma pairSwapFun_ne (i : ℕ) : pairSwapFun i ≠ i := by
  by_cases hi : i % 2 = 0
  · simp only [pairSwapFun, Nat.even_iff, hi, ↓reduceIte]; omega
  · simp only [pairSwapFun, Nat.even_iff, hi, ↓reduceIte]; omega

private lemma pairSwapFun_lt {k i : ℕ} (hk : Even k) (hi : i < k) : pairSwapFun i < k := by
  obtain ⟨m, rfl⟩ := hk
  by_cases h : i % 2 = 0
  · simp only [pairSwapFun, Nat.even_iff, h, ↓reduceIte]; omega
  · simp only [pairSwapFun, Nat.even_iff, h, ↓reduceIte]; omega

/-- For every positive even `k`, there exists a symmetric zero-diagonal involutory binary matrix
`A : Matrix (Fin k) (Fin k) (ZMod 2)` whose outer-product decompositions all have cardinality at
least `k + 1`. -/
theorem exists_symm_involution_matrix_card_ge_add_one {k : ℕ} (hk1 : 1 ≤ k) (hkeven : Even k) :
    ∃ A : Matrix (Fin k) (Fin k) (ZMod 2),
      Aᵀ = A ∧ ∀ S : Finset (NonzeroBitVec k),
        ∑ v ∈ S, Matrix.vecMulVec v.1 v.1 = A → k + 1 ≤ S.card := by
  let σ : Equiv.Perm (Fin k) :=
    { toFun := fun i ↦ ⟨pairSwapFun i.1, pairSwapFun_lt hkeven i.2⟩
      invFun := fun i ↦ ⟨pairSwapFun i.1, pairSwapFun_lt hkeven i.2⟩
      left_inv := fun i ↦ Fin.ext (pairSwapFun_invol i.1)
      right_inv := fun i ↦ Fin.ext (pairSwapFun_invol i.1) }
  let A : Matrix (Fin k) (Fin k) (ZMod 2) := Matrix.of fun i j ↦ if j = σ i then 1 else 0
  have hA : Aᵀ = A := by
    ext i j; simp only [A, Matrix.transpose_apply, Matrix.of_apply]
    simp [show i = σ j ↔ j = σ i from ⟨fun h ↦ (h ▸ (σ.left_inv j).symm),
      fun h ↦ (h ▸ (σ.left_inv i).symm)⟩]
  have hAA : A * A = 1 := by
    ext i j; simp only [A, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ i) (fun r _ hr ↦ by simp [hr])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    have hss : σ (σ i) = i := σ.left_inv i
    simp [hss, eq_comm]
  have hdiag : ∀ i : Fin k, A i i = 0 := fun i ↦ by
    simp [A, show i ≠ σ i from fun h ↦ pairSwapFun_ne i.1 (congrArg Fin.val h).symm]
  refine ⟨A, hA, fun S hS ↦ ?_⟩
  have hge := card_ge_of_sum_vecMulVec_mul_self_eq_one hAA S hS
  by_contra hlt
  have hcard : S.card = k := by omega
  let e : Fin k ≃ S := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
  let U : Matrix (Fin k) (Fin k) (ZMod 2) := Matrix.of fun i j ↦ (e j).1.1 i
  have hUU : U * Uᵀ = A := by
    ext i j; rw [← hS]
    simp only [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.sum_apply,
      Matrix.vecMulVec_apply]
    exact (Equiv.sum_comp e fun v : S ↦ v.1.1 i * v.1.1 j).trans
      (Finset.sum_coe_sort S fun v : NonzeroBitVec k ↦ v.1 i * v.1 j)
  let W : Matrix (Fin k) (Fin k) (ZMod 2) := Uᵀ * A
  have hUW : U * W = 1 := by rw [← Matrix.mul_assoc, hUU, hAA]
  have hWU : W * U = 1 := mul_eq_one_comm.mp hUW
  have hWAW : W * A * Wᵀ = 1 := by
    calc
      W * A * Wᵀ = W * (U * Uᵀ) * (Uᵀ * A)ᵀ := by rw [hUU]
      _ = W * U * (Uᵀ * (Aᵀ * U)) := by
        rw [Matrix.transpose_mul, Matrix.transpose_transpose]; simp only [Matrix.mul_assoc]
      _ = (W * U) * (W * U) := by rw [hA]; simp only [Matrix.mul_assoc, W]
      _ = 1 := by rw [hWU, Matrix.one_mul]
  let i0 : Fin k := ⟨0, hk1⟩
  have h1 : (W * A * Wᵀ) i0 i0 = 1 := by rw [hWAW]; simp
  have h0 : (W * A * Wᵀ) i0 i0 = 0 := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    rw [sum_sum_eq_sum_diag_of_symm (fun r s ↦ W i0 r * A r s * W i0 s) fun r s ↦ by
      rw [← Matrix.transpose_apply A s r, hA]; ring]
    exact Finset.sum_eq_zero fun r _ ↦ by simp [hdiag r]
  exact zero_ne_one (h0.symm.trans h1)

/-- Concrete sharpness witness at $k = 2$: the symmetric swap matrix
$J_2 = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ equals the sum of all three rank-one outer
products over $\mathbb{F}_2^2 \setminus \{0\}$ and admits no decomposition into fewer than $3$
terms. -/
theorem symmSwapFinTwo_outerProduct_sharp :
    let J : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun i j ↦ if i = j then 0 else 1
    Jᵀ = J ∧
      (∑ v ∈ (Finset.univ : Finset (NonzeroBitVec 2)), Matrix.vecMulVec v.1 v.1) = J ∧
      (Finset.univ : Finset (NonzeroBitVec 2)).card = 3 ∧
      ∀ S : Finset (NonzeroBitVec 2),
        (∑ v ∈ S, Matrix.vecMulVec v.1 v.1) = J → 3 ≤ S.card := by
  intro J
  refine ⟨by decide, by decide, by decide, fun S hS ↦ ?_⟩
  have hJJ : J * J = 1 := by decide
  have hge := card_ge_of_sum_vecMulVec_mul_self_eq_one hJJ S hS
  by_contra hlt
  have hcard : S.card = 2 := by omega
  have hsub : S ⊂ (Finset.univ : Finset (NonzeroBitVec 2)) := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.subset_univ S, fun huniv ↦ ?_⟩
    rw [huniv] at hcard
    have huniv_card : (Finset.univ : Finset (NonzeroBitVec 2)).card = 3 := by decide
    omega
  obtain ⟨w, _, hw_not⟩ := Finset.exists_of_ssubset hsub
  have hall : (∑ v ∈ (Finset.univ : Finset (NonzeroBitVec 2)), Matrix.vecMulVec v.1 v.1) = J := by
    decide
  rw [← Finset.sum_sdiff (Finset.subset_univ S)] at hall
  rw [hS] at hall
  have hrem0 : (∑ v ∈ (Finset.univ : Finset (NonzeroBitVec 2)) \ S, Matrix.vecMulVec v.1 v.1) =
      0 := by
    have hadd := congrArg (J + ·) hall
    change J + (∑ v ∈ (Finset.univ : Finset (NonzeroBitVec 2)) \ S, Matrix.vecMulVec v.1 v.1 + J) =
      J + J at hadd
    have hJJ0 : J + J = 0 := by decide
    rwa [add_comm _ J, ← add_assoc, hJJ0, zero_add] at hadd
  have hsdiff_eq : (Finset.univ : Finset (NonzeroBitVec 2)) \ S = {w} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw_not⟩, fun u hu ↦ ?_⟩
    by_contra huw
    have hcard_ge : 2 ≤ ((Finset.univ : Finset (NonzeroBitVec 2)) \ S).card :=
      Finset.one_lt_card.mpr ⟨u, hu, w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw_not⟩, huw⟩
    have hcard_sdiff : ((Finset.univ : Finset (NonzeroBitVec 2)) \ S).card = 1 := by
      rw [Finset.card_sdiff]
      simp [hcard]
    omega
  rw [hsdiff_eq, Finset.sum_singleton] at hrem0
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, w.1 i ≠ 0 := Function.ne_iff.mp w.2
  have h1 : w.1 i = 1 := zmodTwo_ne_zero_eq_one hi
  have hentry := congrFun (congrFun hrem0 i) i
  simp [Matrix.vecMulVec_apply, h1] at hentry

end InformationTheory.Coding
