module

public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.LinearAlgebra.Matrix.BlockCompletion.RankNormal
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Flanders's and Dieudonné's Theorems on Subspaces of Bounded-Rank and Singular Matrices

This module proves Flanders's theorem (1962) bounding the dimension of any linear subspace of
rectangular matrices of bounded rank over an infinite field, and deduces Dieudonné's theorem (1949)
bounding the dimension of any linear subspace of singular square matrices, in arbitrary
characteristic.

## Main declarations

* `Matrix.finrank_le_of_forall_rank_le`: **Flanders's theorem** — over an infinite field $K$, if
  every matrix in a subspace $S \le M_{m \times n}(K)$ has rank at most $r$, then
  $\dim_K S \le r \cdot \max(|m|, |n|)$.
* `Matrix.finrank_le_of_forall_det_eq_zero`: **Dieudonné's theorem (determinant form)** — over an
  infinite field $K$, if every matrix in $S \le M_{n \times n}(K)$ satisfies $\det A = 0$, then
  $\dim_K S \le |n|(|n| - 1)$.
* `Matrix.finrank_le_of_forall_not_isUnit`: **Dieudonné's theorem (non-unit form)** — equivalent
  formulation for subspaces containing no invertible matrix.
* `Matrix.exists_rank_le_subspace_finrank_eq`: sharpness witness for Flanders's bound, constructing
  a subspace of $M_{\mathrm{Fin}\, m \times \mathrm{Fin}\, n}(K)$ of rank $\le r$ attaining
  dimension $r \cdot \max(m, n)$ whenever $r \le \min(m, n)$.
* `Matrix.exists_singular_subspace_finrank_eq`: sharpness witness for Dieudonné's bound, showing
  that $\{A \in M_{\mathrm{Fin}\, m \times \mathrm{Fin}\, m}(K) \mid \forall i,\; A_{i,0} = 0\}$
  consists of singular matrices and has dimension $m(m - 1)$ for $1 \le m$.
* `Matrix.lt_finrank_top_matrix`: non-vacuity witness showing that the full matrix space
  $\top \le M_{\mathrm{Fin}\, m \times \mathrm{Fin}\, m}(K)$ strictly exceeds $m(m - 1)$ when
  $1 \le m$.
-/

@[expose] public section

namespace Matrix

open Module Polynomial

/-! ### Polynomial minor expansion around `rankNormalForm` -/

private noncomputable def borderedLinearPencil {K : Type*} [CommRing K] {m n k : ℕ}
    (B : Matrix (Fin m) (Fin n) K) (hk_m : k ≤ m) (hk_n : k ≤ n)
    (i : Fin (m - k)) (j : Fin (n - k)) :
    Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) K[X] :=
  Matrix.of fun r c ↦ match r, c with
    | Sum.inl a, Sum.inl b =>
        (if a = b then X else 0) + C (B (Fin.castLE hk_m a) (Fin.castLE hk_n b))
    | Sum.inl a, Sum.inr () =>
        C (B (Fin.castLE hk_m a) ⟨k + j.1, by omega⟩)
    | Sum.inr (), Sum.inl b =>
        C (B ⟨k + i.1, by omega⟩ (Fin.castLE hk_n b))
    | Sum.inr (), Sum.inr () =>
        C (B ⟨k + i.1, by omega⟩ ⟨k + j.1, by omega⟩)

private lemma eval_det_borderedLinearPencil {K : Type*} [CommRing K] {m n k : ℕ}
    (B : Matrix (Fin m) (Fin n) K) (hk_m : k ≤ m) (hk_n : k ≤ n)
    (i : Fin (m - k)) (j : Fin (n - k)) (t : K) :
    (borderedLinearPencil B hk_m hk_n i j).det.eval t =
      ((t • rankNormalForm K m n k + B).submatrix
        (Sum.elim (Fin.castLE hk_m) (fun _ : Unit ↦ (⟨k + i.1, by omega⟩ : Fin m)))
        (Sum.elim (Fin.castLE hk_n) (fun _ : Unit ↦ (⟨k + j.1, by omega⟩ : Fin n)))).det := by
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext r c
  cases r with
  | inl a =>
    cases c with
    | inl b =>
      simp only [RingHom.mapMatrix_apply, map_apply, Polynomial.coe_evalRingHom,
        borderedLinearPencil, of_apply, eval_add, eval_C, submatrix_apply, Sum.elim_inl]
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab, Fin.val_ne_of_ne hab]
    | inr u =>
      cases u
      simp only [RingHom.mapMatrix_apply, map_apply, Polynomial.coe_evalRingHom,
        borderedLinearPencil, of_apply, eval_C, submatrix_apply, Sum.elim_inl, Sum.elim_inr]
      have hne : a.1 ≠ k + j.1 := by omega
      simp [hne]
  | inr u =>
    cases u
    cases c with
    | inl b =>
      simp only [RingHom.mapMatrix_apply, map_apply, Polynomial.coe_evalRingHom,
        borderedLinearPencil, of_apply, eval_C, submatrix_apply, Sum.elim_inl, Sum.elim_inr]
      have hlt : ¬ k + i.1 < k := by omega
      simp [hlt]
    | inr v =>
      cases v
      simp only [RingHom.mapMatrix_apply, map_apply, Polynomial.coe_evalRingHom,
        borderedLinearPencil, of_apply, eval_C, submatrix_apply, Sum.elim_inr]
      have hlt : ¬ k + i.1 < k := by omega
      simp [hlt]

private lemma borderedLinearPencil_natDegree_le {K : Type*} [CommRing K] {m n k : ℕ}
    (B : Matrix (Fin m) (Fin n) K) (hk_m : k ≤ m) (hk_n : k ≤ n)
    (i : Fin (m - k)) (j : Fin (n - k)) (r c : Fin k ⊕ Unit) :
    (borderedLinearPencil B hk_m hk_n i j r c).natDegree ≤
      if r = c ∧ r.isLeft then 1 else 0 := by
  cases r with
  | inl a =>
    cases c with
    | inl b =>
      by_cases hab : a = b
      · subst hab
        simp only [borderedLinearPencil, of_apply, ↓reduceIte, Sum.isLeft_inl, and_self]
        exact (natDegree_add_le _ _).trans (by simp [natDegree_X_le, natDegree_C])
      · simp [borderedLinearPencil, hab, natDegree_C]
    | inr u =>
      cases u; simp [borderedLinearPencil, natDegree_C]
  | inr u =>
    cases u
    cases c with
    | inl b => simp [borderedLinearPencil, natDegree_C]
    | inr v => cases v; simp [borderedLinearPencil, natDegree_C]

private lemma natDegree_prod_borderedLinearPencil_le {K : Type*} [CommRing K] {m n k : ℕ}
    (B : Matrix (Fin m) (Fin n) K) (hk_m : k ≤ m) (hk_n : k ≤ n)
    (i : Fin (m - k)) (j : Fin (n - k)) (σ : Equiv.Perm (Fin k ⊕ Unit)) :
    (∏ c : Fin k ⊕ Unit, borderedLinearPencil B hk_m hk_n i j (σ c) c).natDegree ≤
      (Finset.univ.filter fun a : Fin k ↦ σ (Sum.inl a) = Sum.inl a).card := by
  refine (Polynomial.natDegree_prod_le Finset.univ _).trans ?_
  calc
    ∑ c : Fin k ⊕ Unit, (borderedLinearPencil B hk_m hk_n i j (σ c) c).natDegree
      ≤ ∑ c : Fin k ⊕ Unit, (if σ c = c ∧ (σ c).isLeft then 1 else 0) :=
        Finset.sum_le_sum fun c _ ↦ borderedLinearPencil_natDegree_le B hk_m hk_n i j (σ c) c
    _ = ∑ a : Fin k, (if σ (Sum.inl a) = Sum.inl a then 1 else 0) := by
        rw [Fintype.sum_sum_type, Finset.sum_eq_zero (s := Finset.univ)
          (f := fun u : Unit ↦ if σ (Sum.inr u) = Sum.inr u ∧ (σ (Sum.inr u)).isLeft then 1 else 0)
          (fun u _ ↦ by by_cases h : σ (Sum.inr u) = Sum.inr u <;> simp [h]), add_zero]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        by_cases h : σ (Sum.inl a) = Sum.inl a <;> simp [h]
    _ = (Finset.univ.filter fun a : Fin k ↦ σ (Sum.inl a) = Sum.inl a).card := by
        simp [Finset.sum_boole]

private lemma coeff_k_det_borderedLinearPencil {K : Type*} [CommRing K] [Nontrivial K]
    {m n k : ℕ} (B : Matrix (Fin m) (Fin n) K) (hk_m : k ≤ m) (hk_n : k ≤ n)
    (i : Fin (m - k)) (j : Fin (n - k)) :
    (borderedLinearPencil B hk_m hk_n i j).det.coeff k =
      B ⟨k + i.1, by omega⟩ ⟨k + j.1, by omega⟩ := by
  rw [Matrix.det_apply', Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin k ⊕ Unit))]
  · simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.coe_one,
      id_eq, Fintype.prod_sum_type, Fintype.prod_unique (ι := Unit), PUnit.default_eq_unit]
    have hprod :
        (∏ a : Fin k, borderedLinearPencil B hk_m hk_n i j (Sum.inl a) (Sum.inl a)) =
          ∏ a : Fin k, (X + C (B (Fin.castLE hk_m a) (Fin.castLE hk_n a))) := by
      refine Finset.prod_congr rfl fun a _ ↦ ?_
      simp [borderedLinearPencil]
    rw [hprod]
    let q : K[X] := ∏ a : Fin k, (X + C (B (Fin.castLE hk_m a) (Fin.castLE hk_n a)))
    have hmon : q.Monic :=
      Polynomial.monic_prod_of_monic _ _ fun a _ ↦ Polynomial.monic_X_add_C _
    have hdeg : q.natDegree = k := by
      dsimp only [q]
      rw [Polynomial.natDegree_prod_of_monic _ _ fun a _ ↦ Polynomial.monic_X_add_C _]
      simp
    have hcoeff1 : q.coeff k = 1 := by
      rw [← hdeg]
      exact hmon.coeff_natDegree
    change (q * borderedLinearPencil B hk_m hk_n i j (Sum.inr ()) (Sum.inr ())).coeff k = _
    simp only [borderedLinearPencil, of_apply, Polynomial.coeff_mul_C]
    rw [hcoeff1, one_mul]
  · intro σ _ hσ1
    have hlt : (Finset.univ.filter fun a : Fin k ↦ σ (Sum.inl a) = Sum.inl a).card < k := by
      by_contra hge
      have hcard : (Finset.univ : Finset (Fin k)).card ≤
          (Finset.univ.filter fun a : Fin k ↦ σ (Sum.inl a) = Sum.inl a).card := by
        simp only [Finset.card_univ, Fintype.card_fin]
        omega
      have heq := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hcard
      have hall : ∀ a : Fin k, σ (Sum.inl a) = Sum.inl a := fun a ↦ by
        have ha : a ∈ Finset.univ.filter fun a : Fin k ↦ σ (Sum.inl a) = Sum.inl a := by
          rw [heq]; exact Finset.mem_univ a
        exact (Finset.mem_filter.mp ha).2
      have hunit : σ (Sum.inr ()) = Sum.inr () := by
        cases h : σ (Sum.inr ()) with
        | inl a =>
          have := σ.injective (h.trans (hall a).symm)
          cases this
        | inr u => cases u; rfl
      apply hσ1
      ext x
      cases x with
      | inl a => exact hall a
      | inr u => cases u; exact hunit
    have hdeg := (natDegree_prod_borderedLinearPencil_le B hk_m hk_n i j σ).trans_lt hlt
    rw [Polynomial.coeff_intCast_mul, Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, mul_zero]
  · intro h1; exact absurd (Finset.mem_univ _) h1

private lemma coeff_k_sub_one_det_borderedLinearPencil {K : Type*} [CommRing K] [Nontrivial K]
    {m n k : ℕ} (B : Matrix (Fin m) (Fin n) K) (hk_m : k ≤ m) (hk_n : k ≤ n) (hk : 1 ≤ k)
    (i : Fin (m - k)) (j : Fin (n - k))
    (hzero : B ⟨k + i.1, by omega⟩ ⟨k + j.1, by omega⟩ = 0) :
    (borderedLinearPencil B hk_m hk_n i j).det.coeff (k - 1) =
      -(∑ a : Fin k, B ⟨k + i.1, by omega⟩ (Fin.castLE hk_n a) *
          B (Fin.castLE hk_m a) ⟨k + j.1, by omega⟩) := by
  rw [Matrix.det_apply', Polynomial.finsetSum_coeff]
  let f : Fin k → Equiv.Perm (Fin k ⊕ Unit) := fun a ↦ Equiv.swap (Sum.inl a) (Sum.inr ())
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    have h := congrArg (fun τ : Equiv.Perm (Fin k ⊕ Unit) ↦ τ (Sum.inr ())) hab
    simp only [f, Equiv.swap_apply_right, Sum.inl.injEq] at h
    exact h
  have hzero_term : ∀ σ : Equiv.Perm (Fin k ⊕ Unit),
      σ ∉ Finset.univ.image f →
      ((Equiv.Perm.sign σ : ℤ) *
        ∏ c : Fin k ⊕ Unit, borderedLinearPencil B hk_m hk_n i j (σ c) c).coeff (k - 1) = 0 := by
    intro σ hσ
    by_cases h1 : σ = 1
    · subst h1
      have : (∏ c : Fin k ⊕ Unit, borderedLinearPencil B hk_m hk_n i j c c) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ (Sum.inr ())) ?_
        simp [borderedLinearPencil, hzero]
      simp [this]
    · have hlt : (Finset.univ.filter fun a : Fin k ↦ σ (Sum.inl a) = Sum.inl a).card < k - 1 := by
        by_contra hge
        have hle := Finset.card_filter_le (Finset.univ : Finset (Fin k))
          (fun a ↦ σ (Sum.inl a) = Sum.inl a)
        simp only [Finset.card_univ, Fintype.card_fin] at hle
        have hne_k : (Finset.univ.filter fun a : Fin k ↦ σ (Sum.inl a) = Sum.inl a).card ≠ k := by
          intro hcard
          have hcard' : (Finset.univ : Finset (Fin k)).card ≤
              (Finset.univ.filter fun a : Fin k ↦ σ (Sum.inl a) = Sum.inl a).card := by
            simp only [Finset.card_univ, Fintype.card_fin]
            omega
          have heq := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hcard'
          have hall : ∀ a : Fin k, σ (Sum.inl a) = Sum.inl a := fun a ↦ by
            have ha : a ∈ Finset.univ.filter fun a : Fin k ↦ σ (Sum.inl a) = Sum.inl a := by
              rw [heq]; exact Finset.mem_univ a
            exact (Finset.mem_filter.mp ha).2
          have hunit : σ (Sum.inr ()) = Sum.inr () := by
            cases h : σ (Sum.inr ()) with
            | inl a => cases σ.injective (h.trans (hall a).symm)
            | inr u => cases u; rfl
          apply h1; ext x; cases x with
          | inl a => exact hall a
          | inr u => cases u; exact hunit
        have hcard_eq :
            (Finset.univ.filter fun a : Fin k ↦ σ (Sum.inl a) = Sum.inl a).card = k - 1 := by
          omega
        have hcompl :
            (Finset.univ.filter fun a : Fin k ↦ ¬ σ (Sum.inl a) = Sum.inl a).card = 1 := by
          have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
            (p := fun a ↦ σ (Sum.inl a) = Sum.inl a)
          simp only [Finset.card_univ, Fintype.card_fin] at hadd
          omega
        obtain ⟨a₀, ha₀⟩ := Finset.card_eq_one.mp hcompl
        have hfix : ∀ a : Fin k, a ≠ a₀ → σ (Sum.inl a) = Sum.inl a := fun a ha ↦ by
          by_contra hne
          have hmem : a ∈ Finset.univ.filter fun a : Fin k ↦ ¬ σ (Sum.inl a) = Sum.inl a :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ a, hne⟩
          rw [ha₀, Finset.mem_singleton] at hmem
          exact ha hmem
        have ha₀_ne : σ (Sum.inl a₀) ≠ Sum.inl a₀ := by
          have hmem : a₀ ∈ Finset.univ.filter fun a : Fin k ↦ ¬ σ (Sum.inl a) = Sum.inl a := by
            rw [ha₀]; exact Finset.mem_singleton_self a₀
          exact (Finset.mem_filter.mp hmem).2
        have ha₀_inr : σ (Sum.inl a₀) = Sum.inr () := by
          cases h : σ (Sum.inl a₀) with
          | inl b =>
            by_cases hba : b = a₀
            · subst hba; exact absurd h ha₀_ne
            · have := σ.injective (h.trans (hfix b hba).symm)
              cases this; exact absurd rfl hba
          | inr u => cases u; rfl
        have hinr_a₀ : σ (Sum.inr ()) = Sum.inl a₀ := by
          cases h : σ (Sum.inr ()) with
          | inl b =>
            by_cases hba : b = a₀
            · subst hba; rfl
            · cases σ.injective (h.trans (hfix b hba).symm)
          | inr u => cases u; cases σ.injective (h.trans ha₀_inr.symm)
        have hσ_eq : σ = f a₀ := by
          ext x
          cases x with
          | inl a =>
            by_cases ha : a = a₀
            · subst ha; simp [f, ha₀_inr]
            · rw [hfix a ha]
              dsimp only [f]
              rw [Equiv.swap_apply_of_ne_of_ne (by simp [ha]) (by simp)]
          | inr u => cases u; simp [f, hinr_a₀]
        exact hσ (Finset.mem_image.mpr ⟨a₀, Finset.mem_univ a₀, hσ_eq.symm⟩)
      have hdeg := (natDegree_prod_borderedLinearPencil_le B hk_m hk_n i j σ).trans_lt hlt
      rw [Polynomial.coeff_intCast_mul, Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, mul_zero]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))
      (fun σ _ hσ ↦ hzero_term σ hσ),
    Finset.sum_image (fun a _ b _ hab ↦ hf_inj hab), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hsign : Equiv.Perm.sign (f a) = -1 := Equiv.Perm.sign_swap (by simp)
  rw [hsign, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
    Polynomial.coeff_neg]
  congr 1
  rw [Fintype.prod_sum_type, Fintype.prod_unique (ι := Unit), PUnit.default_eq_unit]
  let q : K[X] := ∏ b ∈ Finset.univ.erase a,
    (X + C (B (Fin.castLE hk_m b) (Fin.castLE hk_n b)))
  have hprod_a :
      (∏ b : Fin k, borderedLinearPencil B hk_m hk_n i j (f a (Sum.inl b)) (Sum.inl b)) =
        borderedLinearPencil B hk_m hk_n i j (Sum.inr ()) (Sum.inl a) * q := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
    congr 1
    · simp [f]
    · refine Finset.prod_congr rfl fun b hb ↦ ?_
      have hba : b ≠ a := Finset.ne_of_mem_erase hb
      have hfb : f a (Sum.inl b) = Sum.inl b :=
        Equiv.swap_apply_of_ne_of_ne (by simp [hba]) (by simp)
      rw [hfb]; simp [borderedLinearPencil]
  rw [hprod_a]
  have hmon : q.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun b _ ↦ Polynomial.monic_X_add_C _
  have hdeg : q.natDegree = k - 1 := by
    dsimp only [q]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun b _ ↦ Polynomial.monic_X_add_C _]
    simp [Finset.card_erase_of_mem (Finset.mem_univ a)]
  have hcoeff1 : q.coeff (k - 1) = 1 := by
    rw [← hdeg]
    exact hmon.coeff_natDegree
  have hfa_r : f a (Sum.inr ()) = Sum.inl a := by simp [f]
  rw [hfa_r]
  simp only [borderedLinearPencil, of_apply]
  rw [mul_assoc, mul_comm q, ← mul_assoc, ← map_mul,
    Polynomial.coeff_C_mul, hcoeff1, mul_one]

/-! ### Block vanishing and hyperbolic trace pairing -/

private lemma block_bottom_right_eq_zero {K : Type*} [Field K] [Infinite K] {m n k : ℕ}
    (hk_m : k ≤ m) (hk_n : k ≤ n) (B : Matrix (Fin m) (Fin n) K)
    (hmax : ∀ t : K, (t • rankNormalForm K m n k + B).rank ≤ k)
    (i : Fin (m - k)) (j : Fin (n - k)) :
    B ⟨k + i.1, by omega⟩ ⟨k + j.1, by omega⟩ = 0 := by
  let p : K[X] := (borderedLinearPencil B hk_m hk_n i j).det
  have hp_zero : ∀ t : K, p.eval t = 0 := fun t ↦ by
    rw [eval_det_borderedLinearPencil]
    by_contra hdet
    have hrank :
        ((t • rankNormalForm K m n k + B).submatrix
          (Sum.elim (Fin.castLE hk_m) (fun _ : Unit ↦ (⟨k + i.1, by omega⟩ : Fin m)))
          (Sum.elim (Fin.castLE hk_n) (fun _ : Unit ↦ (⟨k + j.1, by omega⟩ : Fin n)))).rank =
            k + 1 := by
      simpa using rank_of_det_ne_zero hdet
    have hle := (rank_submatrix_le (t • rankNormalForm K m n k + B)
      (Sum.elim (Fin.castLE hk_m) (fun _ : Unit ↦ (⟨k + i.1, by omega⟩ : Fin m)))
      (Sum.elim (Fin.castLE hk_n) (fun _ : Unit ↦ (⟨k + j.1, by omega⟩ : Fin n)))).trans (hmax t)
    omega
  have hp : p = 0 := Polynomial.eq_zero_of_infinite_isRoot p
    (Set.infinite_univ.mono fun t _ ↦ hp_zero t)
  have hcoeff := congrArg (fun q : K[X] ↦ q.coeff k) hp
  rw [coeff_k_det_borderedLinearPencil, Polynomial.coeff_zero] at hcoeff
  exact hcoeff

private lemma block_off_diag_mul_eq_zero {K : Type*} [Field K] [Infinite K] {m n k : ℕ}
    (hk_m : k ≤ m) (hk_n : k ≤ n) (B : Matrix (Fin m) (Fin n) K)
    (hmax : ∀ t : K, (t • rankNormalForm K m n k + B).rank ≤ k)
    (i : Fin (m - k)) (j : Fin (n - k)) :
    ∑ a : Fin k, B ⟨k + i.1, by omega⟩ (Fin.castLE hk_n a) *
      B (Fin.castLE hk_m a) ⟨k + j.1, by omega⟩ = 0 := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  · have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    have hzero := block_bottom_right_eq_zero hk_m hk_n B hmax i j
    let p : K[X] := (borderedLinearPencil B hk_m hk_n i j).det
    have hp_zero : ∀ t : K, p.eval t = 0 := fun t ↦ by
      rw [eval_det_borderedLinearPencil]
      by_contra hdet
      have hrank :
          ((t • rankNormalForm K m n k + B).submatrix
            (Sum.elim (Fin.castLE hk_m) (fun _ : Unit ↦ (⟨k + i.1, by omega⟩ : Fin m)))
            (Sum.elim (Fin.castLE hk_n) (fun _ : Unit ↦ (⟨k + j.1, by omega⟩ : Fin n)))).rank =
              k + 1 := by
        simpa using rank_of_det_ne_zero hdet
      have hle := (rank_submatrix_le (t • rankNormalForm K m n k + B)
        (Sum.elim (Fin.castLE hk_m) (fun _ : Unit ↦ (⟨k + i.1, by omega⟩ : Fin m)))
        (Sum.elim (Fin.castLE hk_n) (fun _ : Unit ↦ (⟨k + j.1, by omega⟩ : Fin n)))).trans (hmax t)
      omega
    have hp : p = 0 := Polynomial.eq_zero_of_infinite_isRoot p
      (Set.infinite_univ.mono fun t _ ↦ hp_zero t)
    have hcoeff := congrArg (fun q : K[X] ↦ q.coeff (k - 1)) hp
    rw [coeff_k_sub_one_det_borderedLinearPencil B hk_m hk_n hk i j hzero,
      Polynomial.coeff_zero, neg_eq_zero] at hcoeff
    exact hcoeff

private lemma finrank_le_of_trace_pairing_zero {K : Type*} [Field K] {k p q : ℕ}
    (W : Submodule K (Matrix (Fin k) (Fin q) K × Matrix (Fin p) (Fin k) K))
    (hpq : p ≤ q)
    (hiso : ∀ w₁ ∈ W, ∀ w₂ ∈ W,
      ∀ i : Fin p, ∀ j : Fin q,
        (w₁.2 * w₂.1 + w₂.2 * w₁.1) i j = 0) :
    finrank K W ≤ k * q := by
  let V := Matrix (Fin k) (Fin q) K × Matrix (Fin p) (Fin k) K
  let pad : Matrix (Fin p) (Fin k) K →ₗ[K] Matrix (Fin q) (Fin k) K :=
    { toFun := fun Y ↦ Matrix.of fun j a ↦ if hj : j.1 < p then Y ⟨j.1, hj⟩ a else 0
      map_add' := fun Y₁ Y₂ ↦ by
        ext j a; by_cases hj : j.1 < p <;> simp [hj]
      map_smul' := fun c Y ↦ by
        ext j a; by_cases hj : j.1 < p <;> simp [hj] }
  let pairing : V →ₗ[K] Module.Dual K V :=
    { toFun := fun v₁ ↦
        { toFun := fun v₂ ↦
            Matrix.trace (pad v₁.2 * v₂.1) + Matrix.trace (pad v₂.2 * v₁.1)
          map_add' := fun v₂ v₃ ↦ by
            change Matrix.trace (pad v₁.2 * (v₂.1 + v₃.1)) +
                Matrix.trace (pad (v₂.2 + v₃.2) * v₁.1) =
              (Matrix.trace (pad v₁.2 * v₂.1) + Matrix.trace (pad v₂.2 * v₁.1)) +
              (Matrix.trace (pad v₁.2 * v₃.1) + Matrix.trace (pad v₃.2 * v₁.1))
            rw [map_add, Matrix.mul_add, Matrix.add_mul, trace_add, trace_add]
            ring
          map_smul' := fun c v₂ ↦ by
            change Matrix.trace (pad v₁.2 * (c • v₂.1)) +
                Matrix.trace (pad (c • v₂.2) * v₁.1) =
              c * (Matrix.trace (pad v₁.2 * v₂.1) + Matrix.trace (pad v₂.2 * v₁.1))
            rw [map_smul, Matrix.mul_smul, Matrix.smul_mul, trace_smul, trace_smul,
              smul_eq_mul, smul_eq_mul]
            ring }
      map_add' := fun v₁ v₂ ↦
        LinearMap.ext fun v₃ ↦ by
          change Matrix.trace (pad (v₁.2 + v₂.2) * v₃.1) +
              Matrix.trace (pad v₃.2 * (v₁.1 + v₂.1)) =
            (Matrix.trace (pad v₁.2 * v₃.1) + Matrix.trace (pad v₃.2 * v₁.1)) +
            (Matrix.trace (pad v₂.2 * v₃.1) + Matrix.trace (pad v₃.2 * v₂.1))
          rw [map_add, Matrix.add_mul, Matrix.mul_add, trace_add, trace_add]
          ring
      map_smul' := fun c v₁ ↦
        LinearMap.ext fun v₃ ↦ by
          change Matrix.trace (pad (c • v₁.2) * v₃.1) +
              Matrix.trace (pad v₃.2 * (c • v₁.1)) =
            c * (Matrix.trace (pad v₁.2 * v₃.1) + Matrix.trace (pad v₃.2 * v₁.1))
          rw [map_smul, Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul,
            smul_eq_mul, smul_eq_mul]
          ring }
  let L : W →ₗ[K] Module.Dual K (V ⧸ W) :=
    { toFun := fun w₁ ↦
        W.liftQ (pairing w₁.1) fun w₂ hw₂ ↦ by
          rw [LinearMap.mem_ker]
          change Matrix.trace (pad w₁.1.2 * w₂.1) + Matrix.trace (pad w₂.2 * w₁.1.1) = 0
          rw [← trace_add]
          change ∑ j : Fin q, (pad w₁.1.2 * w₂.1 + pad w₂.2 * w₁.1.1) j j = 0
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          simp only [Matrix.add_apply, Matrix.mul_apply, pad, LinearMap.coe_mk, AddHom.coe_mk,
            of_apply]
          by_cases hj : j.1 < p
          · simp only [hj, ↓reduceDIte]
            simpa [Matrix.add_apply, Matrix.mul_apply] using hiso w₁.1 w₁.2 w₂ hw₂ ⟨j.1, hj⟩ j
          · simp [hj]
      map_add' := fun w₁ w₂ ↦
        LinearMap.ext fun qv ↦ Quotient.inductionOn' qv fun v ↦ by
          change pairing (w₁.1 + w₂.1) v = pairing w₁.1 v + pairing w₂.1 v
          rw [map_add, LinearMap.add_apply]
      map_smul' := fun c w₁ ↦
        LinearMap.ext fun qv ↦ Quotient.inductionOn' qv fun v ↦ by
          change pairing (c • w₁.1) v = c • pairing w₁.1 v
          rw [map_smul, LinearMap.smul_apply] }
  have hker_le : finrank K (LinearMap.ker L) ≤ k * (q - p) := by
    let projX : LinearMap.ker L →ₗ[K] Matrix (Fin k) (Fin (q - p)) K :=
      { toFun := fun w ↦ Matrix.of fun a t ↦ w.1.1.1 a ⟨p + t.1, by omega⟩
        map_add' := fun _ _ ↦ by ext a t; simp
        map_smul' := fun _ _ ↦ by ext a t; simp }
    have hprojX_inj : Function.Injective projX := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      rintro ⟨⟨⟨X, Y⟩, hW⟩, hker⟩ hproj
      rw [LinearMap.mem_ker] at hker hproj
      have hpair0 : ∀ v : V, pairing (X, Y) v = 0 := fun v ↦ by
        have hv := congrArg (fun f : Module.Dual K (V ⧸ W) ↦ f (W.mkQ v)) hker
        simpa [L] using hv
      apply Subtype.ext; apply Subtype.ext; apply Prod.ext
      · ext a j
        by_cases hj : j.1 < p
        · let E : Matrix (Fin p) (Fin k) K := Matrix.single ⟨j.1, hj⟩ a 1
          have h0 := hpair0 (0, E)
          change Matrix.trace (pad Y * 0) + Matrix.trace (pad E * X) = 0 at h0
          rw [Matrix.mul_zero, trace_zero, zero_add] at h0
          change ∑ r : Fin q, (pad E * X) r r = 0 at h0
          have hsum : ∑ r : Fin q, (pad E * X) r r = X a j := by
            rw [Finset.sum_eq_single j]
            · simp only [Matrix.mul_apply, pad, LinearMap.coe_mk, AddHom.coe_mk, of_apply,
                hj, ↓reduceDIte, E, Matrix.single_apply]
              rw [Finset.sum_eq_single a]
              · simp
              · intro b _ hba; simp [hba.symm]
              · intro ha; exact absurd (Finset.mem_univ a) ha
            · intro r _ hrj
              simp only [Matrix.mul_apply, pad, LinearMap.coe_mk, AddHom.coe_mk, of_apply,
                E, Matrix.single_apply]
              refine Finset.sum_eq_zero fun b _ ↦ ?_
              by_cases hr : r.1 < p
              · simp only [hr, ↓reduceDIte]
                have hne : j.1 ≠ r.1 := fun heq ↦ hrj (Fin.ext heq.symm)
                simp [hne]
              · simp [hr]
            · intro hj'; exact absurd (Finset.mem_univ j) hj'
          rw [hsum] at h0
          exact h0
        · have ht : j.1 - p < q - p := by omega
          have h0 := congrArg (fun M : Matrix (Fin k) (Fin (q - p)) K ↦ M a ⟨j.1 - p, ht⟩) hproj
          simp only [projX, LinearMap.coe_mk, AddHom.coe_mk, of_apply, Matrix.zero_apply] at h0
          have hj_eq : (⟨p + (j.1 - p), by omega⟩ : Fin q) = j := by ext; simp; omega
          simpa [hj_eq] using h0
      · ext a j
        let E : Matrix (Fin k) (Fin q) K := Matrix.single j (Fin.castLE hpq a) 1
        have h0 := hpair0 (E, 0)
        change Matrix.trace (pad Y * E) + Matrix.trace (pad 0 * X) = 0 at h0
        rw [map_zero, Matrix.zero_mul, trace_zero, add_zero] at h0
        change ∑ r : Fin q, (pad Y * E) r r = 0 at h0
        have hsum : ∑ r : Fin q, (pad Y * E) r r = Y a j := by
          rw [Finset.sum_eq_single (Fin.castLE hpq a)]
          · simp only [Matrix.mul_apply, pad, LinearMap.coe_mk, AddHom.coe_mk, of_apply,
              Fin.val_castLE, a.2, ↓reduceDIte, E, Matrix.single_apply]
            rw [Finset.sum_eq_single j]
            · simp
            · intro b _ hbj; simp [hbj.symm]
            · intro hj; exact absurd (Finset.mem_univ j) hj
          · intro r _ hra
            simp only [Matrix.mul_apply, E, Matrix.single_apply]
            refine Finset.sum_eq_zero fun b _ ↦ ?_
            simp [hra.symm]
          · intro ha'; exact absurd (Finset.mem_univ _) ha'
        rw [hsum] at h0
        exact h0
    calc
      finrank K (LinearMap.ker L)
        ≤ finrank K (Matrix (Fin k) (Fin (q - p)) K) :=
          LinearMap.finrank_le_finrank_of_injective hprojX_inj
      _ = k * (q - p) := by
          rw [Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin, Module.finrank_self,
            mul_one]
  have hrn_L : finrank K (LinearMap.range L) + finrank K (LinearMap.ker L) = finrank K W :=
    L.finrank_range_add_finrank_ker
  have hrange_le : finrank K (LinearMap.range L) ≤ finrank K (V ⧸ W) := by
    calc
      finrank K (LinearMap.range L)
        ≤ finrank K (Module.Dual K (V ⧸ W)) := Submodule.finrank_le _
      _ = finrank K (V ⧸ W) := Subspace.dual_finrank_eq
  have hquot : finrank K (V ⧸ W) + finrank K W = finrank K V :=
    Submodule.finrank_quotient_add_finrank W
  have hV_dim : finrank K V = k * q + p * k := by
    rw [Module.finrank_prod, Module.finrank_matrix, Module.finrank_matrix,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Module.finrank_self, mul_one, mul_one]
  have hmul_sub : k * (q - p) + p * k = k * q := by
    rw [mul_comm p k, ← mul_add, Nat.sub_add_cancel hpq]
  omega

/-! ### Flanders's theorem on bounded-rank subspaces -/

private lemma finrank_le_of_forall_rank_le_fin {K : Type*} [Field K] [Infinite K]
    {m n r : ℕ} (hmn : m ≤ n) (S : Submodule K (Matrix (Fin m) (Fin n) K))
    (hr : ∀ A ∈ S, A.rank ≤ r) :
    finrank K S ≤ r * n := by
  classical
  let ranks : Finset ℕ := (Finset.range (r + 1)).filter fun k ↦ ∃ A ∈ S, A.rank = k
  have h0_mem : 0 ∈ ranks :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ r), 0, S.zero_mem, rank_zero⟩
  let k : ℕ := ranks.max' ⟨0, h0_mem⟩
  have hk_mem : k ∈ ranks := Finset.max'_mem ranks ⟨0, h0_mem⟩
  obtain ⟨A, hA_mem, hA_rank⟩ := (Finset.mem_filter.mp hk_mem).2
  have hk_le_r : k ≤ r := hA_rank ▸ hr A hA_mem
  have hk_le_m : k ≤ m := hA_rank ▸ A.rank_le_height
  have hk_le_n : k ≤ n := hA_rank ▸ A.rank_le_width
  have hS_le_k : ∀ B ∈ S, B.rank ≤ k := fun B hB ↦ by
    have hmem : B.rank ∈ ranks :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hr B hB)), B, hB, rfl⟩
    exact Finset.le_max' ranks B.rank hmem
  obtain ⟨X, Y, ⟨uX, rfl⟩, ⟨uY, rfl⟩, hXY⟩ := exists_isUnit_mul_mul_eq_rankNormalForm A
  let equiv : Matrix (Fin m) (Fin n) K ≃ₗ[K] Matrix (Fin m) (Fin n) K :=
    { toFun := fun M ↦ uX.val * M * uY.val
      invFun := fun M ↦ uX⁻¹.val * M * uY⁻¹.val
      map_add' := fun M₁ M₂ ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c M ↦ by simp [Matrix.mul_smul, Matrix.smul_mul]
      left_inv := fun M ↦ by
        dsimp only
        rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          Matrix.mul_one, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
          Matrix.one_mul]
      right_inv := fun M ↦ by
        dsimp only
        rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
          Matrix.mul_one, ← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          Matrix.one_mul] }
  let S' : Submodule K (Matrix (Fin m) (Fin n) K) := S.map equiv.toLinearMap
  have hS'_finrank : finrank K S' = finrank K S := equiv.finrank_map_eq S
  have hRNF_mem : rankNormalForm K m n k ∈ S' := by
    rw [← hA_rank, ← hXY]
    exact Submodule.mem_map_of_mem hA_mem
  have hS'_rank_le : ∀ B ∈ S', B.rank ≤ k := by
    rintro _ ⟨M, hM, rfl⟩
    change (uX.val * M * uY.val).rank ≤ k
    rw [rank_mul_right_of_isUnit _ uY.isUnit, rank_mul_left_of_isUnit uX.isUnit]
    exact hS_le_k M hM
  have hS'_bot_right : ∀ B ∈ S', ∀ (i : Fin (m - k)) (j : Fin (n - k)),
      B ⟨k + i.1, by omega⟩ ⟨k + j.1, by omega⟩ = 0 := fun B hB i j ↦
    block_bottom_right_eq_zero hk_le_m hk_le_n B
      (fun t ↦ hS'_rank_le _ (S'.add_mem (S'.smul_mem t hRNF_mem) hB)) i j
  have hS'_off_mul : ∀ B ∈ S', ∀ (i : Fin (m - k)) (j : Fin (n - k)),
      ∑ a : Fin k, B ⟨k + i.1, by omega⟩ (Fin.castLE hk_le_n a) *
        B (Fin.castLE hk_le_m a) ⟨k + j.1, by omega⟩ = 0 := fun B hB i j ↦
    block_off_diag_mul_eq_zero hk_le_m hk_le_n B
      (fun t ↦ hS'_rank_le _ (S'.add_mem (S'.smul_mem t hRNF_mem) hB)) i j
  let φ : S' →ₗ[K]
      Matrix (Fin k) (Fin k) K ×
        (Matrix (Fin k) (Fin (n - k)) K × Matrix (Fin (m - k)) (Fin k) K) :=
    { toFun := fun B ↦
        (Matrix.of fun a b ↦ B.1 (Fin.castLE hk_le_m a) (Fin.castLE hk_le_n b),
          (Matrix.of fun a j ↦ B.1 (Fin.castLE hk_le_m a) ⟨k + j.1, by omega⟩,
            Matrix.of fun i b ↦ B.1 ⟨k + i.1, by omega⟩ (Fin.castLE hk_le_n b)))
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp }
  have hφ_inj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨B, hB⟩ hker
    rw [LinearMap.mem_ker] at hker
    apply Subtype.ext
    ext i j
    by_cases hi : i.1 < k
    · by_cases hj : j.1 < k
      · have h0 := congrArg (fun p ↦ p.1 ⟨i.1, hi⟩ ⟨j.1, hj⟩) hker
        simpa [φ] using h0
      · have h0 := congrArg (fun p ↦ p.2.1 ⟨i.1, hi⟩ ⟨j.1 - k, by omega⟩) hker
        simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, of_apply, Prod.snd_zero, Prod.fst_zero,
          Matrix.zero_apply] at h0
        have hi_eq : Fin.castLE hk_le_m ⟨i.1, hi⟩ = i := Fin.ext rfl
        have hj_eq : (⟨k + (j.1 - k), by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
        simpa [hi_eq, hj_eq] using h0
    · by_cases hj : j.1 < k
      · have h0 := congrArg (fun p ↦ p.2.2 ⟨i.1 - k, by omega⟩ ⟨j.1, hj⟩) hker
        simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, of_apply, Prod.snd_zero,
          Matrix.zero_apply] at h0
        have hi_eq : (⟨k + (i.1 - k), by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
        have hj_eq : Fin.castLE hk_le_n ⟨j.1, hj⟩ = j := Fin.ext rfl
        simpa [hi_eq, hj_eq] using h0
      · have h0 := hS'_bot_right B hB ⟨i.1 - k, by omega⟩ ⟨j.1 - k, by omega⟩
        have hi_eq : (⟨k + (i.1 - k), by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
        have hj_eq : (⟨k + (j.1 - k), by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
        simpa [hi_eq, hj_eq] using h0
  let ψ : S' →ₗ[K] Matrix (Fin k) (Fin (n - k)) K × Matrix (Fin (m - k)) (Fin k) K :=
    (LinearMap.snd K _ _).comp φ
  let W : Submodule K (Matrix (Fin k) (Fin (n - k)) K × Matrix (Fin (m - k)) (Fin k) K) :=
    LinearMap.range ψ
  have hW_iso : ∀ w₁ ∈ W, ∀ w₂ ∈ W,
      ∀ i : Fin (m - k), ∀ j : Fin (n - k),
        (w₁.2 * w₂.1 + w₂.2 * w₁.1) i j = 0 := by
    rintro _ ⟨⟨B, hB⟩, rfl⟩ _ ⟨⟨C, hC⟩, rfl⟩ i j
    have hBC := hS'_off_mul (B + C) (S'.add_mem hB hC) i j
    have hB0 := hS'_off_mul B hB i j
    have hC0 := hS'_off_mul C hC i j
    have hexpand :
        (∑ a : Fin k, (B + C) ⟨k + i.1, by omega⟩ (Fin.castLE hk_le_n a) *
            (B + C) (Fin.castLE hk_le_m a) ⟨k + j.1, by omega⟩) =
          (∑ a : Fin k, B ⟨k + i.1, by omega⟩ (Fin.castLE hk_le_n a) *
              B (Fin.castLE hk_le_m a) ⟨k + j.1, by omega⟩) +
          (∑ a : Fin k, C ⟨k + i.1, by omega⟩ (Fin.castLE hk_le_n a) *
              C (Fin.castLE hk_le_m a) ⟨k + j.1, by omega⟩) +
          ((ψ ⟨B, hB⟩).2 * (ψ ⟨C, hC⟩).1 + (ψ ⟨C, hC⟩).2 * (ψ ⟨B, hB⟩).1) i j := by
      simp only [Matrix.add_apply, Matrix.mul_apply, ψ, φ, LinearMap.comp_apply,
        LinearMap.snd_apply, LinearMap.coe_mk, AddHom.coe_mk, of_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      ring
    rw [hexpand, hB0, hC0, zero_add, zero_add] at hBC
    exact hBC
  have hW_le : finrank K W ≤ k * (n - k) :=
    finrank_le_of_trace_pairing_zero W (Nat.sub_le_sub_right hmn k) hW_iso
  have hker_ψ_le : finrank K (LinearMap.ker ψ) ≤ k * k := by
    let π : LinearMap.ker ψ →ₗ[K] Matrix (Fin k) (Fin k) K :=
      ((LinearMap.fst K _ _).comp φ).comp (LinearMap.ker ψ).subtype
    have hπ_inj : Function.Injective π := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      rintro ⟨x, hxψ⟩ hxπ
      rw [LinearMap.mem_ker] at hxψ hxπ
      apply Subtype.ext
      apply hφ_inj
      simp only [Submodule.coe_zero, map_zero]
      exact Prod.ext hxπ hxψ
    calc
      finrank K (LinearMap.ker ψ)
        ≤ finrank K (Matrix (Fin k) (Fin k) K) :=
          LinearMap.finrank_le_finrank_of_injective hπ_inj
      _ = k * k := by rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one]
  have hrn_ψ : finrank K W + finrank K (LinearMap.ker ψ) = finrank K S' :=
    ψ.finrank_range_add_finrank_ker
  calc
    finrank K S = finrank K S' := hS'_finrank.symm
    _ = finrank K W + finrank K (LinearMap.ker ψ) := hrn_ψ.symm
    _ ≤ k * (n - k) + k * k := Nat.add_le_add hW_le hker_ψ_le
    _ = k * n := by rw [← mul_add, Nat.sub_add_cancel hk_le_n]
    _ ≤ r * n := Nat.mul_le_mul_right n hk_le_r

/-- **Flanders's theorem** (1962): over an infinite field $K$, every linear subspace $S$ of
$m \times n$ matrices whose elements all have rank at most $r$ satisfies
$\dim_K S \le r \cdot \max(|m|, |n|)$. -/
theorem finrank_le_of_forall_rank_le {m n K : Type*} [Fintype m] [Fintype n]
    [Field K] [Infinite K] (r : ℕ) (S : Submodule K (Matrix m n K))
    (hr : ∀ A ∈ S, A.rank ≤ r) :
    finrank K S ≤ r * max (Fintype.card m) (Fintype.card n) := by
  let em : m ≃ Fin (Fintype.card m) := Fintype.equivFin m
  let en : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let e : Matrix m n K ≃ₗ[K] Matrix (Fin (Fintype.card m)) (Fin (Fintype.card n)) K :=
    Matrix.reindexLinearEquiv K K em en
  let S₁ : Submodule K (Matrix (Fin (Fintype.card m)) (Fin (Fintype.card n)) K) :=
    S.map e.toLinearMap
  have hS₁_rank : ∀ A ∈ S₁, A.rank ≤ r := by
    rintro _ ⟨M, hM, rfl⟩
    change (M.reindex em en).rank ≤ r
    rw [rank_reindex]
    exact hr M hM
  have hS₁_dim : finrank K S = finrank K S₁ := (e.finrank_map_eq S).symm
  rw [hS₁_dim]
  by_cases hmn : Fintype.card m ≤ Fintype.card n
  · rw [max_eq_right hmn]
    exact finrank_le_of_forall_rank_le_fin hmn S₁ hS₁_rank
  · have hnm : Fintype.card n ≤ Fintype.card m := Nat.le_of_not_le hmn
    rw [max_eq_left hnm]
    let tr : Matrix (Fin (Fintype.card m)) (Fin (Fintype.card n)) K ≃ₗ[K]
        Matrix (Fin (Fintype.card n)) (Fin (Fintype.card m)) K :=
      Matrix.transposeLinearEquiv (Fin (Fintype.card m)) (Fin (Fintype.card n)) K K
    let S₂ := S₁.map tr.toLinearMap
    rw [← tr.finrank_map_eq S₁]
    exact finrank_le_of_forall_rank_le_fin hnm S₂ (by
      rintro _ ⟨M, hM, rfl⟩
      change Mᵀ.rank ≤ r
      rw [rank_transpose]
      exact hS₁_rank M hM)

/-! ### Dieudonné's theorem on subspaces of singular matrices -/

/-- **Dieudonné's theorem** (1949, determinant form): over an infinite field $K$, every linear
subspace $S$ of $n \times n$ matrices consisting exclusively of matrices with determinant $0$
satisfies $\dim_K S \le |n|(|n| - 1)$. -/
theorem finrank_le_of_forall_det_eq_zero {n K : Type*} [Fintype n] [DecidableEq n]
    [Field K] [Infinite K] (S : Submodule K (Matrix n n K))
    (hdet : ∀ A ∈ S, A.det = 0) :
    finrank K S ≤ Fintype.card n * (Fintype.card n - 1) := by
  by_cases hn : Fintype.card n = 0
  · have : IsEmpty n := Fintype.card_eq_zero_iff.mp hn
    have hS : S = ⊥ := Subsingleton.elim _ _
    simp [hS]
  · have hrank : ∀ A ∈ S, A.rank ≤ Fintype.card n - 1 := fun A hA ↦ by
      have hle : A.rank ≤ Fintype.card n := A.rank_le_card_height
      have hne : A.rank ≠ Fintype.card n := fun heq ↦ by
        have hrk : A.rank + finrank K (LinearMap.ker A.mulVecLin) = Fintype.card n := by
          simpa [Matrix.rank, Module.finrank_fintype_fun_eq_card] using
            A.mulVecLin.finrank_range_add_finrank_ker
        have hker0 : finrank K (LinearMap.ker A.mulVecLin) = 0 := by omega
        have hinj : Function.Injective A.mulVec := by
          change Function.Injective A.mulVecLin
          rw [← LinearMap.ker_eq_bot]
          exact Submodule.finrank_eq_zero.mp hker0
        have hunit : IsUnit A := mulVec_injective_iff_isUnit.mp hinj
        have hdet_ne : A.det ≠ 0 := isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det A).mp hunit)
        exact hdet_ne (hdet A hA)
      omega
    have hbound := finrank_le_of_forall_rank_le (Fintype.card n - 1) S hrank
    simpa [max_self, mul_comm] using hbound

/-- **Dieudonné's theorem** (1949, non-unit form): over an infinite field $K$, every linear
subspace $S$ of $n \times n$ matrices containing no invertible matrix satisfies
$\dim_K S \le |n|(|n| - 1)$. -/
theorem finrank_le_of_forall_not_isUnit {n K : Type*} [Fintype n] [DecidableEq n]
    [Field K] [Infinite K] (S : Submodule K (Matrix n n K))
    (hunit : ∀ A ∈ S, ¬ IsUnit A) :
    finrank K S ≤ Fintype.card n * (Fintype.card n - 1) := by
  exact finrank_le_of_forall_det_eq_zero S fun A hA ↦ by
    by_contra h0
    exact hunit A hA ((isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr h0))

/-! ### Sharpness and non-vacuity witnesses -/

/-- Sharpness witness for Flanders's theorem: over any field $K$, for $r \le \min(m, n)$, there
exists a linear subspace of $m \times n$ matrices of rank at most $r$ whose dimension equals
$r \cdot \max(m, n)$. -/
theorem exists_rank_le_subspace_finrank_eq (K : Type*) [Field K] {m n r : ℕ}
    (hr : r ≤ min m n) :
    ∃ S : Submodule K (Matrix (Fin m) (Fin n) K),
      (∀ A ∈ S, A.rank ≤ r) ∧ finrank K S = r * max m n := by
  have hrm : r ≤ m := le_trans hr (min_le_left m n)
  have hrn : r ≤ n := le_trans hr (min_le_right m n)
  by_cases hmn : m ≤ n
  · rw [max_eq_right hmn]
    let f : Matrix (Fin r) (Fin n) K →ₗ[K] Matrix (Fin m) (Fin n) K :=
      { toFun := fun M ↦ Matrix.of fun i j ↦ if hi : i.1 < r then M ⟨i.1, hi⟩ j else 0
        map_add' := fun _ _ ↦ by ext i j; by_cases hi : i.1 < r <;> simp [hi]
        map_smul' := fun _ _ ↦ by ext i j; by_cases hi : i.1 < r <;> simp [hi] }
    have hf_inj : Function.Injective f := by
      intro M₁ M₂ h
      ext i j
      have hij := congrArg (fun M : Matrix (Fin m) (Fin n) K ↦ M (Fin.castLE hrm i) j) h
      simpa [f, i.2] using hij
    refine ⟨LinearMap.range f, ?_, ?_⟩
    · rintro _ ⟨M, rfl⟩
      let s : Finset (Fin m) := Finset.univ.image (Fin.castLE hrm)
      have hcard : s.card = r := by
        rw [Finset.card_image_of_injective _ (Fin.castLE_injective hrm), Finset.card_univ,
          Fintype.card_fin]
      refine (rank_le_card_of_support_subset (f M) s fun i hi ↦ ?_).trans hcard.le
      rw [Function.mem_support] at hi
      by_cases hlt : i.1 < r
      · exact Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨⟨i.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      · exact absurd (by ext j; simp [f, hlt]) hi
    · rw [LinearMap.finrank_range_of_inj hf_inj, Module.finrank_matrix, Fintype.card_fin,
        Fintype.card_fin, Module.finrank_self, mul_one]
  · have hnm : n ≤ m := Nat.le_of_not_le hmn
    rw [max_eq_left hnm]
    let f : Matrix (Fin m) (Fin r) K →ₗ[K] Matrix (Fin m) (Fin n) K :=
      { toFun := fun M ↦ Matrix.of fun i j ↦ if hj : j.1 < r then M i ⟨j.1, hj⟩ else 0
        map_add' := fun _ _ ↦ by ext i j; by_cases hj : j.1 < r <;> simp [hj]
        map_smul' := fun _ _ ↦ by ext i j; by_cases hj : j.1 < r <;> simp [hj] }
    have hf_inj : Function.Injective f := by
      intro M₁ M₂ h
      ext i j
      have hij := congrArg (fun M : Matrix (Fin m) (Fin n) K ↦ M i (Fin.castLE hrn j)) h
      simpa [f, j.2] using hij
    refine ⟨LinearMap.range f, ?_, ?_⟩
    · rintro _ ⟨M, rfl⟩
      rw [← rank_transpose]
      let s : Finset (Fin n) := Finset.univ.image (Fin.castLE hrn)
      have hcard : s.card = r := by
        rw [Finset.card_image_of_injective _ (Fin.castLE_injective hrn), Finset.card_univ,
          Fintype.card_fin]
      refine (rank_le_card_of_support_subset (f M)ᵀ s fun j hj ↦ ?_).trans hcard.le
      rw [Function.mem_support] at hj
      by_cases hlt : j.1 < r
      · exact Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      · exact absurd (by ext i; simp [f, hlt]) hj
    · rw [LinearMap.finrank_range_of_inj hf_inj, Module.finrank_matrix, Fintype.card_fin,
        Fintype.card_fin, Module.finrank_self, mul_one, mul_comm]

/-- Sharpness witness for Dieudonné's theorem: over any field $K$ and any $m \ge 1$, the subspace
$\{A \in M_{m \times m}(K) \mid \forall i,\; A_{i,0} = 0\}$ consists of singular matrices and has
dimension $m(m - 1)$. -/
theorem exists_singular_subspace_finrank_eq (K : Type*) [Field K] {m : ℕ} (hm : 1 ≤ m) :
    ∃ S : Submodule K (Matrix (Fin m) (Fin m) K),
      (∀ A ∈ S, A.det = 0) ∧ finrank K S = m * (m - 1) := by
  let S : Submodule K (Matrix (Fin m) (Fin m) K) :=
    { carrier := {A | ∀ i : Fin m, A i ⟨0, hm⟩ = 0}
      zero_mem' := fun _ ↦ rfl
      add_mem' := fun hA hB i ↦ by simp [hA i, hB i]
      smul_mem' := fun c _ hA i ↦ by simp [hA i] }
  refine ⟨S, fun A hA ↦ det_eq_zero_of_column_eq_zero ⟨0, hm⟩ hA, ?_⟩
  let e : S ≃ₗ[K] Matrix (Fin m) (Fin (m - 1)) K :=
    { toFun := fun A ↦ Matrix.of fun i j ↦ A.1 i ⟨j.1 + 1, by omega⟩
      invFun := fun M ↦
        ⟨Matrix.of fun i j ↦ if hj : j.1 = 0 then 0 else M i ⟨j.1 - 1, by omega⟩,
          fun i ↦ by simp⟩
      map_add' := fun _ _ ↦ by ext i j; simp
      map_smul' := fun _ _ ↦ by ext i j; simp
      left_inv := fun ⟨A, hA⟩ ↦ by
        apply Subtype.ext
        ext i j
        by_cases hj : j.1 = 0
        · simp only [of_apply, hj, ↓reduceDIte]
          have hj0 : j = ⟨0, hm⟩ := Fin.ext hj
          rw [hj0, hA i]
        · simp only [of_apply, hj, ↓reduceDIte]
          congr 1; ext; simp; omega
      right_inv := fun M ↦ by
        ext i j
        simp }
  rw [e.finrank_eq, Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin, Module.finrank_self,
    mul_one]

/-- Non-vacuity witness: over any field $K$ and any $m \ge 1$, the full matrix space
$\top \le M_{m \times m}(K)$ has dimension strictly greater than $m(m - 1)$. -/
theorem lt_finrank_top_matrix (K : Type*) [Field K] {m : ℕ} (hm : 1 ≤ m) :
    m * (m - 1) < finrank K (⊤ : Submodule K (Matrix (Fin m) (Fin m) K)) := by
  rw [finrank_top, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one]
  have h : m * (m - 1) + m = m * m := by
    rw [← mul_add_one, Nat.sub_add_cancel hm]
  omega

end Matrix
