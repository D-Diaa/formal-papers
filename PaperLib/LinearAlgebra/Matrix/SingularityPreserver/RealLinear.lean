module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import PaperLib.LinearAlgebra.Matrix.SingularityPreserver.Frobenius
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection

/-!
# Real-Linear and Complex-Linear Singularity Preservers on Complex Matrix Algebras

This module proves the bijective real-linear singularity-preserver theorem on `Matrix n n ℂ`
(Fošner–Šemrl 2005; single-block specialization of Kuzma–Stefanović 2026) and derives the
`ℂ`-linear Frobenius singularity-preserver theorem as a corollary, together with a `2 × 2`
example (the conjugate transpose) and a `1 × 1` counterexample showing that `2 ≤ Fintype.card n`
cannot be dropped.

## Main declarations

- `Matrix.exists_eq_mul_map_mul_or_transpose_of_det_eq_zero`: `ℝ`-linear bijective
  singularity-preserver classification on `Matrix n n ℂ` (`2 ≤ Fintype.card n`), yielding
  invertible `X, Y` and `σ ∈ {RingHom.id ℂ, starRingEnd ℂ}`.
- `Matrix.exists_eq_mul_mul_or_transpose_of_linearEquiv_det_eq_zero`: `ℂ`-linear Frobenius
  singularity-preserver theorem on `Matrix n n ℂ` (`2 ≤ Fintype.card n`).
- `Matrix.exists_realLinearEquiv_preserves_det_zero_not_standard_fin_one`: `1 × 1` counterexample
  (`a ↦ 2 * a + star a`) showing `2 ≤ Fintype.card n` is essential.
- `Matrix.exists_realLinearEquiv_conjTranspose_preserves_det_zero_fin_two`: `2 × 2` example
  (`A ↦ (A.map (starRingEnd ℂ))ᵀ`) showing that neither conjugation nor transposition can be
  omitted.
-/

public section

namespace Matrix

open Polynomial
open scoped Pointwise

section DeterminantFactorization

variable {n : Type*} [Fintype n] [DecidableEq n]

private def singleRowMatrix {S : Type*} [Zero S] (k : n) (w : n → S) : Matrix n n S :=
  of fun a b ↦ if a = k then w b else 0

omit [Fintype n] in
private lemma singleRowMatrix_apply {S : Type*} [Zero S] (k : n) (w : n → S) (a b : n) :
    singleRowMatrix k w a b = if a = k then w b else 0 := rfl

private lemma updateRow_eq_sum_singleRowMatrix {S : Type*} [AddCommMonoid S]
    (A : Matrix n n S) (i : n) (w : n → S) :
    A.updateRow i w = ∑ k ∈ Finset.univ.erase i, singleRowMatrix k (A k) + singleRowMatrix i w := by
  ext a b; rw [Matrix.add_apply, Matrix.sum_apply]
  by_cases ha : a = i
  · subst ha; simp only [updateRow_self, singleRowMatrix_apply, ↓reduceIte]
    rw [Finset.sum_eq_zero (fun k hk ↦ by simp [(Finset.ne_of_mem_erase hk).symm]), zero_add]
  · simp only [updateRow_ne ha, singleRowMatrix_apply, ha, ↓reduceIte, add_zero]
    rw [Finset.sum_eq_single a]
    · simp
    · intro k _ hka; simp [hka.symm]
    · exact fun h ↦ absurd (Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩) h

private lemma infinite_range_ofReal : (Set.range Complex.ofReal).Infinite :=
  Set.infinite_range_of_injective Complex.ofReal_injective

/-- If `Ψ : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ` maps matrices with a zero row to singular matrices,
then `A ↦ (Ψ A).det` is `ℝ`-linear in each row of `A`. -/
private lemma det_map_updateRow_linear (Ψ : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ)
    (hzero : ∀ B : Matrix n n ℂ, (∃ k : n, B k = 0) → (Ψ B).det = 0)
    (A : Matrix n n ℂ) (i : n) (r : ℝ) (u v : n → ℂ) :
    (Ψ (A.updateRow i (r • u + v))).det =
      (r : ℂ) * (Ψ (A.updateRow i u)).det + (Ψ (A.updateRow i v)).det := by
  let Xv : (n ⊕ Unit) → MvPolynomial (n ⊕ Unit) ℂ := MvPolynomial.X
  let Cv : ℂ →+* MvPolynomial (n ⊕ Unit) ℂ := MvPolynomial.C
  let M : Matrix n n (MvPolynomial (n ⊕ Unit) ℂ) :=
    ∑ k ∈ Finset.univ.erase i, Xv (Sum.inl k) • (Ψ (singleRowMatrix k (A k))).map Cv +
    Xv (Sum.inl i) • (Ψ (singleRowMatrix i u)).map Cv +
    Xv (Sum.inr ()) • (Ψ (singleRowMatrix i v)).map Cv
  let P : MvPolynomial (n ⊕ Unit) ℂ := M.det
  have hP_eval_real : ∀ x : n ⊕ Unit → ℝ,
      MvPolynomial.eval (fun y ↦ (x y : ℂ)) P =
        (Ψ (∑ k ∈ Finset.univ.erase i, x (Sum.inl k) • singleRowMatrix k (A k) +
            x (Sum.inl i) • singleRowMatrix i u +
            x (Sum.inr ()) • singleRowMatrix i v)).det := fun x ↦ by
    have hmap : M.map (MvPolynomial.eval fun y ↦ (x y : ℂ)) =
        Ψ (∑ k ∈ Finset.univ.erase i, x (Sum.inl k) • singleRowMatrix k (A k) +
            x (Sum.inl i) • singleRowMatrix i u +
            x (Sum.inr ()) • singleRowMatrix i v) := by
      ext a b; simp [M, Xv, Cv, map_add, map_sum, Matrix.sum_apply, Complex.real_smul]
    simpa [P, RingHom.map_det] using congrArg det hmap
  have hdeg_entry : ∀ (a b : n) (d : (n ⊕ Unit) →₀ ℕ),
      d ∈ (M a b).support → d.sum (fun _ e ↦ e) = 1 := by
    intro a b d hd
    have hMab : M a b =
        ∑ k ∈ Finset.univ.erase i,
          MvPolynomial.C (Ψ (singleRowMatrix k (A k)) a b) * MvPolynomial.X (Sum.inl k) +
        MvPolynomial.C (Ψ (singleRowMatrix i u) a b) * MvPolynomial.X (Sum.inl i) +
        MvPolynomial.C (Ψ (singleRowMatrix i v) a b) * MvPolynomial.X (Sum.inr ()) := by
      simp [M, Xv, Cv, Matrix.sum_apply, mul_comm]
    rw [hMab] at hd
    have h1 : ∀ {p q : MvPolynomial (n ⊕ Unit) ℂ}, d ∈ (p + q).support →
        d ∈ p.support ∨ d ∈ q.support := fun h ↦ Finset.mem_union.mp (MvPolynomial.support_add h)
    have hCX : ∀ (c : ℂ) (y : n ⊕ Unit),
        d ∈ (MvPolynomial.C c * MvPolynomial.X y).support → d.sum (fun _ e ↦ e) = 1 := by
      intro c y hy; rw [MvPolynomial.C_mul_X_eq_monomial] at hy
      rcases Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hy) with rfl; simp
    rcases h1 hd with hd' | hd_inr
    · rcases h1 hd' with hd_sum | hd_inl
      · obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hd_sum)
        exact hCX _ _ hk
      · exact hCX _ _ hd_inl
    · exact hCX _ _ hd_inr
  have hdeg_P : ∀ d ∈ P.support, d.sum (fun _ e ↦ e) = Fintype.card n := by
    intro d hd; dsimp only [P] at hd; rw [det_apply'] at hd
    obtain ⟨σ, _, hσ⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hd)
    have hσ' : d ∈ (∏ l : n, M (σ l) l).support := by
      have hsmul : ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (n ⊕ Unit) ℂ) * ∏ l : n, M (σ l) l =
          (Equiv.Perm.sign σ : ℤ) • ∏ l : n, M (σ l) l := by rw [zsmul_eq_mul]
      rw [hsmul] at hσ; exact MvPolynomial.support_smul hσ
    clear hd hσ; revert d
    suffices ∀ (s : Finset n) (d : (n ⊕ Unit) →₀ ℕ),
        d ∈ (∏ l ∈ s, M (σ l) l).support → d.sum (fun _ e ↦ e) = s.card from
      fun d hd ↦ by simpa using this Finset.univ d hd
    intro s; induction s using Finset.induction_on with
    | empty =>
      intro d hd; rw [Finset.prod_empty, MvPolynomial.one_def] at hd
      rcases Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd) with rfl; simp
    | @insert l s hls ih =>
      intro d hd; rw [Finset.prod_insert hls] at hd
      obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hd)
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        hdeg_entry _ _ _ hd₁, ih _ hd₂, Finset.card_insert_of_notMem hls, add_comm]
  have hzero_spec : ∀ {d : (n ⊕ Unit) →₀ ℕ} {S : Set (n ⊕ Unit)}, d ∈ P.support →
      (∀ x : n ⊕ Unit → ℝ, (∀ y ∈ S, x y = 0) → MvPolynomial.eval (fun y ↦ (x y : ℂ)) P = 0) →
      ∃ y ∈ S, d y ≠ 0 := by
    intro d S hd hvanish; by_contra! hall0; classical
    let kill : (n ⊕ Unit) → MvPolynomial (n ⊕ Unit) ℂ :=
      fun y ↦ if y ∈ S then 0 else MvPolynomial.X y
    have hkill0 : MvPolynomial.aeval kill P = 0 := by
      refine MvPolynomial.funext_set (fun _ ↦ Set.range Complex.ofReal)
        (fun _ ↦ infinite_range_ofReal) fun z hz ↦ ?_
      choose x hx using fun y ↦ hz y (Set.mem_univ y)
      rcases funext fun y ↦ (hx y).symm with rfl
      let x' : n ⊕ Unit → ℝ := fun y ↦ if y ∈ S then 0 else x y
      have heval : MvPolynomial.eval (fun y ↦ (x y : ℂ)) (MvPolynomial.aeval kill P) =
          MvPolynomial.eval (fun y ↦ (x' y : ℂ)) P := by
        rw [← MvPolynomial.aeval_eq_eval, MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_eq_eval]
        exact congrArg (fun f ↦ MvPolynomial.eval f P)
          (funext fun y ↦ by by_cases hy : y ∈ S <;> simp [kill, x', hy])
      rw [heval, hvanish x' fun y hy ↦ by simp [x', hy], map_zero]
    have hcoeff : (MvPolynomial.aeval kill P).coeff d = P.coeff d := by
      rw [P.as_sum, map_sum, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
      refine Finset.sum_congr rfl fun d' _ ↦ ?_
      rw [MvPolynomial.aeval_monomial]
      by_cases hd' : ∀ y ∈ S, d' y = 0
      · have hprod : d'.prod (fun y e ↦ kill y ^ e) = MvPolynomial.monomial d' 1 := by
          rw [MvPolynomial.monic_monomial_eq]
          refine Finsupp.prod_congr fun y hy ↦ ?_
          have hyS : y ∉ S := fun hS ↦ Finsupp.mem_support_iff.mp hy (hd' y hS)
          simp [kill, hyS]
        rw [hprod, ← MvPolynomial.C_eq_algebraMap, MvPolynomial.C_mul_monomial, mul_one]
      · push Not at hd'; obtain ⟨y₀, hy₀S, hy₀ne⟩ := hd'
        have hprod : d'.prod (fun y e ↦ kill y ^ e) = 0 := by
          rw [Finsupp.prod]
          exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hy₀ne)
            (by simp [kill, hy₀S, zero_pow hy₀ne])
        rw [hprod, mul_zero, AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_monomial]
        simp [show d' ≠ d by intro rfl; exact hy₀ne (hall0 y₀ hy₀S)]
    exact MvPolynomial.mem_support_iff.mp hd (by rw [← hcoeff, hkill0]; simp)
  have hpos_other : ∀ d ∈ P.support, ∀ k ∈ Finset.univ.erase i, 1 ≤ d (Sum.inl k) := by
    intro d hd k hk
    obtain ⟨y, hy, hdy⟩ := hzero_spec (S := {Sum.inl k}) hd fun x hx ↦ by
      rw [hP_eval_real]; refine hzero _ ⟨k, ?_⟩; ext b
      simp [singleRowMatrix_apply, Finset.ne_of_mem_erase hk, hx _ rfl, Matrix.sum_apply]
    rcases Set.mem_singleton_iff.mp hy with rfl; omega
  have hpos_i : ∀ d ∈ P.support, 1 ≤ d (Sum.inl i) + d (Sum.inr ()) := by
    intro d hd
    obtain ⟨y, hy, hdy⟩ := hzero_spec (S := {Sum.inl i, Sum.inr ()}) hd fun x hx ↦ by
      rw [hP_eval_real]; refine hzero _ ⟨i, ?_⟩; ext b
      simp only [hx _ (Set.mem_insert _ _), hx _ (Set.mem_insert_of_mem _ rfl),
        zero_smul, add_zero, Matrix.sum_apply, Pi.zero_apply]
      exact Finset.sum_eq_zero fun k hk ↦ by
        simp [singleRowMatrix_apply, (Finset.ne_of_mem_erase hk).symm]
    rcases hy with rfl | rfl <;> omega
  let d₁ : (n ⊕ Unit) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun
    | Sum.inl _ => 1 | Sum.inr () => 0
  let d₂ : (n ⊕ Unit) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun
    | Sum.inl k => if k = i then 0 else 1 | Sum.inr () => 1
  have hd₁_inl : ∀ k : n, d₁ (Sum.inl k) = 1 := fun _ ↦ rfl
  have hd₁_inr : d₁ (Sum.inr ()) = 0 := rfl
  have hd₂_inl : ∀ k : n, d₂ (Sum.inl k) = if k = i then 0 else 1 := fun _ ↦ rfl
  have hd₂_inr : d₂ (Sum.inr ()) = 1 := rfl
  have hsupp : ∀ d ∈ P.support, d = d₁ ∨ d = d₂ := by
    intro d hd
    have htot : ∑ k ∈ Finset.univ.erase i, d (Sum.inl k) + (d (Sum.inl i) + d (Sum.inr ())) =
        Fintype.card n := by
      have h1 := hdeg_P d hd
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fintype.sum_sum_type, Fintype.univ_punit,
        Finset.sum_singleton, ← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at h1
      change ∑ k ∈ Finset.univ.erase i, d (Sum.inl k) + d (Sum.inl i) + d (Sum.inr ()) =
        Fintype.card n at h1
      omega
    have hle_erase : (Finset.univ.erase i).card ≤ ∑ k ∈ Finset.univ.erase i, d (Sum.inl k) := by
      simpa using Finset.sum_le_sum (fun k hk ↦ hpos_other d hd k hk)
    have hcard_erase : (Finset.univ.erase i).card + 1 = Fintype.card n :=
      Finset.card_erase_add_one (Finset.mem_univ i)
    have hsum_i : d (Sum.inl i) + d (Sum.inr ()) = 1 := by have := hpos_i d hd; omega
    have hsum_eq : ∑ k ∈ Finset.univ.erase i, d (Sum.inl k) = ∑ k ∈ Finset.univ.erase i, 1 := by
      simp only [Finset.sum_const, smul_eq_mul, mul_one]; omega
    have hall_one : ∀ k ∈ Finset.univ.erase i, d (Sum.inl k) = 1 := fun k hk ↦
      ((Finset.sum_eq_sum_iff_of_le (fun k hk ↦ hpos_other d hd k hk)).mp hsum_eq.symm k hk).symm
    rcases Nat.eq_zero_or_pos (d (Sum.inr ())) with hdu0 | hdu_pos
    · left; ext y; rcases y with k | ⟨⟩
      · rw [hd₁_inl]; by_cases hki : k = i
        · subst hki; omega
        · exact hall_one k (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩)
      · rw [hd₁_inr]; exact hdu0
    · right; ext y; rcases y with k | ⟨⟩
      · rw [hd₂_inl]; by_cases hki : k = i
        · subst hki; simp; omega
        · simp [hki, hall_one k (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩)]
      · rw [hd₂_inr]; change d (Sum.inr ()) = 1; omega
  have hd₁_ne_d₂ : d₁ ≠ d₂ := fun h ↦ by
    have := congrArg (fun f ↦ f (Sum.inr ())) h; simp [hd₁_inr, hd₂_inr] at this
  have hP_eq : P = MvPolynomial.monomial d₁ (P.coeff d₁) +
      MvPolynomial.monomial d₂ (P.coeff d₂) := by
    ext d; simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_monomial]
    by_cases hd1 : d = d₁
    · subst hd1; simp [hd₁_ne_d₂.symm]
    · by_cases hd2 : d = d₂
      · subst hd2; simp [hd₁_ne_d₂]
      · have hd0 : P.coeff d = 0 := MvPolynomial.notMem_support_iff.mp fun hmem ↦ by
          rcases hsupp d hmem with rfl | rfl <;> contradiction
        simp [hd0, Ne.symm hd1, Ne.symm hd2]
  have hP_decomp : ∀ x : n ⊕ Unit → ℝ, (∀ k ∈ Finset.univ.erase i, x (Sum.inl k) = 1) →
      MvPolynomial.eval (fun y ↦ (x y : ℂ)) P =
        P.coeff d₁ * (x (Sum.inl i) : ℂ) + P.coeff d₂ * (x (Sum.inr ()) : ℂ) := by
    intro x hx1; conv_lhs => rw [hP_eq]
    rw [map_add, MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
    have hprod₁ : d₁.prod (fun y e ↦ (x y : ℂ) ^ e) = (x (Sum.inl i) : ℂ) := by
      rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fintype.prod_sum_type,
        Fintype.univ_punit, Finset.prod_singleton, hd₁_inr, pow_zero, mul_one,
        ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), hd₁_inl, pow_one,
        Finset.prod_eq_one (fun k hk ↦ by simp [hx1 k hk]), one_mul]
    have hprod₂ : d₂.prod (fun y e ↦ (x y : ℂ) ^ e) = (x (Sum.inr ()) : ℂ) := by
      rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fintype.prod_sum_type,
        Fintype.univ_punit, Finset.prod_singleton, hd₂_inr, pow_one,
        Finset.prod_eq_one (fun k _ ↦ by
          by_cases hki : k = i
          · subst hki; simp [hd₂_inl]
          · simp [hx1 k (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩)]), one_mul]
    rw [hprod₁, hprod₂]
  let mkX (a b : ℝ) : n ⊕ Unit → ℝ := fun
    | Sum.inl k => if k = i then a else 1 | Sum.inr () => b
  have hmkX : ∀ a b, ∀ k ∈ Finset.univ.erase i, mkX a b (Sum.inl k) = 1 := fun a b k hk ↦ by
    simp [mkX, Finset.ne_of_mem_erase hk]
  have hmat : ∀ a b : ℝ,
      ∑ k ∈ Finset.univ.erase i, mkX a b (Sum.inl k) • singleRowMatrix k (A k) +
        mkX a b (Sum.inl i) • singleRowMatrix i u +
        mkX a b (Sum.inr ()) • singleRowMatrix i v =
      A.updateRow i (a • u + b • v) := fun a b ↦ by
    rw [updateRow_eq_sum_singleRowMatrix, add_assoc]; congr 1
    · exact Finset.sum_congr rfl fun k hk ↦ by rw [hmkX a b k hk, one_smul]
    · ext k l; by_cases hki : k = i <;> simp [mkX, singleRowMatrix_apply, hki, Complex.real_smul]
  have h10 := hP_decomp (mkX 1 0) (hmkX 1 0)
  rw [hP_eval_real, hmat 1 0, one_smul, zero_smul, add_zero] at h10
  simp only [mkX, ↓reduceIte, Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero,
    add_zero] at h10
  have h01 := hP_decomp (mkX 0 1) (hmkX 0 1)
  rw [hP_eval_real, hmat 0 1, zero_smul, one_smul, zero_add] at h01
  simp only [mkX, ↓reduceIte, Complex.ofReal_zero, mul_zero, Complex.ofReal_one, mul_one,
    zero_add] at h01
  have hr1 := hP_decomp (mkX r 1) (hmkX r 1)
  rw [hP_eval_real, hmat r 1, one_smul] at hr1
  simp only [mkX, ↓reduceIte, Complex.ofReal_one, mul_one] at hr1
  rw [hr1, ← h10, ← h01, mul_comm]

/-- Left multiplication by a transvection `transvection i j c` (`i ≠ j`) leaves `(Ψ A).det`
invariant whenever `Ψ : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ` preserves singularity. -/
private lemma det_map_transvection_mul (Ψ : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ)
    (hdet0 : ∀ B : Matrix n n ℂ, B.det = 0 → (Ψ B).det = 0)
    {i j : n} (hij : i ≠ j) (c : ℂ) (A : Matrix n n ℂ) :
    (Ψ (transvection i j c * A)).det = (Ψ A).det := by
  have hzero : ∀ B : Matrix n n ℂ, (∃ k : n, B k = 0) → (Ψ B).det = 0 := fun B ⟨k, hk⟩ ↦
    hdet0 B (det_eq_zero_of_row_eq_zero k fun l ↦ congrFun hk l)
  have hmul : transvection i j c * A = A.updateRow i ((1 : ℝ) • (c • A j) + A i) := by
    ext a b; by_cases ha : a = i
    · subst ha; simp [one_smul, add_comm]
    · simp [ha]
  have hdep : (A.updateRow i (c • A j)).det = 0 := by
    rw [det_updateRow_smul, det_updateRow_eq_zero hij.symm, mul_zero]
  rw [hmul, det_map_updateRow_linear Ψ hzero A i 1 (c • A j) (A i),
    Complex.ofReal_one, one_mul, hdet0 _ hdep, zero_add, updateRow_eq_self]

/-- Left multiplication by any `S : SpecialLinearGroup n ℂ` leaves `(Ψ A).det` invariant. -/
private lemma det_map_specialLinearGroup_mul (Ψ : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ)
    (hdet0 : ∀ B : Matrix n n ℂ, B.det = 0 → (Ψ B).det = 0)
    (S : SpecialLinearGroup n ℂ) : ∀ A : Matrix n n ℂ, (Ψ (S.1 * A)).det = (Ψ A).det := by
  let H : Subgroup (SpecialLinearGroup n ℂ) :=
    { carrier := {g | ∀ A : Matrix n n ℂ, (Ψ (g.1 * A)).det = (Ψ A).det}
      one_mem' := fun A ↦ by simp
      mul_mem' := fun {g₁ g₂} hg₁ hg₂ A ↦ by
        rw [SpecialLinearGroup.coe_mul, Matrix.mul_assoc, hg₁, hg₂]
      inv_mem' := fun {g} hg A ↦ by
        have h := hg (g⁻¹.1 * A)
        rw [← Matrix.mul_assoc, ← SpecialLinearGroup.coe_mul, mul_inv_cancel,
          SpecialLinearGroup.coe_one, Matrix.one_mul] at h
        exact h.symm }
  have htop : Subgroup.closure (Set.range (TransvectionStruct.toSpecialLinearGroup :
      TransvectionStruct n ℂ → SpecialLinearGroup n ℂ)) ≤ H := by
    rw [Subgroup.closure_le]; rintro _ ⟨t, rfl⟩ A
    exact det_map_transvection_mul Ψ hdet0 t.hij t.c A
  rw [SpecialLinearGroup.closure_range_toSpecialLinearGroup_eq_top_of_field] at htop
  exact htop (Subgroup.mem_top S)

/-- If `n` is nonempty and `Ψ : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ` satisfies `Ψ 1 = 1` and preserves
singularity, there exists an `ℝ`-linear map `f : ℂ →ₗ[ℝ] ℂ` with `f 1 = 1` such that
`(Ψ A).det = f A.det` for all `A`. -/
private lemma exists_realLinear_det_eq_of_det_eq_zero [Nonempty n]
    (Ψ : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ) (hΨ1 : Ψ 1 = 1)
    (hdet0 : ∀ B : Matrix n n ℂ, B.det = 0 → (Ψ B).det = 0) :
    ∃ f : ℂ →ₗ[ℝ] ℂ, f 1 = 1 ∧ ∀ A : Matrix n n ℂ, (Ψ A).det = f A.det := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  have hzero : ∀ B : Matrix n n ℂ, (∃ k : n, B k = 0) → (Ψ B).det = 0 := fun B ⟨k, hk⟩ ↦
    hdet0 B (det_eq_zero_of_row_eq_zero k fun l ↦ congrFun hk l)
  let D (z : ℂ) : Matrix n n ℂ := (1 : Matrix n n ℂ).updateRow i₀ (z • (1 : Matrix n n ℂ) i₀)
  have hD_diag : ∀ z : ℂ, D z = diagonal (Function.update (fun _ : n ↦ (1 : ℂ)) i₀ z) := by
    intro z; ext a b
    by_cases ha : a = i₀
    · subst ha; by_cases hb : a = b <;> simp [D, Matrix.one_apply, hb]
    · by_cases hb : a = b
      · subst hb; simp [D, ha]
      · simp [D, ha, hb]
  have hD_det : ∀ z : ℂ, (D z).det = z := fun z ↦ by
    rw [hD_diag, det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ i₀)]; simp
  let f : ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun z ↦ (Ψ (D z)).det
      map_add' := fun z w ↦ by
        simpa [D, one_smul, add_smul] using det_map_updateRow_linear Ψ hzero 1 i₀ 1
          (z • (1 : Matrix n n ℂ) i₀) (w • (1 : Matrix n n ℂ) i₀)
      map_smul' := fun r z ↦ by
        have h := det_map_updateRow_linear Ψ hzero 1 i₀ r (z • (1 : Matrix n n ℂ) i₀) 0
        have h0 : (Ψ ((1 : Matrix n n ℂ).updateRow i₀ 0)).det = 0 := hzero _ ⟨i₀, by simp⟩
        rw [add_zero, h0, add_zero, show r • (z • (1 : Matrix n n ℂ) i₀) =
          (r • z) • (1 : Matrix n n ℂ) i₀ by ext b; simp [Complex.real_smul, mul_assoc]] at h
        simpa [D, Complex.real_smul] using h }
  refine ⟨f, ?_, fun A ↦ ?_⟩
  · change (Ψ (D 1)).det = 1
    rw [show D 1 = 1 by simp [D, one_smul, updateRow_eq_self], hΨ1, det_one]
  · by_cases hA : A.det = 0
    · rw [hA, map_zero, hdet0 A hA]
    · let S : SpecialLinearGroup n ℂ :=
        ⟨A * D A.det⁻¹, by rw [det_mul, hD_det, mul_inv_cancel₀ hA]⟩
      have hSD : S.1 * D A.det = A := by
        change A * D A.det⁻¹ * D A.det = A
        rw [Matrix.mul_assoc, hD_diag, hD_diag, diagonal_mul_diagonal]
        have hmul : (fun k ↦ Function.update (fun _ : n ↦ (1 : ℂ)) i₀ A.det⁻¹ k *
            Function.update (fun _ : n ↦ (1 : ℂ)) i₀ A.det k) = fun _ ↦ 1 := by
          ext k; by_cases hk : k = i₀
          · subst hk; simp [inv_mul_cancel₀ hA]
          · simp [hk]
        rw [hmul, diagonal_one, Matrix.mul_one]
      conv_lhs => rw [← hSD]
      rw [det_map_specialLinearGroup_mul Ψ hdet0 S (D A.det)]; rfl

end DeterminantFactorization

section ComplexLinearReduction

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- If `2 ≤ Fintype.card n` and `Ψ : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ` satisfies `Ψ 1 = 1` and
`(Ψ A).det = f A.det` for an `ℝ`-linear map `f : ℂ →ₗ[ℝ] ℂ` with `f 1 = 1`, then there exists a
`ℂ`-linear map `T : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ` with `T 1 = 1` and `∀ B, (T B).det = B.det`
such that either `∀ A, Ψ A = T A` or `∀ A, Ψ A = T (A.map star)`. -/
private lemma exists_complexLinear_or_conj_of_det_eq_realLinear (hn : 2 ≤ Fintype.card n)
    (Ψ : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ) (hΨ1 : Ψ 1 = 1)
    (f : ℂ →ₗ[ℝ] ℂ) (hf1 : f 1 = 1) (hdet : ∀ A : Matrix n n ℂ, (Ψ A).det = f A.det) :
    ∃ T : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ,
      T 1 = 1 ∧ (∀ B : Matrix n n ℂ, (T B).det = B.det) ∧
      ((∀ A : Matrix n n ℂ, Ψ A = T A) ∨ (∀ A : Matrix n n ℂ, Ψ A = T (A.map star))) := by
  let c : ℂ := f Complex.I
  let α : ℂ := (1 - Complex.I * c) / 2
  let β : ℂ := (1 + Complex.I * c) / 2
  have hαβ_sum : α + β = 1 := by simp [α, β]; ring
  have hf_decomp : ∀ z : ℂ, f z = α * z + β * star z := fun z ↦ by
    conv_lhs => rw [show z = z.re • (1 : ℂ) + z.im • Complex.I by
      simp [Complex.real_smul, Complex.re_add_im]]
    rw [map_add, map_smul, map_smul, hf1]
    apply Complex.ext <;> simp [α, β, c, Complex.real_smul] <;> ring
  let mkLin (z₀ : ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
    { toFun := fun B ↦ ∑ i : n, ∑ j : n, B i j • Ψ (single i j z₀)
      map_add' := fun B₁ B₂ ↦ by simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun z B ↦ by
        simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  let L₁ := mkLin 1
  let L₂ := mkLin Complex.I
  have hΨ_decomp : ∀ A : Matrix n n ℂ,
      Ψ A = L₁ (A.map fun z ↦ (z.re : ℂ)) + L₂ (A.map fun z ↦ (z.im : ℂ)) := fun A ↦ by
    have hA : A = ∑ i : n, ∑ j : n,
        ((A i j).re • single i j (1 : ℂ) + (A i j).im • single i j Complex.I) := by
      ext a b
      simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, single_apply,
        Complex.real_smul]
      rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
      · simp [Complex.re_add_im]
      · intro j _ hjb; simp [hjb]
      · simp
      · intro i _ hia; simp [hia]
      · simp
    conv_lhs => rw [hA]
    simp only [map_sum, map_add, map_smul, L₁, L₂, mkLin, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.map_apply, Finset.sum_add_distrib]
    ext a b; simp [Matrix.sum_apply, Complex.real_smul]
  have hpoly_L : ∀ X₁ X₂ : Matrix n n ℂ,
      (L₁ X₁ + L₂ X₂).det = α * (X₁ + Complex.I • X₂).det + β * (X₁ - Complex.I • X₂).det := by
    intro X₁ X₂
    let σv := (n × n) ⊕ (n × n)
    let Xv : σv → MvPolynomial σv ℂ := MvPolynomial.X
    let Cv : ℂ →+* MvPolynomial σv ℂ := MvPolynomial.C
    let M₁ : Matrix n n (MvPolynomial σv ℂ) := of fun i j ↦ Xv (Sum.inl (i, j))
    let M₂ : Matrix n n (MvPolynomial σv ℂ) := of fun i j ↦ Xv (Sum.inr (i, j))
    let ML : Matrix n n (MvPolynomial σv ℂ) :=
      ∑ i : n, ∑ j : n,
        (Xv (Sum.inl (i, j)) • (Ψ (single i j 1)).map Cv +
         Xv (Sum.inr (i, j)) • (Ψ (single i j Complex.I)).map Cv)
    let P_lhs : MvPolynomial σv ℂ := ML.det
    let P_rhs : MvPolynomial σv ℂ :=
      Cv α * (M₁ + Cv Complex.I • M₂).det + Cv β * (M₁ - Cv Complex.I • M₂).det
    have heval_lhs : ∀ z : σv → ℂ, MvPolynomial.eval z P_lhs =
        (L₁ (of fun i j ↦ z (Sum.inl (i, j))) + L₂ (of fun i j ↦ z (Sum.inr (i, j)))).det := by
      intro z
      have hm : ML.map (MvPolynomial.eval z) =
          L₁ (of fun i j ↦ z (Sum.inl (i, j))) + L₂ (of fun i j ↦ z (Sum.inr (i, j))) := by
        ext a b
        simp [ML, Xv, Cv, L₁, L₂, mkLin, map_sum, map_add, Matrix.sum_apply, Finset.sum_add_distrib]
      simpa [P_lhs, RingHom.map_det] using congrArg det hm
    have heval_rhs : ∀ z : σv → ℂ, MvPolynomial.eval z P_rhs =
        α * ((of fun i j ↦ z (Sum.inl (i, j))) +
          Complex.I • (of fun i j ↦ z (Sum.inr (i, j)))).det +
        β * ((of fun i j ↦ z (Sum.inl (i, j))) -
          Complex.I • (of fun i j ↦ z (Sum.inr (i, j)))).det := fun z ↦ by
      have hm1 : (MvPolynomial.eval z).mapMatrix (M₁ + Cv Complex.I • M₂) =
          (of fun i j ↦ z (Sum.inl (i, j))) + Complex.I • (of fun i j ↦ z (Sum.inr (i, j))) := by
        ext a b; simp [M₁, M₂, Xv, Cv]
      have hm2 : (MvPolynomial.eval z).mapMatrix (M₁ - Cv Complex.I • M₂) =
          (of fun i j ↦ z (Sum.inl (i, j))) - Complex.I • (of fun i j ↦ z (Sum.inr (i, j))) := by
        ext a b; simp [M₁, M₂, Xv, Cv]
      simp only [P_rhs, map_add, map_mul, MvPolynomial.eval_C, Cv]
      rw [RingHom.map_det, RingHom.map_det, hm1, hm2]
    have hP_eq : P_lhs = P_rhs := by
      refine MvPolynomial.funext_set (fun _ ↦ Set.range Complex.ofReal)
        (fun _ ↦ infinite_range_ofReal) fun z hz ↦ ?_
      choose x hx using fun y ↦ hz y (Set.mem_univ y)
      rcases funext fun y ↦ (hx y).symm with rfl
      rw [heval_lhs, heval_rhs]
      let A : Matrix n n ℂ := of fun i j ↦ (x (Sum.inl (i, j)) : ℂ) +
        Complex.I * (x (Sum.inr (i, j)) : ℂ)
      have hre : (of fun i j ↦ (x (Sum.inl (i, j)) : ℂ)) = A.map fun w ↦ (w.re : ℂ) := by
        ext i j; simp [A]
      have him : (of fun i j ↦ (x (Sum.inr (i, j)) : ℂ)) = A.map fun w ↦ (w.im : ℂ) := by
        ext i j; simp [A]
      have hA_plus : (A.map fun w ↦ (w.re : ℂ)) + Complex.I • (A.map fun w ↦ (w.im : ℂ)) = A := by
        ext i j; simp [A]
      have hA_minus : (A.map fun w ↦ (w.re : ℂ)) - Complex.I • (A.map fun w ↦ (w.im : ℂ)) =
          (starRingEnd ℂ).mapMatrix A := by ext i j; simp [A, sub_eq_add_neg]
      rw [hre, him, ← hΨ_decomp A, hdet A, hf_decomp A.det, hA_plus, hA_minus, ← RingHom.map_det]
      rfl
    let z₀ : σv → ℂ := fun | Sum.inl (i, j) => X₁ i j | Sum.inr (i, j) => X₂ i j
    have hz₀ := congrArg (MvPolynomial.eval z₀) hP_eq
    rw [heval_lhs, heval_rhs] at hz₀
    rwa [show (of fun i j ↦ z₀ (Sum.inl (i, j))) = X₁ by ext i j; rfl,
      show (of fun i j ↦ z₀ (Sum.inr (i, j))) = X₂ by ext i j; rfl] at hz₀
  let Tplus : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ := (2⁻¹ : ℂ) • (L₁ - Complex.I • L₂)
  let Tminus : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ := (2⁻¹ : ℂ) • (L₁ + Complex.I • L₂)
  have hT_det : ∀ U V : Matrix n n ℂ, (Tplus U + Tminus V).det = α * U.det + β * V.det := by
    intro U V
    let X₁ : Matrix n n ℂ := (2⁻¹ : ℂ) • (U + V)
    let X₂ : Matrix n n ℂ := (-(2⁻¹ * Complex.I) : ℂ) • (U - V)
    have hXplus : X₁ + Complex.I • X₂ = U := by
      ext i j
      simp only [X₁, X₂, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      linear_combination ((U i j - V i j) / 2) * (-Complex.I_sq)
    have hXminus : X₁ - Complex.I • X₂ = V := by
      ext i j
      simp only [X₁, X₂, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      linear_combination ((U i j - V i j) / 2) * Complex.I_sq
    have hL : L₁ X₁ + L₂ X₂ = Tplus U + Tminus V := by
      simp only [X₁, X₂, Tplus, Tminus, map_smul, map_add, map_sub, LinearMap.smul_apply,
        LinearMap.sub_apply, LinearMap.add_apply]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring
    rw [← hL, hpoly_L X₁ X₂, hXplus, hXminus]
  have hΨ_T : ∀ A : Matrix n n ℂ, Ψ A = Tplus A + Tminus (A.map star) := fun A ↦ by
    rw [hΨ_decomp A]
    have hre : (A.map fun z ↦ (z.re : ℂ)) = (2⁻¹ : ℂ) • (A + A.map star) := by
      ext i j; apply Complex.ext <;> simp; ring
    have him : (A.map fun z ↦ (z.im : ℂ)) = (-(2⁻¹ * Complex.I) : ℂ) • (A - A.map star) := by
      ext i j; apply Complex.ext <;> simp; ring
    rw [hre, him]
    simp only [Tplus, Tminus, map_smul, map_add, map_sub, LinearMap.smul_apply,
      LinearMap.sub_apply, LinearMap.add_apply]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring
  have hΨ1_T : Tplus 1 + Tminus 1 = 1 := by
    have h1star : (1 : Matrix n n ℂ).map star = 1 := by
      ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    simpa [h1star, hΨ1] using (hΨ_T 1).symm
  have hzero_det : (0 : Matrix n n ℂ).det = 0 := by
    obtain ⟨i, _, _⟩ : ∃ i j : n, i ≠ j := Fintype.one_lt_card_iff.mp (by omega)
    exact det_eq_zero_of_row_eq_zero i fun _ ↦ rfl
  have hα_or_β_zero : α = 0 ∨ β = 0 := by
    by_contra! hboth; rcases hboth with ⟨hα, hβ⟩
    have hdet_Tplus : ∀ U : Matrix n n ℂ, (Tplus U).det = α * U.det := fun U ↦ by
      simpa [hzero_det] using hT_det U 0
    have hdet_Tminus : ∀ V : Matrix n n ℂ, (Tminus V).det = β * V.det := fun V ↦ by
      simpa [hzero_det] using hT_det 0 V
    have hbij_minus : Function.Bijective Tminus := bijective_of_det_map_eq_mul hβ hdet_Tminus
    have hUnit : IsUnit (Tplus 1).det :=
      (show (Tplus 1).det = α by simpa using hdet_Tplus 1) ▸ IsUnit.mk0 α hα
    let Q : Matrix n n ℂ := (Tplus 1)⁻¹
    have hQ_mul : Q * Tplus 1 = 1 := nonsing_inv_mul (Tplus 1) hUnit
    have hQ_det : Q.det ≠ 0 := fun h0 ↦
      zero_ne_one (by have := congrArg det hQ_mul; rwa [det_mul, h0, zero_mul, det_one] at this)
    have htrace_zero : ∀ X : Matrix n n ℂ, (Q * X).trace = 0 := fun X ↦ by
      obtain ⟨V, rfl⟩ := hbij_minus.2 X
      let M : Matrix n n ℂ := Q * Tminus V
      have hpoly : (1 + (Polynomial.X : ℂ[X]) • M.map C).det =
          C (Q.det * α) + C (Q.det * β * V.det) * Polynomial.X ^ Fintype.card n :=
        Polynomial.funext fun t ↦ by
          have hm1 : (1 : Matrix n n ℂ).map C = (1 : Matrix n n ℂ[X]) := by
            ext a b; by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
          have hfactor : 1 + t • M = Q * (Tplus 1 + Tminus (t • V)) := by
            simp [M, Matrix.mul_add, hQ_mul]
          rw [← hm1, eval_det_add_X_smul, hfactor, det_mul, hT_det 1 (t • V), det_one, mul_one,
            det_smul, eval_add, eval_C, eval_mul, eval_C, eval_pow, eval_X]; ring
      have hc1 := congrArg (fun p : ℂ[X] ↦ p.coeff 1) hpoly
      rwa [coeff_det_one_add_X_smul_one, coeff_add, coeff_C_of_ne_zero one_ne_zero, zero_add,
        coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), mul_zero] at hc1
    have hQ0 : Q = 0 := by
      ext a b
      have ht := htrace_zero (single b a 1)
      have htr : (Q * single b a 1).trace = Q a b := by
        rw [trace, Finset.sum_eq_single a]
        · simp only [diag_apply, Matrix.mul_apply]; rw [Finset.sum_eq_single b]
          · simp
          · intro k _ hkb; simp [Ne.symm hkb]
          · simp
        · intro k _ hka; simp only [diag_apply, Matrix.mul_apply]
          exact Finset.sum_eq_zero fun l _ ↦ by simp [Ne.symm hka]
        · simp
      rwa [htr] at ht
    exact hQ_det (hQ0 ▸ hzero_det)
  rcases hα_or_β_zero with hα0 | hβ0
  · have hβ1 : β = 1 := by linear_combination hαβ_sum - hα0
    have hdet_Tminus : ∀ V : Matrix n n ℂ, (Tminus V).det = (1 : ℂ) * V.det := fun V ↦ by
      simpa [hα0, hβ1, hzero_det] using hT_det 0 V
    have hbij_minus : Function.Bijective Tminus :=
      bijective_of_det_map_eq_mul one_ne_zero hdet_Tminus
    have hTplus_zero : ∀ U : Matrix n n ℂ, Tplus U = 0 :=
      apply_eq_zero_of_det_add_eq hbij_minus.2 fun U V ↦ by
        simpa [hα0, hβ1] using hT_det U V
    refine ⟨Tminus, by simpa [hTplus_zero 1] using hΨ1_T,
      fun B ↦ by simpa using hdet_Tminus B, Or.inr fun A ↦ ?_⟩
    rw [hΨ_T A, hTplus_zero A, zero_add]
  · have hα1 : α = 1 := by linear_combination hαβ_sum - hβ0
    have hdet_Tplus : ∀ U : Matrix n n ℂ, (Tplus U).det = (1 : ℂ) * U.det := fun U ↦ by
      simpa [hα1, hβ0, hzero_det] using hT_det U 0
    have hbij_plus : Function.Bijective Tplus := bijective_of_det_map_eq_mul one_ne_zero hdet_Tplus
    have hTminus_zero : ∀ V : Matrix n n ℂ, Tminus V = 0 :=
      apply_eq_zero_of_det_add_eq hbij_plus.2 fun V U ↦ by
        rw [add_comm]; simpa [hα1, hβ0] using hT_det U V
    refine ⟨Tplus, by simpa [hTminus_zero 1] using hΨ1_T,
      fun B ↦ by simpa using hdet_Tplus B, Or.inl fun A ↦ ?_⟩
    rw [hΨ_T A, hTminus_zero (A.map star), add_zero]

end ComplexLinearReduction

section MainTheorems

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Real-linear bijective singularity-preserver theorem on `Matrix n n ℂ`**
(Fošner–Šemrl 2005; single-block specialization of Kuzma–Stefanović 2026): when
`2 ≤ Fintype.card n`, every `ℝ`-linear equivalence `Φ : Matrix n n ℂ ≃ₗ[ℝ] Matrix n n ℂ` mapping
singular matrices to singular matrices has the form `A ↦ X * A.map σ * Y` or
`A ↦ X * (A.map σ).transpose * Y` for invertible `X, Y : Matrix n n ℂ` and
`σ ∈ {RingHom.id ℂ, starRingEnd ℂ}`. -/
theorem exists_eq_mul_map_mul_or_transpose_of_det_eq_zero (hn : 2 ≤ Fintype.card n)
    (Φ : Matrix n n ℂ ≃ₗ[ℝ] Matrix n n ℂ)
    (hdet0 : ∀ A : Matrix n n ℂ, A.det = 0 → (Φ A).det = 0) :
    ∃ (X Y : Matrix n n ℂ) (σ : ℂ →+* ℂ),
      IsUnit X ∧ IsUnit Y ∧ (σ = RingHom.id ℂ ∨ σ = starRingEnd ℂ) ∧
      ((∀ A : Matrix n n ℂ, Φ A = X * A.map σ * Y) ∨
       (∀ A : Matrix n n ℂ, Φ A = X * (A.map σ).transpose * Y)) := by
  have : Nonempty n := Fintype.card_pos_iff.mp (by omega)
  let M₀ : Matrix n n ℂ := Φ.symm 1
  have hΦM₀ : Φ M₀ = 1 := Φ.apply_symm_apply 1
  have hM₀_det : M₀.det ≠ 0 := fun h0 ↦
    one_ne_zero (by have h := hdet0 M₀ h0; rwa [hΦM₀, det_one] at h)
  have hM₀_unit_det : IsUnit M₀.det := IsUnit.mk0 M₀.det hM₀_det
  have hM₀_unit : IsUnit M₀ := (isUnit_iff_isUnit_det _).mpr hM₀_unit_det
  have hM₀_inv_unit : IsUnit M₀⁻¹ := isUnit_nonsing_inv_iff.mpr hM₀_unit
  let Ψ : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ :=
    { toFun := fun A ↦ Φ (M₀ * A)
      map_add' := fun A B ↦ by rw [Matrix.mul_add, map_add]
      map_smul' := fun r A ↦ by rw [Matrix.mul_smul, map_smul]; rfl }
  have hΨ1 : Ψ 1 = 1 := by change Φ (M₀ * 1) = 1; rw [Matrix.mul_one, hΦM₀]
  have hΨ_det0 : ∀ B : Matrix n n ℂ, B.det = 0 → (Ψ B).det = 0 := fun B hB ↦
    hdet0 (M₀ * B) (by rw [det_mul, hB, mul_zero])
  have hΦ_eq : ∀ A : Matrix n n ℂ, Φ A = Ψ (M₀⁻¹ * A) := fun A ↦ by
    change Φ A = Φ (M₀ * (M₀⁻¹ * A))
    rw [← Matrix.mul_assoc, mul_nonsing_inv _ hM₀_unit_det, Matrix.one_mul]
  obtain ⟨f, hf1, hf_det⟩ := exists_realLinear_det_eq_of_det_eq_zero Ψ hΨ1 hΨ_det0
  obtain ⟨T, hT1, hTdet, hΨT⟩ :=
    exists_complexLinear_or_conj_of_det_eq_realLinear hn Ψ hΨ1 f hf1 hf_det
  obtain ⟨P, hP_unit, hTP⟩ := exists_eq_mul_mul_or_transpose_of_linearMap_map_one_det_eq T hT1 hTdet
  have hP_inv_unit : IsUnit P⁻¹ := isUnit_nonsing_inv_iff.mpr hP_unit
  suffices hfinish : ∀ σ : ℂ →+* ℂ, (σ = RingHom.id ℂ ∨ σ = starRingEnd ℂ) →
      (∀ B : Matrix n n ℂ, Ψ B = T (B.map σ)) →
      ∃ X Y : Matrix n n ℂ, IsUnit X ∧ IsUnit Y ∧
        ((∀ A : Matrix n n ℂ, Φ A = X * A.map σ * Y) ∨
         (∀ A : Matrix n n ℂ, Φ A = X * (A.map σ).transpose * Y)) by
    rcases hΨT with hΨT | hΨT
    · obtain ⟨X, Y, hX, hY, hform⟩ := hfinish (RingHom.id ℂ) (Or.inl rfl) fun B ↦ by
        have hm : B.map (RingHom.id ℂ) = B := by ext i j; rfl
        rw [hm, hΨT B]
      exact ⟨X, Y, RingHom.id ℂ, hX, hY, Or.inl rfl, hform⟩
    · obtain ⟨X, Y, hX, hY, hform⟩ := hfinish (starRingEnd ℂ) (Or.inr rfl) hΨT
      exact ⟨X, Y, starRingEnd ℂ, hX, hY, Or.inr rfl, hform⟩
  intro σ _ hΨσ
  have hM₀σ_unit : IsUnit (M₀⁻¹.map σ) := by
    simpa only [RingHom.mapMatrix_apply] using hM₀_inv_unit.map σ.mapMatrix
  have hM₀σ_tr_unit : IsUnit (M₀⁻¹.map σ).transpose :=
    (isUnit_iff_isUnit_det _).mpr (isUnit_det_transpose _ ((isUnit_iff_isUnit_det _).mp hM₀σ_unit))
  rcases hTP with hTP | hTP
  · refine ⟨P * M₀⁻¹.map σ, P⁻¹, hP_unit.mul hM₀σ_unit, hP_inv_unit, Or.inl fun A ↦ ?_⟩
    rw [hΦ_eq A, hΨσ, Matrix.map_mul, hTP]
    simp [Matrix.mul_assoc]
  · refine ⟨P, (M₀⁻¹.map σ).transpose * P⁻¹, hP_unit,
      hM₀σ_tr_unit.mul hP_inv_unit, Or.inr fun A ↦ ?_⟩
    rw [hΦ_eq A, hΨσ, Matrix.map_mul, hTP, transpose_mul]
    simp [Matrix.mul_assoc]

/-- **Complex-linear Frobenius singularity-preserver theorem on `Matrix n n ℂ`** (Frobenius 1897):
when `2 ≤ Fintype.card n`, every `ℂ`-linear equivalence `Φ : Matrix n n ℂ ≃ₗ[ℂ] Matrix n n ℂ`
mapping singular matrices to singular matrices has the form `A ↦ X * A * Y` or
`A ↦ X * A.transpose * Y` for invertible `X, Y : Matrix n n ℂ`. -/
theorem exists_eq_mul_mul_or_transpose_of_linearEquiv_det_eq_zero (hn : 2 ≤ Fintype.card n)
    (Φ : Matrix n n ℂ ≃ₗ[ℂ] Matrix n n ℂ)
    (hdet0 : ∀ A : Matrix n n ℂ, A.det = 0 → (Φ A).det = 0) :
    ∃ X Y : Matrix n n ℂ, IsUnit X ∧ IsUnit Y ∧
      ((∀ A : Matrix n n ℂ, Φ A = X * A * Y) ∨
       (∀ A : Matrix n n ℂ, Φ A = X * A.transpose * Y)) := by
  have : Nonempty n := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨X, Y, σ, hX, hY, hσ, hform⟩ :=
    exists_eq_mul_map_mul_or_transpose_of_det_eq_zero hn (Φ.restrictScalars ℝ) hdet0
  have hσ_id : σ = RingHom.id ℂ := by
    rcases hσ with rfl | rfl
    · rfl
    · exfalso
      have hΦ1_ne : Φ 1 ≠ 0 := fun h0 ↦ one_ne_zero (Φ.injective (by rw [h0, map_zero]))
      have hlin : Φ (Complex.I • 1) = Complex.I • Φ 1 := Φ.map_smul Complex.I 1
      have h1map : (1 : Matrix n n ℂ).map (starRingEnd ℂ) = 1 := by
        ext a b; by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
      have hI1 : (Complex.I • (1 : Matrix n n ℂ)).map (starRingEnd ℂ) = (-Complex.I) • 1 := by
        ext a b; by_cases hab : a = b <;> simp [hab]
      have hanti : Φ (Complex.I • 1) = (-Complex.I) • Φ 1 := by
        rcases hform with hstd | htr
        · have h_i : Φ (Complex.I • 1) =
              X * (Complex.I • (1 : Matrix n n ℂ)).map (starRingEnd ℂ) * Y := hstd _
          have h_1 : Φ 1 = X * (1 : Matrix n n ℂ).map (starRingEnd ℂ) * Y := hstd _
          rw [h_i, h_1, hI1, h1map, Matrix.mul_smul, Matrix.smul_mul]
        · have h_i : Φ (Complex.I • 1) =
              X * ((Complex.I • (1 : Matrix n n ℂ)).map (starRingEnd ℂ)).transpose * Y := htr _
          have h_1 : Φ 1 = X * ((1 : Matrix n n ℂ).map (starRingEnd ℂ)).transpose * Y := htr _
          rw [h_i, h_1, hI1, h1map, transpose_smul, transpose_one, Matrix.mul_smul, Matrix.smul_mul]
      rw [hlin] at hanti
      have hsum : ((2 * Complex.I : ℂ)) • Φ 1 = 0 := by
        ext a b
        have hab := congrFun (congrFun hanti a) b
        simp only [Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hab ⊢
        linear_combination hab
      exact hΦ1_ne ((smul_eq_zero.mp hsum).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero))
  subst hσ_id
  have hmap : ∀ A : Matrix n n ℂ, A.map (RingHom.id ℂ) = A := fun A ↦ by ext i j; rfl
  refine ⟨X, Y, hX, hY, ?_⟩
  rcases hform with hstd | htr
  · exact Or.inl fun A ↦ by simpa [hmap A] using hstd A
  · exact Or.inr fun A ↦ by simpa [hmap A] using htr A

/-- **Sharpness of `2 ≤ Fintype.card n` at `card n = 1`**: on `Matrix (Fin 1) (Fin 1) ℂ`, the
entrywise map `a ↦ 2 * a + star a` is an `ℝ`-linear equivalence preserving `det = 0`, yet it has
neither standard form `A ↦ X * A.map σ * Y` nor `A ↦ X * (A.map σ).transpose * Y` for
`σ ∈ {RingHom.id ℂ, starRingEnd ℂ}`. -/
theorem exists_realLinearEquiv_preserves_det_zero_not_standard_fin_one :
    ∃ Φ : Matrix (Fin 1) (Fin 1) ℂ ≃ₗ[ℝ] Matrix (Fin 1) (Fin 1) ℂ,
      (∀ A : Matrix (Fin 1) (Fin 1) ℂ, A.det = 0 → (Φ A).det = 0) ∧
      ¬ ∃ (X Y : Matrix (Fin 1) (Fin 1) ℂ) (σ : ℂ →+* ℂ),
        IsUnit X ∧ IsUnit Y ∧ (σ = RingHom.id ℂ ∨ σ = starRingEnd ℂ) ∧
        ((∀ A : Matrix (Fin 1) (Fin 1) ℂ, Φ A = X * A.map σ * Y) ∨
         (∀ A : Matrix (Fin 1) (Fin 1) ℂ, Φ A = X * (A.map σ).transpose * Y)) := by
  let f₀ : ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun z ↦ 2 * z + star z
      map_add' := fun z w ↦ by simp; ring
      map_smul' := fun r z ↦ by
        apply Complex.ext
        · simp [Complex.real_smul]; ring
        · simp [Complex.real_smul]; ring }
  let g₀ : ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun z ↦ (2 / 3 : ℂ) * z - (1 / 3 : ℂ) * star z
      map_add' := fun z w ↦ by simp; ring
      map_smul' := fun r z ↦ by
        apply Complex.ext
        · simp [Complex.real_smul]; ring
        · simp [Complex.real_smul]; ring }
  have hfg : ∀ z : ℂ, f₀ (g₀ z) = z := fun z ↦ by
    simp only [f₀, g₀, LinearMap.coe_mk, AddHom.coe_mk]
    have hst : star ((2 / 3 : ℂ) * z - (1 / 3 : ℂ) * star z) =
        (2 / 3 : ℂ) * star z - (1 / 3 : ℂ) * z := by
      simp [star_sub, star_mul', star_div₀]
    rw [hst]; ring
  have hgf : ∀ z : ℂ, g₀ (f₀ z) = z := fun z ↦ by
    simp only [f₀, g₀, LinearMap.coe_mk, AddHom.coe_mk]
    have hst : star (2 * z + star z) = 2 * star z + z := by simp
    rw [hst]; ring
  let e₀ : ℂ ≃ₗ[ℝ] ℂ := LinearEquiv.ofLinearMap f₀ g₀ (LinearMap.ext hfg) (LinearMap.ext hgf)
  let Φ : Matrix (Fin 1) (Fin 1) ℂ ≃ₗ[ℝ] Matrix (Fin 1) (Fin 1) ℂ := e₀.mapMatrix
  refine ⟨Φ, ?_, ?_⟩
  · intro A hA
    rw [det_fin_one] at hA ⊢
    change 2 * A 0 0 + star (A 0 0) = 0
    simp [hA]
  · rintro ⟨X, Y, σ, _, _, hσ, hform⟩
    have hentry : ∀ A : Matrix (Fin 1) (Fin 1) ℂ, 2 * A 0 0 + star (A 0 0) =
        X 0 0 * σ (A 0 0) * Y 0 0 := fun A ↦ by
      rcases hform with hstd | htr
      · simpa [Φ, e₀, f₀, Matrix.mul_apply] using congrFun (congrFun (hstd A) 0) 0
      · simpa [Φ, e₀, f₀, Matrix.mul_apply] using congrFun (congrFun (htr A) 0) 0
    have h1 := hentry 1
    simp only [Matrix.one_apply_eq, mul_one, star_one, map_one] at h1
    have hXY : X 0 0 * Y 0 0 = 3 := by linear_combination -h1
    have hI := hentry (Complex.I • 1)
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hI
    have hLHS : 2 * Complex.I + star Complex.I = Complex.I := by
      apply Complex.ext
      · simp
      · simp; norm_num
    rw [hLHS, show X 0 0 * σ Complex.I * Y 0 0 = (X 0 0 * Y 0 0) * σ Complex.I by ring, hXY] at hI
    rcases hσ with rfl | rfl
    · have him := congrArg Complex.im hI; simp at him
    · have him := congrArg Complex.im hI; simp at him; norm_num at him

/-- On `Matrix (Fin 2) (Fin 2) ℂ`, the conjugate-transpose map
`A ↦ (A.map (starRingEnd ℂ)).transpose` is an `ℝ`-linear equivalence preserving `det = 0` that is
neither of the `ℂ`-linear untransposed form `A ↦ X * A * Y` nor of the conjugate-linear
untransposed form `A ↦ X * A.map (starRingEnd ℂ) * Y`. -/
theorem exists_realLinearEquiv_conjTranspose_preserves_det_zero_fin_two :
    ∃ Φ : Matrix (Fin 2) (Fin 2) ℂ ≃ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ,
      (∀ A : Matrix (Fin 2) (Fin 2) ℂ, A.det = 0 → (Φ A).det = 0) ∧
      (∀ A : Matrix (Fin 2) (Fin 2) ℂ, Φ A = (A.map (starRingEnd ℂ)).transpose) ∧
      (¬ ∃ X Y : Matrix (Fin 2) (Fin 2) ℂ, ∀ A : Matrix (Fin 2) (Fin 2) ℂ, Φ A = X * A * Y) ∧
      (¬ ∃ X Y : Matrix (Fin 2) (Fin 2) ℂ,
        ∀ A : Matrix (Fin 2) (Fin 2) ℂ, Φ A = X * A.map (starRingEnd ℂ) * Y) := by
  let Φ : Matrix (Fin 2) (Fin 2) ℂ ≃ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun := fun A ↦ (A.map (starRingEnd ℂ)).transpose
      invFun := fun A ↦ (A.map (starRingEnd ℂ)).transpose
      map_add' := fun A B ↦ by ext i j; simp
      map_smul' := fun r A ↦ by ext i j; simp [Complex.real_smul]
      left_inv := fun A ↦ by ext i j; simp
      right_inv := fun A ↦ by ext i j; simp }
  refine ⟨Φ, ?_, fun _ ↦ rfl, ?_, ?_⟩
  · intro A hA
    change ((A.map (starRingEnd ℂ)).transpose).det = 0
    rw [det_transpose, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hA, map_zero]
  · rintro ⟨X, Y, hXY⟩
    have h1c : (1 : Matrix (Fin 2) (Fin 2) ℂ).map (starRingEnd ℂ) = 1 := by
      ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    have h1 : X * Y = 1 := by
      have h := hXY 1
      change ((1 : Matrix (Fin 2) (Fin 2) ℂ).map (starRingEnd ℂ)).transpose = X * 1 * Y at h
      rw [h1c, transpose_one, Matrix.mul_one] at h
      exact h.symm
    have hI := hXY (Complex.I • 1)
    have hIc : ((Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)).map (starRingEnd ℂ)).transpose =
        (-Complex.I) • 1 := by
      ext i j; by_cases hij : i = j <;> simp [hij, eq_comm]
    change ((Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)).map (starRingEnd ℂ)).transpose =
      X * (Complex.I • 1) * Y at hI
    rw [hIc, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, h1] at hI
    have h00 := congrFun (congrFun hI 0) 0
    have him := congrArg Complex.im h00
    simp at him
    norm_num at him
  · rintro ⟨X, Y, hXY⟩
    have h1c : (1 : Matrix (Fin 2) (Fin 2) ℂ).map (starRingEnd ℂ) = 1 := by
      ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    have h1 : X * Y = 1 := by
      have h := hXY 1
      change ((1 : Matrix (Fin 2) (Fin 2) ℂ).map (starRingEnd ℂ)).transpose =
        X * (1 : Matrix (Fin 2) (Fin 2) ℂ).map (starRingEnd ℂ) * Y at h
      rw [h1c, transpose_one, Matrix.mul_one] at h
      exact h.symm
    have hYX : Y * X = 1 := mul_eq_one_comm.mp h1
    let E01 : Matrix (Fin 2) (Fin 2) ℂ := single 0 1 1
    let E10 : Matrix (Fin 2) (Fin 2) ℂ := single 1 0 1
    have hmap_single : ∀ i j : Fin 2, (single i j (1 : ℂ)).map (starRingEnd ℂ) = single i j 1 :=
      fun i j ↦ by
        ext a b; by_cases ha : i = a <;> by_cases hb : j = b <;> simp [ha, hb]
    have hmul : Φ (E01 * E10) = Φ E01 * Φ E10 := by
      rw [hXY (E01 * E10), hXY E01, hXY E10, Matrix.map_mul]
      calc X * (E01.map (starRingEnd ℂ) * E10.map (starRingEnd ℂ)) * Y
          = X * E01.map (starRingEnd ℂ) * (Y * X) * E10.map (starRingEnd ℂ) * Y := by
            rw [hYX, Matrix.mul_one]; simp [Matrix.mul_assoc]
        _ = (X * E01.map (starRingEnd ℂ) * Y) * (X * E10.map (starRingEnd ℂ) * Y) := by
            simp [Matrix.mul_assoc]
    have hE_prod : E01 * E10 = single 0 0 1 := by simp [E01, E10]
    have hL : Φ (E01 * E10) = single 0 0 1 := by
      rw [hE_prod]
      change ((single 0 0 (1 : ℂ)).map (starRingEnd ℂ)).transpose = _
      rw [hmap_single, transpose_single]
    have hR : Φ E01 * Φ E10 = single 1 1 1 := by
      change ((single 0 1 (1 : ℂ)).map (starRingEnd ℂ)).transpose *
        ((single 1 0 (1 : ℂ)).map (starRingEnd ℂ)).transpose = _
      rw [hmap_single, hmap_single, transpose_single, transpose_single, single_mul_single_same,
        mul_one]
    rw [hL, hR] at hmul
    have h00 := congrFun (congrFun hmul 0) 0
    simp at h00

end MainTheorems

end Matrix
