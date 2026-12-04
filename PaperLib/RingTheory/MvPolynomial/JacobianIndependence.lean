/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Singularity.JacobianCotangent

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Field.ZMod
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.RingTheory.MvPolynomial.Dominant

/-!
# Jacobian Criterion for Algebraic Independence of Multivariate Polynomials

This module builds on the symbolic Jacobian matrix
`MvPolynomial.jacobianMatrix : (ι → MvPolynomial σ R) → Matrix ι σ (MvPolynomial σ R)` (from
`PaperLib.AlgebraicGeometry.Singularity.JacobianCotangent`) and its point evaluation
`TauCeti.jacobiMatrixAt`. All results are proved unconditionally under standard Lean axioms.

Over any integral domain `R` and finite variable index type `σ`, nonvanishing of a `d × d` minor
of `MvPolynomial.jacobianMatrix Q` implies `AlgebraicIndependent R Q`
(`PaperLib.MvPolynomial.algebraicIndependent_of_det_submatrix_ne_zero`). Conversely, over any
field `K` of characteristic zero (`[Field K] [CharZero K]`), every algebraically independent tuple
`Q : Fin d → MvPolynomial σ K` admits a `d × d` minor of `MvPolynomial.jacobianMatrix Q` with
nonzero determinant (`PaperLib.MvPolynomial.exists_det_submatrix_ne_zero_of_algebraicIndependent`),
yielding the exact characterization
`PaperLib.MvPolynomial.algebraicIndependent_iff_exists_det_submatrix_ne_zero` (Perron;
Ehrenfeucht–Rota; Kemper, *A Course in Commutative Algebra*, Theorem 7.2). Concrete benchmarks
verify the criterion on `![X 0 + X 1, X 0 * X 1]` in `ℚ[X_0, X_1]` and show that `[CharZero K]`
cannot be dropped via `X ^ 2` in `(ZMod 2)[X]`.

## Main results

* `PaperLib.MvPolynomial.eval_jacobianMatrix_apply`,
  `PaperLib.MvPolynomial.eval_det_submatrix_jacobianMatrix`: entrywise and minor-determinant
  specialization of `MvPolynomial.jacobianMatrix` to `TauCeti.jacobiMatrixAt`.
* `PaperLib.MvPolynomial.algebraicIndependent_of_det_submatrix_ne_zero`: over any integral domain
  `R` and finite variable set `σ`, a nonzero `d × d` Jacobian minor implies
  `AlgebraicIndependent R Q`.
* `PaperLib.MvPolynomial.exists_det_submatrix_ne_zero_of_algebraicIndependent`: over a
  characteristic-zero field `K` and finite variable set `σ`, `AlgebraicIndependent K Q` implies
  the existence of a nonzero `d × d` Jacobian minor.
* `PaperLib.MvPolynomial.algebraicIndependent_iff_exists_det_submatrix_ne_zero`: two-sided
  Jacobian characterization of algebraic independence over characteristic-zero fields.
* `PaperLib.MvPolynomial.algebraicIndependent_elementarySymm_two_rat`,
  `PaperLib.MvPolynomial.exists_char_two_algebraicIndependent_jacobianMatrix_det_eq_zero`: positive
  benchmark in `ℚ[X_0, X_1]` and positive-characteristic sharpness counterexample in `(ZMod 2)[X]`.

## References

* N. Bourbaki, *Algebra I. Chapters 1–3*, Springer, Berlin, 1998, ISBN 3-540-64243-9.
* D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, Graduate Texts in
  Mathematics 150, Springer-Verlag, New York, 1995, doi:10.1007/978-1-4612-5350-1.
* G. Kemper, *A Course in Commutative Algebra*, Graduate Texts in Mathematics 256, Springer,
  Heidelberg, 2011, Theorem 7.2, doi:10.1007/978-3-642-03545-6.

## Tags

MvPolynomial, Jacobian matrix, Jacobian criterion, algebraic independence
-/

public section

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial Matrix

/-! ### 1. Evaluation compatibility for minors of `MvPolynomial.jacobianMatrix` -/

section JacobiMatrix

private theorem det_map_eq {R S n : Type*} [CommRing R] [CommRing S] [Fintype n] [DecidableEq n]
    (φ : R →+* S) (M : Matrix n n R) :
    (M.map φ).det = φ M.det := by
  rw [← RingHom.mapMatrix_apply, RingHom.map_det]

/-- Evaluating an entry of `MvPolynomial.jacobianMatrix f` at `v : σ → R` recovers the
corresponding entry of `TauCeti.jacobiMatrixAt f v`. -/
theorem eval_jacobianMatrix_apply {R σ ι : Type*} [CommRing R]
    (f : ι → MvPolynomial σ R) (v : σ → R) (i : ι) (s : σ) :
    MvPolynomial.eval v (jacobianMatrix f i s) = TauCeti.jacobiMatrixAt f v i s := by
  rw [jacobianMatrix_apply, TauCeti.jacobiMatrixAt_apply]

/-- Evaluating the determinant of a `d × d` submatrix of `MvPolynomial.jacobianMatrix f` at `v`
equals the determinant of the corresponding submatrix of `TauCeti.jacobiMatrixAt f v`. -/
@[simp]
theorem eval_det_submatrix_jacobianMatrix {R σ ι : Type*} [CommRing R]
    (f : ι → MvPolynomial σ R) (v : σ → R) {d : ℕ} (rIdx : Fin d ↪ ι) (cIdx : Fin d ↪ σ) :
    MvPolynomial.eval v ((jacobianMatrix f).submatrix rIdx cIdx).det =
      ((TauCeti.jacobiMatrixAt f v).submatrix rIdx cIdx).det := by
  have hmat :
      ((jacobianMatrix f).submatrix rIdx cIdx).map (MvPolynomial.eval v) =
        (TauCeti.jacobiMatrixAt f v).submatrix rIdx cIdx := by
    ext a b
    simp
  rw [← hmat, det_map_eq]

end JacobiMatrix

/-! ### 2. Sufficiency of a nonzero Jacobian minor over any integral domain -/

section Sufficiency


/-- Over any integral domain `R` and finite variable set `σ`, if a tuple
`Q : Fin d → MvPolynomial σ R` admits a `d × d` minor of `MvPolynomial.jacobianMatrix Q` with
nonzero determinant, then `Q` is algebraically independent over `R`. -/
theorem algebraicIndependent_of_det_submatrix_ne_zero
    {R σ : Type*} [CommRing R] [IsDomain R] [Finite σ] {d : ℕ}
    {Q : Fin d → MvPolynomial σ R} (cIdx : Fin d ↪ σ)
    (hdet : ((jacobianMatrix Q).submatrix (Function.Embedding.refl _) cIdx).det ≠ 0) :
    AlgebraicIndependent R Q := by
  classical
  let _ : Fintype σ := Fintype.ofFinite σ
  let K := FractionRing R
  let L := AlgebraicClosure K
  let φ : R →+* L := (algebraMap K L).comp (algebraMap R K)
  have hφ_inj : Function.Injective φ :=
    (RingHom.injective (algebraMap K L)).comp (IsFractionRing.injective R K)
  let QL : Fin d → MvPolynomial σ L := fun i ↦ (Q i).map φ
  have hsub_map :
      ((jacobianMatrix QL).submatrix (Function.Embedding.refl _) cIdx) =
        ((jacobianMatrix Q).submatrix (Function.Embedding.refl _) cIdx).map
          (MvPolynomial.map φ) := by
    ext i j
    simp [QL, jacobianMatrix_apply, MvPolynomial.pderiv_map]
  have hdetL : ((jacobianMatrix QL).submatrix (Function.Embedding.refl _) cIdx).det ≠ 0 := by
    rw [hsub_map, det_map_eq]
    intro h0
    apply hdet
    exact MvPolynomial.map_injective φ hφ_inj (by simpa using h0)
  obtain ⟨v, hv⟩ : ∃ v : σ → L,
      MvPolynomial.eval v
        ((jacobianMatrix QL).submatrix (Function.Embedding.refl _) cIdx).det ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hdetL (MvPolynomial.funext hall)
  rw [eval_det_submatrix_jacobianMatrix] at hv
  let M₀ : Matrix (Fin d) (Fin d) L :=
    (TauCeti.jacobiMatrixAt QL v).submatrix (Function.Embedding.refl _) cIdx
  have hM₀_det : M₀.det ≠ 0 := hv
  have hsurj : (TauCeti.jacobiMatrixAt QL v).mulVec.Surjective := by
    intro y
    refine ⟨fun s ↦ ∑ b : Fin d,
        if s = cIdx b then (M₀.det)⁻¹ * (M₀.adjugate.mulVec y) b else 0, ?_⟩
    ext a
    simp only [Matrix.mulVec, dotProduct]
    have hadj : (M₀ * M₀.adjugate).mulVec y = M₀.det • y := by
      rw [Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hadj_a := congr_fun hadj a
    rw [← Matrix.mulVec_mulVec] at hadj_a
    calc (∑ s : σ, TauCeti.jacobiMatrixAt QL v a s *
            ∑ b : Fin d, if s = cIdx b then (M₀.det)⁻¹ * (M₀.adjugate *ᵥ y) b else 0)
        = ∑ b : Fin d, M₀ a b * ((M₀.det)⁻¹ * (M₀.adjugate *ᵥ y) b) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.sum_eq_single (cIdx b)]
          · simp [M₀]
          · intro s _ hne; simp [hne]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
      _ = (M₀.det)⁻¹ * ∑ b : Fin d, M₀ a b * (M₀.adjugate *ᵥ y) b := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ by ring
      _ = y a := by
          have hadj_a' : (∑ b : Fin d, M₀ a b * (M₀.adjugate *ᵥ y) b) = M₀.det * y a := hadj_a
          rw [hadj_a', inv_mul_cancel_left₀ hM₀_det (y a)]
  have hindL : AlgebraicIndependent L QL :=
    TauCeti.algebraicIndependent_of_mulVec_surjective_jacobiMatrixAt hsurj
  refine algebraicIndependent_iff.2 fun P hP ↦ ?_
  have hPL : MvPolynomial.aeval QL (P.map φ) = 0 := by
    have hmap_aeval :
        MvPolynomial.aeval QL (P.map φ) = (MvPolynomial.aeval Q P).map φ := by
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.map_aeval]
      simp [QL, MvPolynomial.eval₂Hom, MvPolynomial.eval₂_eq, MvPolynomial.algebraMap_eq]
    rw [hmap_aeval, hP, map_zero]
  exact MvPolynomial.map_injective φ hφ_inj
    (by simpa using algebraicIndependent_iff.1 hindL (P.map φ) hPL)

end Sufficiency

/-! ### 3. Necessity in characteristic zero and full Jacobian criterion -/

section NecessityCharZero

private lemma totalDegree_pderiv_lt {K σ : Type*} [CommRing K] {P : MvPolynomial σ K}
    {i : σ} (hpi : MvPolynomial.pderiv i P ≠ 0) :
    (MvPolynomial.pderiv i P).totalDegree < P.totalDegree := by
  classical
  have hne : (MvPolynomial.pderiv i P).support.Nonempty := MvPolynomial.support_nonempty.2 hpi
  obtain ⟨m, hm, hm_max⟩ :=
    Finset.exists_mem_eq_sup (MvPolynomial.pderiv i P).support hne (fun s ↦ s.sum (fun _ e ↦ e))
  have hm_coeff : (MvPolynomial.pderiv i P).coeff m ≠ 0 :=
    MvPolynomial.mem_support_iff.1 hm
  have hm'_coeff : P.coeff (m + Finsupp.single i 1) ≠ 0 := by
    intro h0
    rw [MvPolynomial.coeff_pderiv, h0, zero_mul] at hm_coeff
    exact hm_coeff rfl
  have hm' : m + Finsupp.single i 1 ∈ P.support := MvPolynomial.mem_support_iff.2 hm'_coeff
  have hle : (m + Finsupp.single i 1).sum (fun _ e ↦ e) ≤ P.totalDegree :=
    MvPolynomial.le_totalDegree hm'
  rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
    at hle
  have hdeg_eq : (MvPolynomial.pderiv i P).totalDegree = m.sum (fun _ e ↦ e) := by
    change (MvPolynomial.pderiv i P).support.sup (fun s ↦ s.sum (fun _ e ↦ e)) = _
    rw [hm_max]
  omega

private lemma exists_minimal_totalDegree_of_not_algebraicIndependent
    {K ι A : Type*} [Field K] [CommRing A] [Algebra K A]
    {f : ι → A} (hf : ¬ AlgebraicIndependent K f) :
    ∃ P : MvPolynomial ι K, P ≠ 0 ∧ MvPolynomial.aeval f P = 0 ∧
      ∀ i : ι,
        MvPolynomial.pderiv i P = 0 ∨ MvPolynomial.aeval f (MvPolynomial.pderiv i P) ≠ 0 := by
  rw [algebraicIndependent_iff] at hf
  push Not at hf
  obtain ⟨P₀, hP₀_ev, hP₀_ne⟩ := hf
  suffices h : ∀ n : ℕ, ∀ P : MvPolynomial ι K,
      P.totalDegree ≤ n → P ≠ 0 → MvPolynomial.aeval f P = 0 →
      ∃ Q : MvPolynomial ι K, Q ≠ 0 ∧ MvPolynomial.aeval f Q = 0 ∧
        ∀ i : ι,
          MvPolynomial.pderiv i Q = 0 ∨ MvPolynomial.aeval f (MvPolynomial.pderiv i Q) ≠ 0 from
    h P₀.totalDegree P₀ le_rfl hP₀_ne hP₀_ev
  intro n
  induction n with
  | zero =>
    intro P hn hP hPev
    refine ⟨P, hP, hPev, fun i ↦ Or.inl ?_⟩
    by_contra hpi
    have hlt := totalDegree_pderiv_lt hpi
    omega
  | succ n ih =>
    intro P hn hP hPev
    by_cases hex : ∃ i : ι,
        MvPolynomial.pderiv i P ≠ 0 ∧ MvPolynomial.aeval f (MvPolynomial.pderiv i P) = 0
    · obtain ⟨i, hpi, hpiev⟩ := hex
      have hlt := totalDegree_pderiv_lt hpi
      exact ih (MvPolynomial.pderiv i P) (by omega) hpi hpiev
    · push Not at hex
      exact ⟨P, hP, hPev, fun i ↦ by_cases (fun h ↦ Or.inl h) (fun h ↦ Or.inr (hex i h))⟩

private lemma rename_of_forall_not_mem_vars_pderiv
    {K α β : Type*} [Field K] [CharZero K] (e : α ↪ β) (H : MvPolynomial β K)
    (hzero : ∀ b : β, b ∉ Set.range e → MvPolynomial.pderiv b H = 0) :
    ∃ H' : MvPolynomial α K, MvPolynomial.rename e H' = H := by
  classical
  have hm_range : ∀ m ∈ H.support, ∀ b : β, m b ≠ 0 → b ∈ Set.range e := by
    intro m hm b hmb
    by_contra hnot
    let _ := Classical.decEq β
    let m' : β →₀ ℕ := m.update b (m b - 1)
    have hc1 := MvPolynomial.coeff_pderiv (i := b) H m'
    have hsub : m' + Finsupp.single b 1 = m := by
      ext j
      by_cases hj : j = b
      · subst hj
        simp only [m', Finsupp.add_apply, Finsupp.coe_update, Function.update_self,
          Finsupp.single_eq_same]
        exact Nat.sub_add_cancel (Nat.pos_of_ne_zero hmb)
      · simp [m', hj]
    rw [hzero b hnot, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, hsub] at hc1
    rcases mul_eq_zero.1 hc1.symm with hHm | hnat
    · exact MvPolynomial.mem_support_iff.1 hm hHm
    · exact absurd hnat (Nat.cast_add_one_ne_zero _)
  refine ⟨∑ m ∈ H.support, MvPolynomial.monomial (m.comapDomain e (e.injective.injOn.mono
      (Set.subset_univ _))) (H.coeff m), ?_⟩
  rw [map_sum]
  conv_rhs => rw [H.as_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [MvPolynomial.rename_monomial]
  congr 2
  ext b
  by_cases hb : b ∈ Set.range e
  · obtain ⟨a, rfl⟩ := hb
    rw [Finsupp.mapDomain_apply_of_injective e.injective
      (m.comapDomain e (e.injective.injOn.mono (Set.subset_univ _))) a]
    exact Finsupp.comapDomain_apply e m (e.injective.injOn.mono (Set.subset_univ _)) a
  · have hzero_b : m b = 0 := by
      by_contra hmb
      exact hb (hm_range m hm b hmb)
    rw [hzero_b]
    exact Finsupp.mapDomain_of_notMem_range _ b hb

private lemma det_upper_block_id {R : Type*} [CommRing R] {m k : ℕ}
    (M : Matrix (Fin (m + k)) (Fin (m + k)) R)
    (hLL : ∀ a : Fin k, ∀ b : Fin m, M (Fin.natAdd m a) (Fin.castAdd k b) = 0)
    (hLR : ∀ a b : Fin k, M (Fin.natAdd m a) (Fin.natAdd m b) = if a = b then 1 else 0) :
    M.det = (Matrix.of fun a b : Fin m ↦ M (Fin.castAdd k a) (Fin.castAdd k b)).det := by
  classical
  let A : Matrix (Fin m) (Fin m) R := Matrix.of fun a b ↦ M (Fin.castAdd k a) (Fin.castAdd k b)
  let B : Matrix (Fin m) (Fin k) R := Matrix.of fun a b ↦ M (Fin.castAdd k a) (Fin.natAdd m b)
  have hblk : M.submatrix finSumFinEquiv finSumFinEquiv = Matrix.fromBlocks A B 0 1 := by
    ext x y
    rcases x with a | a <;> rcases y with b | b
    · simp [A]
    · simp [B]
    · simpa using hLL a b
    · simpa [Matrix.one_apply] using hLR a b
  rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv M, hblk,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]


private lemma exists_compl_equiv_fin {m : ℕ} {σ : Type*} [Fintype σ] (cIdx : Fin m ↪ σ) :
    ∃ (k : ℕ) (eCompl : Fin k ↪ σ) (eSigma : Fin (m + k) ≃ σ),
      m + k = Fintype.card σ ∧
      (∀ b, eSigma (Fin.castAdd k b) = cIdx b) ∧
      (∀ j, eSigma (Fin.natAdd m j) = eCompl j) ∧
      (∀ b j, cIdx b ≠ eCompl j) := by
  classical
  let N := Fintype.card σ
  have hm_le : m ≤ N := by simpa [N] using Fintype.card_le_of_embedding cIdx
  let sCompl : Finset σ := Finset.univ.filter (fun x ↦ x ∉ Set.range cIdx)
  have hsCompl_card : sCompl.card = N - m := by
    have hpart := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun x : σ ↦ x ∈ Set.range cIdx)
    have hmem : (Finset.univ.filter (fun x : σ ↦ x ∈ Set.range cIdx)).card = m := by
      have himg : Finset.univ.filter (fun x : σ ↦ x ∈ Set.range cIdx) = Finset.univ.image cIdx := by
        ext x; simp
      rw [himg, Finset.card_image_of_injective Finset.univ cIdx.injective, Finset.card_fin]
    have hcomp : Finset.univ.filter (fun x : σ ↦ x ∉ Set.range cIdx) = sCompl := rfl
    rw [Finset.card_univ, hmem, hcomp] at hpart
    omega
  let eCompl : Fin (N - m) ↪ σ :=
    (sCompl.equivFinOfCardEq hsCompl_card).symm.toEmbedding.trans (Function.Embedding.subtype _)
  have heCompl_notMem : ∀ j : Fin (N - m), eCompl j ∉ Set.range cIdx := fun j ↦
    (Finset.mem_filter.1 ((sCompl.equivFinOfCardEq hsCompl_card).symm j).2).2
  have hdisj : ∀ (b : Fin m) (j : Fin (N - m)), cIdx b ≠ eCompl j :=
    fun b j h ↦ heCompl_notMem j ⟨b, h⟩
  have hmN : m + (N - m) = N := Nat.add_sub_of_le hm_le
  have hinj : Function.Injective (Fin.append cIdx eCompl) := by
    intro x
    refine Fin.addCases
      (fun a y hxy ↦ Fin.addCases
        (fun a' h ↦ congrArg (Fin.castAdd (N - m)) (cIdx.injective (by
          simpa [Fin.append_left] using h)))
        (fun b' h ↦ absurd (by simpa [Fin.append_left, Fin.append_right] using h) (hdisj a b'))
        y hxy)
      (fun b y hxy ↦ Fin.addCases
        (fun a' h ↦ absurd (by simpa [Fin.append_left, Fin.append_right] using h.symm)
          (hdisj a' b))
        (fun b' h ↦ congrArg (Fin.natAdd m) (eCompl.injective (by
          simpa [Fin.append_right] using h)))
        y hxy) x
  let cFull : Fin (m + (N - m)) ↪ σ := ⟨Fin.append cIdx eCompl, hinj⟩
  let eSigma : Fin (m + (N - m)) ≃ σ :=
    Equiv.ofBijective cFull ((Fintype.bijective_iff_injective_and_card cFull).2
      ⟨cFull.injective, by simp [N, hmN]⟩)
  exact ⟨N - m, eCompl, eSigma, hmN,
    fun b ↦ by change cFull (Fin.castAdd (N - m) b) = cIdx b; exact Fin.append_left cIdx eCompl b,
    fun j ↦ by change cFull (Fin.natAdd m j) = eCompl j; exact Fin.append_right cIdx eCompl j,
    hdisj⟩

private lemma trdeg_fractionRing_mvPolynomial_le {K σ : Type*} [Field K] [Fintype σ] :
    Algebra.trdeg K (FractionRing (MvPolynomial σ K)) ≤
      Cardinal.lift.{u_1, u_2} (Fintype.card σ) := by
  let S := MvPolynomial σ K
  let F := FractionRing S
  let gen : σ → F := algebraMap S F ∘ MvPolynomial.X
  have halg_mem : ∀ r : S, algebraMap S F r ∈ Algebra.adjoin K (Set.range gen) := by
    intro r
    induction r using MvPolynomial.induction_on with
    | C c =>
      have hc : algebraMap S F (MvPolynomial.C c) = algebraMap K F c := by
        rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply K S F]
      rw [hc]
      exact Subalgebra.algebraMap_mem _ c
    | add r₁ r₂ hr₁ hr₂ => rw [map_add]; exact Subalgebra.add_mem _ hr₁ hr₂
    | mul_X r₁ s hr₁ =>
      rw [map_mul]
      exact Subalgebra.mul_mem _ hr₁ (Algebra.subset_adjoin ⟨s, rfl⟩)
  have : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range gen)) F := by
    refine ⟨fun x ↦ ?_⟩
    obtain ⟨⟨p, q⟩, h⟩ := IsLocalization.mk'_surjective (nonZeroDivisors S) x
    have hpq : algebraMap S F p / algebraMap S F q.1 = x := by
      rw [← IsFractionRing.mk'_eq_div]
      exact h
    let QPoly : Polynomial (Algebra.adjoin K (Set.range gen)) :=
      Polynomial.C ⟨algebraMap S F q.1, halg_mem q.1⟩ * Polynomial.X -
        Polynomial.C ⟨algebraMap S F p, halg_mem p⟩
    refine ⟨QPoly, ?_, ?_⟩
    · intro hQ0
      have hlc := congrArg (fun poly : Polynomial (Algebra.adjoin K (Set.range gen)) ↦
        (poly.coeff 1).1) hQ0
      have h1 : (QPoly.coeff 1).1 = algebraMap S F q.1 := by
        simp [QPoly]
      have h0 : ((0 : Polynomial (Algebra.adjoin K (Set.range gen))).coeff 1).1 = 0 := by
        simp
      rw [h1, h0, ← map_zero (algebraMap S F)] at hlc
      exact nonZeroDivisors.ne_zero q.2 (IsFractionRing.injective S F hlc)
    · have haev : Polynomial.aeval x QPoly = 0 := by
        simp only [QPoly, map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
        change algebraMap S F q.1 * x - algebraMap S F p = 0
        have hq0 : algebraMap S F q.1 ≠ 0 := by
          rw [← map_zero (algebraMap S F)]
          exact (IsFractionRing.injective S F).ne (nonZeroDivisors.ne_zero q.2)
        rw [← hpq, mul_div_cancel₀ _ hq0, sub_self]
      rw [Polynomial.aeval_def] at haev
      exact haev
  calc Algebra.trdeg K (FractionRing (MvPolynomial σ K))
      ≤ Cardinal.mk (Set.range gen) := Algebra.IsAlgebraic.trdeg_le_cardinalMk K (Set.range gen)
    _ ≤ Cardinal.lift.{u_1, u_2} (Cardinal.mk σ) := by
        have h2 : Cardinal.lift.{u_2, max u_1 u_2} (Cardinal.mk (Set.range gen)) ≤
            Cardinal.lift.{max u_1 u_2, u_2} (Cardinal.mk σ) :=
          Cardinal.mk_range_le_lift
        rw [Cardinal.lift_id'] at h2
        have h3 : Cardinal.lift.{max u_1 u_2, u_2} (Cardinal.mk σ) =
            Cardinal.lift.{u_1, u_2} (Cardinal.mk σ) := by
          rw [Cardinal.mk_fintype]
          simp only [Cardinal.lift_natCast]
        exact h2.trans_eq h3
    _ = Cardinal.lift.{u_1, u_2} (Fintype.card σ) := by rw [Cardinal.mk_fintype]

private lemma exists_annihilator_of_jacobi_combination
    {K σ : Type*} [Field K] [Fintype σ]
    {m k : ℕ} (hmN : m + k = Fintype.card σ)
    (ℬ : Fin (m + k) → MvPolynomial σ K) (g : MvPolynomial σ K) :
    ∃ H : MvPolynomial (Fin (m + k + 1)) K, H ≠ 0 ∧ MvPolynomial.aeval (Fin.snoc ℬ g) H = 0 ∧
      ∀ i : Fin (m + k + 1),
        MvPolynomial.pderiv i H = 0 ∨
          MvPolynomial.aeval (Fin.snoc ℬ g) (MvPolynomial.pderiv i H) ≠ 0 := by
  classical
  apply exists_minimal_totalDegree_of_not_algebraicIndependent
  intro hind
  let fMap : MvPolynomial (Fin (m + k + 1)) K →ₐ[K] FractionRing (MvPolynomial σ K) :=
    (IsScalarTower.toAlgHom K (MvPolynomial σ K) (FractionRing (MvPolynomial σ K))).comp
      (MvPolynomial.aeval (Fin.snoc ℬ g))
  have hinj : Function.Injective fMap :=
    (IsFractionRing.injective (MvPolynomial σ K) (FractionRing (MvPolynomial σ K))).comp
      (algebraicIndependent_iff_injective_aeval.1 hind)
  have h1 := lift_trdeg_le_of_injective fMap hinj
  rw [MvPolynomial.trdeg_of_isDomain] at h1
  have h2 := h1.trans (Cardinal.lift_le.2 (trdeg_fractionRing_mvPolynomial_le (K := K) (σ := σ)))
  have h3 : (Cardinal.mk (Fin (m + k + 1)) : Cardinal.{0}) ≤
      (Fintype.card σ : Cardinal.{0}) := by
    have h4 : Cardinal.lift.{max u_1 u_2, 0} (Cardinal.mk (Fin (m + k + 1))) ≤
        Cardinal.lift.{max u_1 u_2, 0} (Fintype.card σ : Cardinal.{0}) := by
      simpa only [Cardinal.lift_lift, Cardinal.lift_natCast] using h2
    exact Cardinal.lift_le.1 h4
  simp only [Cardinal.mk_fintype, Fintype.card_fin, Nat.cast_le] at h3
  omega

private lemma not_algebraicIndependent_of_jacobi_combination
    {K σ : Type*} [Field K] [CharZero K] [Finite σ]
    {m : ℕ} (f : Fin m → MvPolynomial σ K) (g : MvPolynomial σ K)
    (cIdx : Fin m ↪ σ)
    (hdet : ((jacobianMatrix f).submatrix (Function.Embedding.refl _) cIdx).det ≠ 0)
    (Δ : MvPolynomial σ K) (hΔ : Δ ≠ 0) (A : Fin m → MvPolynomial σ K)
    (hrel : ∀ s : σ, Δ * MvPolynomial.pderiv s g = ∑ b : Fin m, A b * MvPolynomial.pderiv s (f b)) :
    ¬ AlgebraicIndependent K (Fin.snoc f g) := by
  classical
  let _ := Fintype.ofFinite σ
  -- Step 1: Complete `cIdx` to a basis `ℬ` and lift the `m × m` minor to `Mfull`
  obtain ⟨k, eCompl, eSigma, hmN, hCast, hNat, hdisj⟩ := exists_compl_equiv_fin cIdx
  let ℬ : Fin (m + k) → MvPolynomial σ K := Fin.append f (fun j ↦ MvPolynomial.X (eCompl j))
  let cFull : Fin (m + k) ↪ σ := eSigma.toEmbedding
  let Mfull : Matrix (Fin (m + k)) (Fin (m + k)) (MvPolynomial σ K) :=
    (jacobianMatrix ℬ).submatrix (Function.Embedding.refl _) cFull
  have hMfull_det : Mfull.det =
      ((jacobianMatrix f).submatrix (Function.Embedding.refl _) cIdx).det := by
    rw [det_upper_block_id Mfull
      (fun j b ↦ by
        change MvPolynomial.pderiv (eSigma (Fin.castAdd k b)) (ℬ (Fin.natAdd m j)) = 0
        rw [hCast b]; dsimp only [ℬ]; rw [Fin.append_right, MvPolynomial.pderiv_X,
          Pi.single_eq_of_ne (hdisj b j).symm])
      (fun j₁ j₂ ↦ by
        change MvPolynomial.pderiv (eSigma (Fin.natAdd m j₂)) (ℬ (Fin.natAdd m j₁)) =
          if j₁ = j₂ then 1 else 0
        rw [hNat j₂]; dsimp only [ℬ]; rw [Fin.append_right, MvPolynomial.pderiv_X]
        by_cases hj : j₁ = j₂
        · subst hj; simp
        · simp [hj, eCompl.injective.ne hj])]
    congr 1; refine Matrix.ext fun a b ↦ ?_
    change MvPolynomial.pderiv (eSigma (Fin.castAdd k b)) (ℬ (Fin.castAdd k a)) =
      MvPolynomial.pderiv (cIdx b) (f a)
    rw [hCast b]; dsimp only [ℬ]; rw [Fin.append_left]
  have hMfull_ne : Mfull.det ≠ 0 := hMfull_det ▸ hdet
  -- Step 2: Obtain a minimal total-degree annihilator `H` of `(ℬ, g)`
  obtain ⟨H, hH_ne, hH_ev, hH_min⟩ := exists_annihilator_of_jacobi_combination hmN ℬ g
  -- Step 3: Differentiate `H(ℬ, g) = 0` to place `v'` in `ker(Mfullᵀ)` and kill `∂H/∂Y_{m+j}`
  let v : Fin (m + k) → MvPolynomial σ K :=
    fun i ↦ Δ * MvPolynomial.aeval (Fin.snoc ℬ g) (MvPolynomial.pderiv i.castSucc H)
  let cLast : MvPolynomial σ K :=
    MvPolynomial.aeval (Fin.snoc ℬ g) (MvPolynomial.pderiv (Fin.last (m + k)) H)
  let v' : Fin (m + k) → MvPolynomial σ K :=
    Fin.append (fun b ↦ v (Fin.castAdd k b) + cLast * A b)
      (fun j ↦ v (Fin.natAdd m j))
  have hMv' : Mfullᵀ.mulVec v' = 0 := by
    refine _root_.funext fun idx ↦ ?_
    let s := cFull idx
    have hs := congrArg (MvPolynomial.pderiv s) hH_ev
    rw [map_zero, MvPolynomial.pderiv_aeval, Fin.sum_univ_succAbove _ (Fin.last _)] at hs
    simp only [Fin.succAbove_last, Fin.snoc_castSucc, Fin.snoc_last] at hs
    have hmulΔ : Δ * (cLast * MvPolynomial.pderiv s g +
        ∑ x : Fin (m + k),
          MvPolynomial.aeval (Fin.snoc ℬ g) (MvPolynomial.pderiv x.castSucc H) *
            MvPolynomial.pderiv s (ℬ x)) = 0 := by
      have hs' : cLast * MvPolynomial.pderiv s g +
          ∑ x : Fin (m + k),
            MvPolynomial.aeval (Fin.snoc ℬ g) (MvPolynomial.pderiv x.castSucc H) *
              MvPolynomial.pderiv s (ℬ x) = 0 := by
        simpa only [cLast, MvPolynomial.aeval_def, MvPolynomial.algebraMap_eq] using hs
      rw [hs', mul_zero]
    rw [mul_add, Finset.mul_sum] at hmulΔ
    have hrel_s : Δ * (cLast * MvPolynomial.pderiv s g) =
        ∑ b : Fin m, (cLast * A b) * MvPolynomial.pderiv s (ℬ (Fin.castAdd k b)) := by
      calc Δ * (cLast * MvPolynomial.pderiv s g)
          = cLast * (Δ * MvPolynomial.pderiv s g) := by ring
        _ = cLast * ∑ b : Fin m, A b * MvPolynomial.pderiv s (f b) := by rw [hrel s]
        _ = ∑ b : Fin m, (cLast * A b) * MvPolynomial.pderiv s (ℬ (Fin.castAdd k b)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          dsimp only [ℬ]; rw [Fin.append_left, mul_assoc]
    change (∑ i : Fin (m + k), MvPolynomial.pderiv s (ℬ i) * v' i) = 0
    rw [← hmulΔ, Fin.sum_univ_add, Fin.sum_univ_add, hrel_s]
    simp only [v', v, Fin.append_left, Fin.append_right]
    have hsum1 : (∑ x : Fin m, MvPolynomial.pderiv s (ℬ (Fin.castAdd k x)) *
        (Δ * MvPolynomial.aeval (Fin.snoc ℬ g) (MvPolynomial.pderiv (Fin.castAdd k x).castSucc H) +
          cLast * A x)) =
        (∑ x : Fin m, cLast * A x * MvPolynomial.pderiv s (ℬ (Fin.castAdd k x))) +
          ∑ x : Fin m, Δ * (MvPolynomial.aeval (Fin.snoc ℬ g)
            (MvPolynomial.pderiv (Fin.castAdd k x).castSucc H) *
            MvPolynomial.pderiv s (ℬ (Fin.castAdd k x))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      ring
    have hsum2 : (∑ x : Fin k, MvPolynomial.pderiv s (ℬ (Fin.natAdd m x)) *
        (Δ * MvPolynomial.aeval (Fin.snoc ℬ g) (MvPolynomial.pderiv (Fin.natAdd m x).castSucc H))) =
        ∑ x : Fin k, Δ * (MvPolynomial.aeval (Fin.snoc ℬ g)
          (MvPolynomial.pderiv (Fin.natAdd m x).castSucc H) *
          MvPolynomial.pderiv s (ℬ (Fin.natAdd m x))) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      ring
    rw [hsum1, hsum2, add_assoc]
  have hadj : Mfullᵀ.det • v' = 0 := by
    have hmul := congrArg (Mfullᵀ.adjugate.mulVec) hMv'
    rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
      Matrix.one_mulVec] at hmul
    exact hmul
  have hdet' : Mfullᵀ.det ≠ 0 := by rw [Matrix.det_transpose]; exact hMfull_ne
  have hpderiv_compl : ∀ j : Fin k,
      MvPolynomial.pderiv (Fin.castAdd 1 (Fin.natAdd m j)) H = 0 := by
    intro j
    have hj0 := congr_fun hadj (Fin.natAdd m j)
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v', Fin.append_right, v] at hj0
    rcases mul_eq_zero.1 hj0 with h0 | hj1
    · exact absurd h0 hdet'
    · rcases mul_eq_zero.1 hj1 with h0 | hj2
      · exact absurd h0 hΔ
      · rcases hH_min (Fin.castAdd 1 (Fin.natAdd m j)) with hpi | hne
        · exact hpi
        · exact absurd hj2 hne
  -- Step 4: Descend `H` to `Fin (m + 1)` and contradict `AlgebraicIndependent K (Fin.snoc f g)`
  have heInc_inj : Function.Injective
      (Fin.snoc (fun b : Fin m ↦ Fin.castAdd 1 (Fin.castAdd k b)) (Fin.last (m + k))) := by
    intro x
    refine Fin.lastCases
      (fun y hxy ↦ Fin.lastCases (fun _ ↦ rfl) (fun b h ↦ by
        simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.ext_iff, Fin.val_last,
          Fin.val_castAdd] at h
        omega) y hxy)
      (fun a y hxy ↦ Fin.lastCases (fun h ↦ by
        simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.ext_iff, Fin.val_last,
          Fin.val_castAdd] at h
        omega) (fun b h ↦ by
        simp only [Fin.snoc_castSucc, Fin.ext_iff, Fin.val_castAdd] at h
        exact congrArg Fin.castSucc (Fin.ext h)) y hxy) x
  let eInc : Fin (m + 1) ↪ Fin (m + k + 1) :=
    ⟨Fin.snoc (fun b : Fin m ↦ Fin.castAdd 1 (Fin.castAdd k b)) (Fin.last _), heInc_inj⟩
  have hzero_H : ∀ idx : Fin (m + k + 1), idx ∉ Set.range eInc → MvPolynomial.pderiv idx H = 0 := by
    intro idx
    refine Fin.lastCases
      (fun hnot ↦ absurd ⟨Fin.last m, by simp [eInc]⟩ hnot)
      (fun j hnot ↦ Fin.addCases
        (fun b h ↦ absurd ⟨b.castSucc, Fin.ext (by simp [eInc])⟩ h)
        (fun j' _ ↦ hpderiv_compl j') j hnot) idx
  obtain ⟨H', rfl⟩ := rename_of_forall_not_mem_vars_pderiv eInc H hzero_H
  have hcomp : Fin.snoc ℬ g ∘ eInc = Fin.snoc f g := by
    refine _root_.funext fun x ↦ ?_
    rcases Fin.eq_castSucc_or_eq_last x with ⟨b, rfl⟩ | rfl
    · have he : eInc b.castSucc = (Fin.castAdd k b).castSucc :=
        Fin.ext (by simp [eInc])
      dsimp only [Function.comp_apply]
      rw [he, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact Fin.append_left f _ b
    · have he : eInc (Fin.last m) = Fin.last (m + k) := by simp [eInc]
      dsimp only [Function.comp_apply]
      rw [he, Fin.snoc_last, Fin.snoc_last]
  have hH'_ne : H' ≠ 0 := fun h0 ↦ hH_ne (by rw [h0, map_zero])
  have hH'_ev : MvPolynomial.aeval (Fin.snoc f g) H' = 0 := by
    rw [← hcomp, ← MvPolynomial.aeval_rename]
    exact hH_ev
  intro hind
  exact absurd (algebraicIndependent_iff.1 hind H' hH'_ev) hH'_ne

private lemma exists_det_submatrix_ne_zero_of_linearIndependent
    {K σ : Type*} [Field K] [Finite σ] :
    ∀ {m : ℕ} (f : Fin m → MvPolynomial σ K),
      LinearIndependent (FractionRing (MvPolynomial σ K))
        (fun i : Fin m ↦ fun s : σ ↦
          algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K))
            (MvPolynomial.pderiv s (f i))) →
      ∃ cIdx : Fin m ↪ σ, ((jacobianMatrix f).submatrix (Function.Embedding.refl _) cIdx).det ≠ 0
  | 0, _, _ => ⟨⟨Fin.elim0, fun a _ _ ↦ a.elim0⟩, by simp [Matrix.det_fin_zero]⟩
  | k + 1, f, hind => by
    classical
    let _ := Fintype.ofFinite σ
    let S := MvPolynomial σ K
    let F := FractionRing S
    let r : Fin (k + 1) → (σ → F) := fun i s ↦ algebraMap S F (MvPolynomial.pderiv s (f i))
    have : Nonempty σ := by
      by_contra h
      rw [not_nonempty_iff] at h
      exact hind.ne_zero 0 (_root_.funext fun s ↦ False.elim (IsEmpty.false s))
    -- Step 1: Extract a nonzero `k × k` minor `c₀` and assume `(k + 1) × (k + 1)` borders vanish
    have hind' : LinearIndependent F (fun i : Fin k ↦ r i.castSucc) :=
      hind.comp Fin.castSucc (fun a b h ↦ Fin.castSucc_injective k h)
    obtain ⟨c₀, hc₀⟩ := exists_det_submatrix_ne_zero_of_linearIndependent (f ∘ Fin.castSucc) hind'
    by_contra hnone
    push Not at hnone
    let B : σ → Matrix (Fin (k + 1)) (Fin (k + 1)) F := fun s ↦
      Matrix.of fun i j ↦ r i (Fin.snoc (α := fun _ ↦ σ) c₀ s j)
    have hBdet : ∀ s : σ, (B s).det = 0 := by
      intro s
      by_cases hs : s ∈ Set.range c₀
      · obtain ⟨b, rfl⟩ := hs
        exact Matrix.det_zero_of_column_eq (Fin.castSucc_ne_last b) fun i ↦ by
          simp [B]
      · have hcFull_inj : Function.Injective (Fin.snoc (α := fun _ ↦ σ) c₀ s) := by
          intro x
          refine Fin.lastCases
            (fun y hxy ↦ Fin.lastCases (fun _ ↦ rfl) (fun b h ↦ by
              simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
              exact absurd ⟨b, h.symm⟩ hs) y hxy)
            (fun a y hxy ↦ Fin.lastCases (fun h ↦ by
              simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
              exact absurd ⟨a, h⟩ hs)
              (fun b h ↦ by
                simp only [Fin.snoc_castSucc] at h
                exact congrArg Fin.castSucc (c₀.injective h)) y hxy) x
        let cFull : Fin (k + 1) ↪ σ := ⟨Fin.snoc (α := fun _ ↦ σ) c₀ s, hcFull_inj⟩
        have hEq :
            ((jacobianMatrix f).submatrix (Function.Embedding.refl _) cFull).map (algebraMap S F) =
              B s := rfl
        rw [← hEq, det_map_eq, hnone cFull, map_zero]
    -- Step 2: Cofactor expansion along the last column yields a nontrivial linear relation
    let M₀F : Matrix (Fin k) (Fin k) F :=
      ((jacobianMatrix (f ∘ Fin.castSucc)).submatrix (Function.Embedding.refl _) c₀).map
        (algebraMap S F)
    have hM₀F : M₀F.det ≠ 0 := by
      dsimp only [M₀F]
      rw [det_map_eq, ← map_zero (algebraMap S F)]
      exact (IsFractionRing.injective S F).ne hc₀
    let α : Fin k → F := fun a ↦
      (-1 : F) ^ ((a : ℕ) + k) * ((B (Classical.arbitrary σ)).submatrix a.castSucc.succAbove
        (Fin.last k).succAbove).det
    have hlin : (M₀F.det • r (Fin.last k) + ∑ a : Fin k, α a • r a.castSucc) = 0 := by
      ext s
      have hs := hBdet s
      rw [Matrix.det_succ_column (B s) (Fin.last k), Fin.sum_univ_castSucc] at hs
      have hsub_last :
          (B s).submatrix (Fin.last k).succAbove (Fin.last k).succAbove = M₀F := by
        ext a b
        have h1 : (Fin.last k).succAbove a = a.castSucc :=
          Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_last a)
        have h2 : (Fin.last k).succAbove b = b.castSucc :=
          Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_last b)
        simp only [Matrix.submatrix_apply, h1, h2, B, M₀F, r, jacobianMatrix_apply,
          Matrix.map_apply, Matrix.of_apply, Fin.snoc_castSucc, Function.comp_apply,
          Function.Embedding.refl_apply]
      have hsub_cast : ∀ a : Fin k,
          (B s).submatrix a.castSucc.succAbove (Fin.last k).succAbove =
            (B (Classical.arbitrary σ)).submatrix a.castSucc.succAbove (Fin.last k).succAbove := by
        intro a; ext i j
        have hj : (Fin.last k).succAbove j = j.castSucc :=
          Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_last j)
        simp only [Matrix.submatrix_apply, hj, B, Matrix.of_apply, Fin.snoc_castSucc]
      simp only [Fin.val_last, B, Matrix.of_apply, Fin.snoc_last] at hs
      rw [hsub_last] at hs
      have hpow : (-1 : F) ^ (k + k) = 1 := by
        rw [← two_mul, pow_mul]; norm_num
      rw [hpow, one_mul] at hs
      have hsum_cast :
          (∑ x : Fin k, (-1 : F) ^ ((x.castSucc : ℕ) + k) * r x.castSucc s *
              ((Matrix.of fun i j ↦ r i (Fin.snoc (α := fun _ ↦ σ) c₀ s j)).submatrix
                x.castSucc.succAbove (Fin.last k).succAbove).det) =
            ∑ a : Fin k, α a • r a.castSucc s := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hsub := hsub_cast a
        dsimp only [B] at hsub
        rw [hsub]
        simp only [α, Fin.val_castSucc, smul_eq_mul]
        ring
      rw [hsum_cast] at hs
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.zero_apply] at hs ⊢
      rw [mul_comm (r (Fin.last k) s) M₀F.det, add_comm] at hs
      exact hs
    let c : Fin (k + 1) → F := Fin.snoc α M₀F.det
    have hcomb : ∑ i : Fin (k + 1), c i • r i = 0 := by
      rw [Fin.sum_univ_castSucc]
      have h1 : (∑ i : Fin k, c i.castSucc • r i.castSucc) = ∑ i : Fin k, α i • r i.castSucc :=
        Finset.sum_congr rfl fun i _ ↦ by
          dsimp only [c]
          rw [Fin.snoc_castSucc]
      have h2 : c (Fin.last k) = M₀F.det := by simp [c]
      rw [h1, h2, add_comm]
      exact hlin
    have hc_last := linearIndependent_iff'.1 hind Finset.univ c hcomb (Fin.last k)
      (Finset.mem_univ _)
    have hc_val : c (Fin.last k) = M₀F.det := by simp [c]
    have h0 : M₀F.det = 0 := hc_val ▸ hc_last
    exact hM₀F h0

/-- **Jacobian necessity in characteristic zero**: every algebraically independent tuple
`Q : Fin d → MvPolynomial σ K` over a field `K` of characteristic zero (`[Finite σ]`) admits a
`d × d` submatrix of `MvPolynomial.jacobianMatrix Q` with nonzero determinant. -/
theorem exists_det_submatrix_ne_zero_of_algebraicIndependent
    {K σ : Type*} [Field K] [CharZero K] [Finite σ] :
    ∀ {d : ℕ} (Q : Fin d → MvPolynomial σ K),
      AlgebraicIndependent K Q →
      ∃ cIdx : Fin d ↪ σ, ((jacobianMatrix Q).submatrix (Function.Embedding.refl _) cIdx).det ≠ 0
  | 0, _, _ => ⟨⟨Fin.elim0, fun a _ _ ↦ a.elim0⟩, by simp [Matrix.det_fin_zero]⟩
  | m + 1, Q, hind => by
    classical
    let S := MvPolynomial σ K
    let F := FractionRing S
    let f : Fin m → S := Q ∘ Fin.castSucc
    let g : S := Q (Fin.last m)
    have hQg : Fin.snoc f g = Q := by
      refine _root_.funext fun i ↦ ?_
      rcases Fin.eq_castSucc_or_eq_last i with ⟨b, rfl⟩ | rfl
      · simp [f]
      · simp [g]
    -- Step 1: Inductive `m × m` minor of `f` gives `F`-linear independence of `r 0, …, r (m - 1)`
    have hfind : AlgebraicIndependent K f :=
      hind.comp Fin.castSucc (fun a b h ↦ Fin.castSucc_injective m h)
    obtain ⟨cIdx, hdet⟩ := exists_det_submatrix_ne_zero_of_algebraicIndependent f hfind
    let r : Fin (m + 1) → (σ → F) := fun i s ↦ algebraMap S F (MvPolynomial.pderiv s (Q i))
    have hind_f : LinearIndependent F (fun b : Fin m ↦ r b.castSucc) := by
      rw [linearIndependent_iff']
      intro T c hT b hbT
      let M₀F : Matrix (Fin m) (Fin m) F :=
        ((jacobianMatrix f).submatrix (Function.Embedding.refl _) cIdx).map (algebraMap S F)
      let cFull : Fin m → F := fun i ↦ if i ∈ T then c i else 0
      have hMc : M₀Fᵀ.mulVec cFull = 0 := by
        ext j
        have hj := congr_fun hT (cIdx j)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M₀F, Matrix.map_apply,
          Matrix.submatrix_apply, jacobianMatrix_apply, cFull,
          Function.Embedding.refl_apply, Pi.zero_apply]
        have hj_filter : (∑ i : Fin m,
            algebraMap S F (MvPolynomial.pderiv (cIdx j) (f i)) * (if i ∈ T then c i else 0)) =
            ∑ x ∈ T, c x * r x.castSucc (cIdx j) := by
          have hite : ∀ i : Fin m,
              algebraMap S F (MvPolynomial.pderiv (cIdx j) (f i)) * (if i ∈ T then c i else 0) =
                if i ∈ T then c i * r i.castSucc (cIdx j) else 0 := by
            intro i; split_ifs <;> simp [r, f, mul_comm]
          simp_rw [hite]
          rw [Finset.sum_ite_mem, Finset.univ_inter]
        rw [hj_filter, hj]
      have hMdet : M₀Fᵀ.det ≠ 0 := by
        rw [Matrix.det_transpose]
        dsimp only [M₀F]
        rw [det_map_eq, ← map_zero (algebraMap S F)]
        exact (IsFractionRing.injective S F).ne hdet
      have hadj : M₀Fᵀ.det • cFull = 0 := by
        have hmul := congrArg (M₀Fᵀ.adjugate.mulVec) hMc
        rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
          Matrix.one_mulVec] at hmul
        exact hmul
      have hb0 : M₀Fᵀ.det * cFull b = 0 := congr_fun hadj b
      rcases mul_eq_zero.1 hb0 with h0 | hb1
      · exact absurd h0 hMdet
      · simp only [cFull, hbT, ↓reduceIte] at hb1
        exact hb1
    -- Step 2: Show `r m ∉ span_F {r 0, …, r (m - 1)}` by clearing denominators and applying Step 4
    have hnot_span :
        r (Fin.last m) ∉ Submodule.span F (Set.range (fun b : Fin m ↦ r b.castSucc)) := by
      intro hmem
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
      obtain ⟨c, hc⟩ := hmem
      have hex : ∀ b : Fin m,
          ∃ sec : S × nonZeroDivisors S, IsLocalization.mk' F sec.1 sec.2 = c b :=
        fun b ↦ IsLocalization.mk'_surjective (nonZeroDivisors S) (c b)
      let numS : Fin m → S := fun b ↦ (Classical.choose (hex b)).1
      let denS : Fin m → nonZeroDivisors S := fun b ↦ (Classical.choose (hex b)).2
      have hsec : ∀ b : Fin m, IsLocalization.mk' F (numS b) (denS b) = c b :=
        fun b ↦ Classical.choose_spec (hex b)
      let Δ : S := ∏ b : Fin m, (denS b : S)
      have hΔ : Δ ≠ 0 := Finset.prod_ne_zero_iff.2 fun b _ ↦ nonZeroDivisors.ne_zero (denS b).2
      let A : Fin m → S := fun b ↦ numS b * ∏ b' ∈ Finset.univ.erase b, (denS b' : S)
      have hrel : ∀ s : σ, Δ * MvPolynomial.pderiv s g =
          ∑ b : Fin m, A b * MvPolynomial.pderiv s (f b) := by
        intro s
        apply IsFractionRing.injective S F
        simp only [map_mul, map_sum, Δ, A, map_prod]
        have hcs : (∑ i : Fin m, c i * r i.castSucc s) = r (Fin.last m) s := by
          have h1 := congr_fun hc s
          simpa [Finsupp.sum_fintype, smul_eq_mul] using h1
        dsimp only [r, g, f] at hcs
        rw [← hcs, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        have hcb : (∏ x : Fin m, algebraMap S F (denS x : S)) * c b =
            algebraMap S F (numS b) * ∏ x ∈ Finset.univ.erase b, algebraMap S F (denS x : S) := by
          rw [← hsec b, IsFractionRing.mk'_eq_div, ← Finset.mul_prod_erase Finset.univ _
            (Finset.mem_univ b)]
          have hne0 : algebraMap S F (denS b : S) ≠ 0 := by
            rw [← map_zero (algebraMap S F)]
            exact (IsFractionRing.injective S F).ne (nonZeroDivisors.ne_zero (denS b).2)
          field_simp [hne0]
        calc (∏ x : Fin m, algebraMap S F (denS x : S)) *
              (c b * algebraMap S F (MvPolynomial.pderiv s (Q b.castSucc)))
            = ((∏ x : Fin m, algebraMap S F (denS x : S)) * c b) *
                algebraMap S F (MvPolynomial.pderiv s (Q b.castSucc)) := by ring
          _ = algebraMap S F (numS b) *
                (∏ x ∈ Finset.univ.erase b, algebraMap S F (denS x : S)) *
                algebraMap S F (MvPolynomial.pderiv s (Q b.castSucc)) := by rw [hcb]
      exact not_algebraicIndependent_of_jacobi_combination f g cIdx hdet Δ hΔ A hrel
        (hQg ▸ hind)
    -- Step 3: Conclude `LinearIndependent F r` and extract an `(m + 1) × (m + 1)` nonzero minor
    have hind_full : LinearIndependent F r := by
      rw [linearIndependent_iff']
      intro T c hT i hiT
      let cAll : Fin (m + 1) → F := fun j ↦ if j ∈ T then c j else 0
      have hAll : (∑ b : Fin m, cAll b.castSucc • r b.castSucc) +
          cAll (Fin.last m) • r (Fin.last m) = 0 := by
        have hsplit : (∑ j : Fin (m + 1), cAll j • r j) =
            (∑ b : Fin m, cAll b.castSucc • r b.castSucc) +
              cAll (Fin.last m) • r (Fin.last m) :=
          Fin.sum_univ_castSucc (fun j ↦ cAll j • r j)
        have h1 : (∑ j : Fin (m + 1), cAll j • r j) = ∑ j ∈ T, c j • r j := by
          have hite : ∀ j : Fin (m + 1),
              cAll j • r j = if j ∈ T then c j • r j else 0 := by
            intro j; split_ifs <;> simp [cAll, *]
          simp_rw [hite]
          rw [Finset.sum_ite_mem, Finset.univ_inter]
        rw [← hsplit, h1, hT]
      have hlast0 : cAll (Fin.last m) = 0 := by
        by_contra hne0
        have hmem : r (Fin.last m) ∈
            Submodule.span F (Set.range (fun b : Fin m ↦ r b.castSucc)) := by
          rw [Submodule.mem_span_range_iff_exists_fun]
          refine ⟨fun b ↦ -(cAll b.castSucc) / cAll (Fin.last m), ?_⟩
          calc (∑ b : Fin m, (-(cAll b.castSucc) / cAll (Fin.last m)) • r b.castSucc)
              = (-(cAll (Fin.last m))⁻¹) • ∑ b : Fin m, cAll b.castSucc • r b.castSucc := by
                rw [Finset.smul_sum]
                refine Finset.sum_congr rfl fun b _ ↦ ?_
                rw [smul_smul]; ring_nf
            _ = (-(cAll (Fin.last m))⁻¹) • -(cAll (Fin.last m) • r (Fin.last m)) := by
                congr 1; exact eq_neg_of_add_eq_zero_left hAll
            _ = r (Fin.last m) := by
                rw [smul_neg, neg_smul, neg_neg]
                exact inv_smul_smul₀ hne0 (r (Fin.last m))
        exact hnot_span hmem
      have hinit0 : ∀ b : Fin m, cAll b.castSucc = 0 := by
        have hsum_init : ∑ b : Fin m, cAll b.castSucc • r b.castSucc = 0 := by
          simpa [hlast0] using hAll
        intro b
        exact linearIndependent_iff'.1 hind_f Finset.univ (fun b' ↦ cAll b'.castSucc)
          hsum_init b (Finset.mem_univ b)
      have hi0 : cAll i = 0 := Fin.lastCases hlast0 hinit0 i
      simpa [cAll, hiT] using hi0
    exact exists_det_submatrix_ne_zero_of_linearIndependent Q hind_full

/-- **Jacobian criterion for algebraic independence in characteristic zero**: over a field `K` of
characteristic zero and a finite variable index set `σ`, a tuple `Q : Fin d → MvPolynomial σ K` is
algebraically independent over `K` if and only if `MvPolynomial.jacobianMatrix Q` admits a `d × d`
minor with nonzero determinant. -/
theorem algebraicIndependent_iff_exists_det_submatrix_ne_zero
    {K σ : Type*} [Field K] [CharZero K] [Finite σ] {d : ℕ}
    (Q : Fin d → MvPolynomial σ K) :
    AlgebraicIndependent K Q ↔
      ∃ cIdx : Fin d ↪ σ, ((jacobianMatrix Q).submatrix (Function.Embedding.refl _) cIdx).det ≠ 0 :=
  ⟨exists_det_submatrix_ne_zero_of_algebraicIndependent Q,
    fun ⟨cIdx, hdet⟩ ↦ algebraicIndependent_of_det_submatrix_ne_zero cIdx hdet⟩

end NecessityCharZero

/-! ### 4. Concrete benchmarks and positive-characteristic sharpness -/

section Benchmarks

/-- Concrete intended-domain witness in `ℚ[X_0, X_1]`: the elementary symmetric pair
`![X 0 + X 1, X 0 * X 1]` has Jacobian determinant `X 0 - X 1 ≠ 0` and is algebraically
independent over `ℚ`. -/
theorem algebraicIndependent_elementarySymm_two_rat :
    let Q : Fin 2 → MvPolynomial (Fin 2) ℚ :=
      ![_root_.MvPolynomial.X 0 + _root_.MvPolynomial.X 1,
        _root_.MvPolynomial.X 0 * _root_.MvPolynomial.X 1]
    (jacobianMatrix Q).det = _root_.MvPolynomial.X 0 - _root_.MvPolynomial.X 1 ∧
      AlgebraicIndependent ℚ Q := by
  dsimp only
  set Q : Fin 2 → MvPolynomial (Fin 2) ℚ :=
    ![_root_.MvPolynomial.X 0 + _root_.MvPolynomial.X 1,
      _root_.MvPolynomial.X 0 * _root_.MvPolynomial.X 1]
  have hdet : (jacobianMatrix Q).det = _root_.MvPolynomial.X 0 - _root_.MvPolynomial.X 1 := by
    rw [Matrix.det_fin_two]
    have h00 : jacobianMatrix Q 0 0 = 1 := by simp [Q, jacobianMatrix_apply]
    have h01 : jacobianMatrix Q 0 1 = 1 := by simp [Q, jacobianMatrix_apply]
    have h10 : jacobianMatrix Q 1 0 = _root_.MvPolynomial.X 1 := by
      simp [Q, jacobianMatrix_apply, Derivation.leibniz]
    have h11 : jacobianMatrix Q 1 1 = _root_.MvPolynomial.X 0 := by
      simp [Q, jacobianMatrix_apply, Derivation.leibniz]
    rw [h00, h01, h10, h11]
    ring
  refine ⟨hdet, algebraicIndependent_of_det_submatrix_ne_zero (Function.Embedding.refl _) ?_⟩
  have hsub : (jacobianMatrix Q).submatrix (Function.Embedding.refl _) (Function.Embedding.refl _) =
      jacobianMatrix Q := rfl
  rw [hsub, hdet]
  intro h0
  have hev := congrArg (MvPolynomial.eval ![0, 1]) h0
  simp at hev

/-- Sharpness of `[CharZero K]` in
`PaperLib.MvPolynomial.exists_det_submatrix_ne_zero_of_algebraicIndependent`: over `ZMod 2`, the
singleton tuple `fun _ : Fin 1 ↦ X () ^ 2` in `MvPolynomial Unit (ZMod 2)` is algebraically
independent over `ZMod 2`, yet every `1 × 1` minor of its Jacobian matrix vanishes. -/
theorem exists_char_two_algebraicIndependent_jacobianMatrix_det_eq_zero :
    ∃ Q : Fin 1 → MvPolynomial Unit (ZMod 2),
      AlgebraicIndependent (ZMod 2) Q ∧
        ∀ cIdx : Fin 1 ↪ Unit,
          ((jacobianMatrix Q).submatrix (Function.Embedding.refl _) cIdx).det = 0 := by
  let Q : Fin 1 → MvPolynomial Unit (ZMod 2) := fun _ ↦ (_root_.MvPolynomial.X ()) ^ 2
  refine ⟨Q, ?_, ?_⟩
  · refine algebraicIndependent_iff.2 fun P hP ↦ ?_
    by_contra hP_ne
    obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.2 hP_ne
    have hterm : ∀ s : Fin 1 →₀ ℕ,
        MvPolynomial.aeval Q (MvPolynomial.monomial s (P.coeff s)) =
          MvPolynomial.monomial (Finsupp.single () (2 * s 0)) (P.coeff s) := by
      intro s
      set c := P.coeff s
      have hs : s = Finsupp.single 0 (s 0) :=
        Finsupp.ext fun i ↦ by rw [Fin.eq_zero i, Finsupp.single_eq_same]
      conv_lhs => rw [hs]
      dsimp only [Q]
      rw [MvPolynomial.aeval_monomial, Finsupp.prod_single_index (by simp),
        MvPolynomial.algebraMap_eq, ← pow_mul, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.C_mul_monomial, mul_one]
    have hcoeff := congrArg (fun p ↦ p.coeff (Finsupp.single () (2 * m 0))) hP
    conv_lhs at hcoeff => rw [P.as_sum, map_sum]
    simp only [MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero,
      Pi.zero_apply] at hcoeff
    have hsum : (∑ x ∈ P.support,
        (MvPolynomial.aeval Q (MvPolynomial.monomial x (P.coeff x))).coeff
          (Finsupp.single () (2 * m 0))) = P.coeff m := by
      rw [Finset.sum_eq_single m]
      · rw [hterm m, MvPolynomial.coeff_monomial, ite_eq_left rfl]
      · intro s _ hsm
        rw [hterm s, MvPolynomial.coeff_monomial, ite_eq_right]
        intro heq
        apply hsm
        refine Finsupp.ext fun i ↦ ?_
        rw [Fin.eq_zero i]
        have hval := DFunLike.congr_fun heq ()
        simp only [Finsupp.single_eq_same] at hval
        omega
      · intro hnot; exact absurd hm hnot
    rw [hsum] at hcoeff
    exact MvPolynomial.mem_support_iff.1 hm hcoeff
  · intro cIdx
    rw [Matrix.det_fin_one]
    have hunit : cIdx 0 = () := rfl
    simp only [Matrix.submatrix_apply, Function.Embedding.refl_apply, hunit, jacobianMatrix_apply,
      Q]
    rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X, Pi.single_eq_same, mul_one]
    have htwo : (2 : MvPolynomial Unit (ZMod 2)) = 0 := by
      change algebraMap (ZMod 2) (MvPolynomial Unit (ZMod 2)) 2 = 0
      have h2 : (2 : ZMod 2) = 0 := by decide
      rw [h2, map_zero]
    simp [htwo]

end Benchmarks

end PaperLib.MvPolynomial
