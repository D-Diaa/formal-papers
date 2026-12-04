module

public import PaperLib.NumberTheory.CayleyHamiltonPseudorepGMA.GMADiagonalCompatibility

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Localization.Away.Basic
import TauCeti.LinearAlgebra.Matrix.Block

/-!
# Characteristic-Free Diagonal Determinant Compatibility for GMAs

This file proves characteristic-free diagonal determinant compatibility for a generalized matrix
algebra (GMA) structure `E` and a multiplicative polynomial determinant law `D`: over an arbitrary
commutative ring `A`, if every diagonal matrix unit `e = E.matrixUnit i a a` satisfies
`D(X e + (1 - e)) = X` in `A[X]`, then the pullback of `D` along the diagonal block embedding
`E.diagEmbedding` coincides with the canonical block-diagonal determinant law `diagDetLaw A d`,
and consequently the GMA trace form `E.traceLinearMap` equals `D.trace`.

The proof works in arbitrary characteristic by passing to the generic matrix polynomial ring
`P = A[{X_{i,a,b}}]`, localizing at the regular product `s` of all strict leading principal
minors, factoring each generic block matrix over `P[s⁻¹]` into elementary transvections and
diagonal matrices via block LDU decomposition, evaluating `D` on generators using unipotence
invariance and the rank-one idempotent hypothesis, and descending back via injectivity of
`P → P[s⁻¹]` and universal specialization.

## Main Results

* `GeneralizedMatrixAlgebra.isCompatibleDetLaw_of_rankOne_idems`: characteristic-free diagonal
  determinant compatibility from the rank-one idempotent condition `D(X e + (1 - e)) = X`.
* `GeneralizedMatrixAlgebra.traceLinearMap_eq_trace_of_isCompatibleDetLaw`: identification
  `E.traceLinearMap = D.trace` from diagonal compatibility.
* `GeneralizedMatrixAlgebra.traceLinearMap_eq_trace_of_rankOne_idems`: identification
  `E.traceLinearMap = D.trace` directly from the rank-one idempotent condition.
-/

open scoped TensorProduct Matrix Polynomial
open TensorProduct Polynomial

namespace GeneralizedMatrixAlgebra

public noncomputable section

universe u v w

section DiagonalCompatibility

variable {A : Type u} [CommRing A] {R : Type v} [Ring R] [Algebra A R] {r : ℕ} {d : Fin r → ℕ}

private def transDiagSubmonoid (n : ℕ) (L : Type*) [CommRing L] :
    Submonoid (Matrix (Fin n) (Fin n) L) :=
  Submonoid.closure
    ({ M | ∃ (a b : Fin n) (_ : a ≠ b) (c : L), M = 1 + Matrix.single a b c } ∪
      { M | ∃ v : Fin n → L, M = Matrix.diagonal v })

private def embedTopLeft {n : ℕ} {L : Type*} [CommRing L] :
    Matrix (Fin n) (Fin n) L →* Matrix (Fin (n + 1)) (Fin (n + 1)) L where
  toFun M := Matrix.of fun i j ↦ Fin.lastCases (Fin.lastCases (1 : L) (fun _ ↦ 0) j)
    (fun i' ↦ Fin.lastCases (0 : L) (fun j' ↦ M i' j') j) i
  map_one' := by
    ext i j; refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simp
    · simp [Fin.ne_of_gt (Fin.castSucc_lt_last j')]
    · simp [Fin.ne_of_lt (Fin.castSucc_lt_last i')]
    · simp [Matrix.one_apply, Fin.castSucc_inj]
  map_mul' M N := by
    ext i j; simp only [Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_castSucc]
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;> simp

private lemma embedTopLeft_mem_transDiag {n : ℕ} {L : Type*} [CommRing L]
    {M : Matrix (Fin n) (Fin n) L} (hM : M ∈ transDiagSubmonoid n L) :
    embedTopLeft M ∈ transDiagSubmonoid (n + 1) L := by
  induction hM using Submonoid.closure_induction with
  | mem X hX =>
    rcases hX with ⟨a, b, hab, c, rfl⟩ | ⟨v, rfl⟩
    · have heq : embedTopLeft (1 + Matrix.single a b c) =
          1 + Matrix.single a.castSucc b.castSucc c := by
        ext i j; refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · simp [embedTopLeft, Fin.ne_of_lt (Fin.castSucc_lt_last a)]
        · simp [embedTopLeft, Fin.ne_of_gt (Fin.castSucc_lt_last j'),
            Fin.ne_of_lt (Fin.castSucc_lt_last a)]
        · simp [embedTopLeft, Fin.ne_of_lt (Fin.castSucc_lt_last i'),
            Fin.ne_of_lt (Fin.castSucc_lt_last b)]
        · simp [embedTopLeft, Matrix.one_apply, Matrix.single_apply, Fin.castSucc_inj]
      rw [heq]; exact Submonoid.subset_closure
        (Or.inl ⟨a.castSucc, b.castSucc, fun h ↦ hab (Fin.castSucc_inj.mp h), c, rfl⟩)
    · have heq : embedTopLeft (Matrix.diagonal v) = Matrix.diagonal (Fin.snoc v (1 : L)) := by
        ext i j; refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · simp [embedTopLeft]
        · simp [embedTopLeft, Fin.ne_of_gt (Fin.castSucc_lt_last j')]
        · simp [embedTopLeft, Fin.ne_of_lt (Fin.castSucc_lt_last i')]
        · simp [embedTopLeft, Matrix.diagonal_apply, Fin.castSucc_inj]
      rw [heq]; exact Submonoid.subset_closure (Or.inr ⟨_, rfl⟩)
  | one => rw [map_one]; exact one_mem _
  | mul _ _ _ _ hX hY => rw [map_mul]; exact mul_mem hX hY

private lemma sum_transvections_mem_transDiag {n : ℕ} {L : Type*} [CommRing L]
    {α : Type*} (s : Finset α) (a b : α → Fin n) (c : α → L)
    (hne : ∀ x ∈ s, a x ≠ b x) (hortho : ∀ x ∈ s, ∀ y ∈ s, b x ≠ a y) :
    (1 + ∑ x ∈ s, Matrix.single (a x) (b x) (c x)) ∈ transDiagSubmonoid n L := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [one_mem]
  | insert x s hxs ih =>
    have hmul : 1 + ∑ y ∈ insert x s, Matrix.single (a y) (b y) (c y) =
        (1 + Matrix.single (a x) (b x) (c x)) * (1 + ∑ y ∈ s, Matrix.single (a y) (b y) (c y)) := by
      rw [Finset.sum_insert hxs, mul_add, add_mul, one_mul, mul_one, Finset.mul_sum]
      have hterm : ∀ y ∈ s,
          (1 + Matrix.single (a x) (b x) (c x)) * Matrix.single (a y) (b y) (c y) =
            Matrix.single (a y) (b y) (c y) := fun y hy ↦ by
        rw [add_mul, one_mul, Matrix.single_mul_single_of_ne _ _ _ _
          (hortho x (Finset.mem_insert_self _ _) y (Finset.mem_insert_of_mem hy)) _, add_zero]
      rw [Finset.sum_congr rfl hterm, add_assoc]
    rw [hmul]
    exact mul_mem
      (Submonoid.subset_closure (Or.inl ⟨a x, b x, hne x (Finset.mem_insert_self _ _), c x, rfl⟩))
      (ih (fun y hy ↦ hne y (Finset.mem_insert_of_mem hy))
        (fun y hy z hz ↦ hortho y (Finset.mem_insert_of_mem hy) z (Finset.mem_insert_of_mem hz)))

private def leadSubmatrix {n : ℕ} {L : Type*} (M : Matrix (Fin n) (Fin n) L) (k : ℕ)
    (hk : k ≤ n) : Matrix (Fin k) (Fin k) L :=
  M.submatrix (Fin.castLE hk) (Fin.castLE hk)

private lemma mem_transDiag_of_isUnit_leadMinors {L : Type*} [CommRing L] :
    ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) L),
      (∀ (k : ℕ) (hk : k < n), IsUnit (leadSubmatrix M k (Nat.le_of_lt hk)).det) →
      M ∈ transDiagSubmonoid n L
  | 0, M, _ => by
    rw [show M = Matrix.diagonal Fin.elim0 by ext i; exact i.elim0]
    exact Submonoid.subset_closure (Or.inr ⟨_, rfl⟩)
  | n + 1, M, hmin => by
    let B : Matrix (Fin n) (Fin n) L := leadSubmatrix M n (Nat.le_succ n)
    have hB_unit : IsUnit B.det := hmin n (Nat.lt_succ_self n)
    have hB_mem : B ∈ transDiagSubmonoid n L :=
      mem_transDiag_of_isUnit_leadMinors B fun k hk ↦ by
        have hsub : leadSubmatrix B k (Nat.le_of_lt hk) =
            leadSubmatrix M k (Nat.le_of_lt (Nat.lt_succ_of_lt hk)) := by ext i j; rfl
        rw [hsub]; exact hmin k (Nat.lt_succ_of_lt hk)
    let b : Fin n → L := fun i ↦ M i.castSucc (Fin.last n)
    let c : Fin n → L := fun j ↦ M (Fin.last n) j.castSucc
    let u : Fin n → L := B⁻¹ *ᵥ b; let v : Fin n → L := c ᵥ* B⁻¹
    let s : L := M (Fin.last n) (Fin.last n) - c ⬝ᵥ u
    let Lmat : Matrix (Fin (n + 1)) (Fin (n + 1)) L :=
      1 + ∑ k : Fin n, Matrix.single (Fin.last n) k.castSucc (v k)
    let Dmat : Matrix (Fin (n + 1)) (Fin (n + 1)) L :=
      embedTopLeft B * Matrix.diagonal (Fin.snoc (1 : Fin n → L) s)
    let Umat : Matrix (Fin (n + 1)) (Fin (n + 1)) L :=
      1 + ∑ k : Fin n, Matrix.single k.castSucc (Fin.last n) (u k)
    have hL_apply : ∀ i j : Fin (n + 1), Lmat i j = Fin.lastCases
        (Fin.lastCases (1 : L) (fun j' ↦ v j') j)
        (fun i' ↦ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) L) i'.castSucc j) i := by
      intro i j; simp only [Lmat, Matrix.add_apply, Matrix.sum_apply]
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · simp [Fin.ne_of_lt (Fin.castSucc_lt_last _)]
      · rw [Matrix.one_apply_ne (Fin.ne_of_gt (Fin.castSucc_lt_last j')), zero_add,
          Finset.sum_eq_single j' (fun k _ hk ↦ by simp [Fin.castSucc_inj, hk])
            (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
      · simp [Fin.ne_of_gt (Fin.castSucc_lt_last i')]
      · simp [Fin.ne_of_gt (Fin.castSucc_lt_last i')]
    have hU_apply : ∀ i j : Fin (n + 1), Umat i j = Fin.lastCases
        (Fin.lastCases (1 : L) (fun _ ↦ 0) j)
        (fun i' ↦ Fin.lastCases (u i') (fun j' ↦ (1 : Matrix (Fin n) (Fin n) L) i' j') j) i := by
      intro i j; simp only [Umat, Matrix.add_apply, Matrix.sum_apply]
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · simp [Fin.ne_of_lt (Fin.castSucc_lt_last _)]
      · simp [Fin.ne_of_gt (Fin.castSucc_lt_last j')]
      · rw [Matrix.one_apply_ne (Fin.ne_of_lt (Fin.castSucc_lt_last i')), zero_add,
          Finset.sum_eq_single i' (fun k _ hk ↦ by simp [Fin.castSucc_inj, hk])
            (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
      · simp [Matrix.one_apply, Fin.castSucc_inj, Fin.ne_of_gt (Fin.castSucc_lt_last j')]
    have hD_apply : ∀ i j : Fin (n + 1), Dmat i j = Fin.lastCases
        (Fin.lastCases s (fun _ ↦ 0) j)
        (fun i' ↦ Fin.lastCases (0 : L) (fun j' ↦ B i' j') j) i := fun i j ↦ by
      simp only [Dmat, Matrix.mul_diagonal]
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;>
        simp [embedTopLeft]
    have hBu : B *ᵥ u = b := by
      simp only [u, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hB_unit, Matrix.one_mulVec]
    have hvB : v ᵥ* B = c := by
      simp only [v, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul B hB_unit, Matrix.vecMul_one]
    have hLD_apply : ∀ i j : Fin (n + 1), (Lmat * Dmat) i j = Fin.lastCases
        (Fin.lastCases s (fun j' ↦ c j') j)
        (fun i' ↦ Fin.lastCases (0 : L) (fun j' ↦ B i' j') j) i := by
      intro i j; simp only [Matrix.mul_apply, Fin.sum_univ_castSucc, hL_apply, hD_apply]
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · simp
      · simp only [Fin.lastCases_last, Fin.lastCases_castSucc, mul_zero, add_zero]
        exact congrFun hvB j'
      · simp [Matrix.one_apply, Fin.ne_of_lt (Fin.castSucc_lt_last _)]
      · simp only [Fin.lastCases_castSucc, Matrix.one_apply, Fin.castSucc_inj]
        rw [Finset.sum_eq_single i' (fun k _ hki ↦ by simp [hki.symm])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp [Fin.ne_of_lt (Fin.castSucc_lt_last i')]
    have hfac : Lmat * Dmat * Umat = M := by
      ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_castSucc, hLD_apply, hU_apply]
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · simp only [Fin.lastCases_last, Fin.lastCases_castSucc, mul_one]
        change c ⬝ᵥ u + s = M (Fin.last n) (Fin.last n); simp [s]
      · simp only [Fin.lastCases_last, Fin.lastCases_castSucc, mul_zero, add_zero]
        rw [Finset.sum_eq_single j' (fun k _ hkj ↦ by simp [Matrix.one_apply_ne hkj])
          (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [c]
      · simp only [Fin.lastCases_last, Fin.lastCases_castSucc, zero_mul, add_zero]
        exact congrFun hBu i'
      · simp only [Fin.lastCases_last, Fin.lastCases_castSucc, zero_mul, add_zero]
        rw [Finset.sum_eq_single j' (fun k _ hkj ↦ by simp [Matrix.one_apply_ne hkj])
          (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [B, leadSubmatrix]; rfl
    rw [← hfac]
    exact mul_mem (mul_mem
      (sum_transvections_mem_transDiag Finset.univ _ _ v
        (fun k _ ↦ Fin.ne_of_gt (Fin.castSucc_lt_last k))
        (fun k _ _ _ ↦ Fin.ne_of_lt (Fin.castSucc_lt_last k)))
      (mul_mem (embedTopLeft_mem_transDiag hB_mem) (Submonoid.subset_closure (Or.inr ⟨_, rfl⟩))))
      (sum_transvections_mem_transDiag Finset.univ _ _ u
        (fun k _ ↦ Fin.ne_of_lt (Fin.castSucc_lt_last k))
        (fun _ _ j _ ↦ Fin.ne_of_gt (Fin.castSucc_lt_last j)))

private lemma isSMulRegular_C_mul_X_add_C {P : Type*} [CommRing P] {c r : P}
    (hc : IsSMulRegular P c) :
    IsSMulRegular (Polynomial P) (Polynomial.C c * Polynomial.X + Polynomial.C r) := by
  intro f g hfg
  have h0 : (Polynomial.C c * Polynomial.X + Polynomial.C r) * (f - g) = 0 := by
    rw [mul_sub, sub_eq_zero]; exact hfg
  by_contra hne
  have hsub : f - g ≠ 0 := sub_ne_zero.mpr hne
  let n := (f - g).natDegree
  have hcoeff := congrArg (fun p : Polynomial P ↦ p.coeff (n + 1)) h0
  simp only [Polynomial.coeff_zero, add_mul, Polynomial.coeff_add, mul_assoc,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_mul] at hcoeff
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self n), mul_zero, add_zero] at hcoeff
  exact hsub (Polynomial.leadingCoeff_eq_zero.mp
    (hc (by simpa [Polynomial.leadingCoeff, n] using hcoeff)))

private lemma isSMulRegular_det_generic {σ : Type*} :
    ∀ {n : ℕ} (ι : Fin n × Fin n ↪ σ),
      IsSMulRegular (MvPolynomial σ A)
        (Matrix.of fun a b : Fin n ↦ (MvPolynomial.X (ι (a, b)) : MvPolynomial σ A)).det
  | 0, _ => by simp [Matrix.det_isEmpty, IsSMulRegular.one]
  | n + 1, ι => by
    classical
    let v₀ : σ := ι (Fin.last n, Fin.last n); let σ' := { s : σ // s ≠ v₀ }
    let eσ : σ ≃ Option σ' :=
      { toFun := fun s ↦ if h : s = v₀ then none else some ⟨s, h⟩
        invFun := fun o ↦ o.elim v₀ Subtype.val
        left_inv := fun s ↦ by by_cases h : s = v₀ <;> simp [h]
        right_inv := fun o ↦ by cases o with | none => simp | some x => simp [x.2] }
    let ePoly : MvPolynomial σ A ≃ₐ[A] Polynomial (MvPolynomial σ' A) :=
      (MvPolynomial.renameEquiv A eσ).trans (MvPolynomial.optionEquivLeft A σ')
    have he_v₀ : ePoly (MvPolynomial.X v₀) = Polynomial.X := by simp [ePoly, eσ]
    have he_ne : ∀ {s : σ} (hs : s ≠ v₀),
        ePoly (MvPolynomial.X s) = Polynomial.C (MvPolynomial.X ⟨s, hs⟩) := fun hs ↦ by
      simp [ePoly, eσ, hs]
    let Xmat : Matrix (Fin (n + 1)) (Fin (n + 1)) (MvPolynomial σ A) :=
      Matrix.of fun a b ↦ MvPolynomial.X (ι (a, b))
    let ι' : Fin n × Fin n ↪ σ' :=
      ⟨fun p ↦ ⟨ι (p.1.castSucc, p.2.castSucc), fun h ↦
        Fin.ne_of_lt (Fin.castSucc_lt_last p.1) (congrArg Prod.fst (ι.injective h))⟩,
       fun p q h ↦ by
        have h' := ι.injective (congrArg Subtype.val h)
        exact Prod.ext (Fin.castSucc_inj.mp (congrArg Prod.fst h'))
          (Fin.castSucc_inj.mp (congrArg Prod.snd h'))⟩
    let Xprev : Matrix (Fin n) (Fin n) (MvPolynomial σ' A) :=
      Matrix.of fun a b ↦ MvPolynomial.X (ι' (a, b))
    have hdecomp : ∃ r₀ : MvPolynomial σ' A,
        (Xmat.map ePoly.toRingHom).det =
          Polynomial.C Xprev.det * Polynomial.X + Polynomial.C r₀ := by
      rw [Matrix.det_succ_row _ (Fin.last n), Fin.sum_univ_castSucc]
      have hlast : (-1 : Polynomial (MvPolynomial σ' A)) ^
          ((Fin.last n : ℕ) + (Fin.last n : ℕ)) *
          (Xmat.map ePoly.toRingHom) (Fin.last n) (Fin.last n) *
          ((Xmat.map ePoly.toRingHom).submatrix
            (Fin.last n).succAbove (Fin.last n).succAbove).det =
          Polynomial.C Xprev.det * Polynomial.X := by
        have hsub : (Xmat.map ePoly.toRingHom).submatrix
            (Fin.last n).succAbove (Fin.last n).succAbove = Polynomial.C.mapMatrix Xprev := by
          apply Matrix.ext; intro a b
          simp only [Matrix.submatrix_apply, Matrix.map_apply, Fin.succAbove_last,
            RingHom.mapMatrix_apply, Xmat, Xprev, Matrix.of_apply]
          exact he_ne (ι' (a, b)).2
        rw [show (-1 : Polynomial (MvPolynomial σ' A)) ^
            ((Fin.last n : ℕ) + (Fin.last n : ℕ)) = 1 by simp [← two_mul, pow_mul],
          one_mul, show (Xmat.map ePoly.toRingHom) (Fin.last n) (Fin.last n) = Polynomial.X by
            simpa [Xmat, v₀] using he_v₀,
          hsub, ← RingHom.map_det Polynomial.C Xprev, mul_comm]
      have hrest : ∀ j : Fin n, ∃ rj : MvPolynomial σ' A,
          (-1 : Polynomial (MvPolynomial σ' A)) ^ ((Fin.last n : ℕ) + (j.castSucc : ℕ)) *
            (Xmat.map ePoly.toRingHom) (Fin.last n) j.castSucc *
            ((Xmat.map ePoly.toRingHom).submatrix
              (Fin.last n).succAbove j.castSucc.succAbove).det = Polynomial.C rj := by
        intro j
        have hj_ne : ι (Fin.last n, j.castSucc) ≠ v₀ := fun h ↦
          Fin.ne_of_lt (Fin.castSucc_lt_last j) (congrArg Prod.snd (ι.injective h))
        have hsub_ne : ∀ a b : Fin n,
            ι ((Fin.last n).succAbove a, j.castSucc.succAbove b) ≠ v₀ := fun a b h ↦
          Fin.ne_of_lt (Fin.castSucc_lt_last a)
            (by simpa [Fin.succAbove_last] using congrArg Prod.fst (ι.injective h))
        let Mj : Matrix (Fin n) (Fin n) (MvPolynomial σ' A) := Matrix.of fun a b ↦
          MvPolynomial.X ⟨ι ((Fin.last n).succAbove a, j.castSucc.succAbove b), hsub_ne a b⟩
        refine ⟨(-1 : MvPolynomial σ' A) ^ ((Fin.last n : ℕ) + (j.castSucc : ℕ)) *
          MvPolynomial.X ⟨ι (Fin.last n, j.castSucc), hj_ne⟩ * Mj.det, ?_⟩
        rw [map_mul, map_mul, map_pow, map_neg, map_one, RingHom.map_det]; congr 1
        · congr 1; simpa [Xmat] using he_ne hj_ne
        · congr 1; apply Matrix.ext; intro a b
          simp only [Matrix.submatrix_apply, Matrix.map_apply, RingHom.mapMatrix_apply, Xmat, Mj,
            Matrix.of_apply]; exact he_ne (hsub_ne a b)
      choose rj hrj using hrest
      refine ⟨∑ j : Fin n, rj j, ?_⟩
      rw [hlast, add_comm, map_sum]; congr 1; exact Finset.sum_congr rfl fun j _ ↦ hrj j
    rcases hdecomp with ⟨r₀, hr₀⟩
    intro a b hab
    apply ePoly.injective
    apply isSMulRegular_C_mul_X_add_C (isSMulRegular_det_generic ι') (r := r₀)
    have hdet : (Xmat.map ePoly.toRingHom).det = ePoly Xmat.det :=
      (RingHom.map_det ePoly.toRingHom Xmat).symm
    rw [← hr₀, hdet]
    change ePoly Xmat.det * ePoly a = ePoly Xmat.det * ePoly b
    rw [← map_mul, ← map_mul]; exact congrArg ePoly hab

private def blockUpdate {S : Type*} [CommRing S] (i : Fin r)
    (M : Matrix (Fin (d i)) (Fin (d i)) S) : ∀ j : Fin r, Matrix (Fin (d j)) (Fin (d j)) S :=
  Function.update 1 i M

private lemma blockUpdate_one {S : Type*} [CommRing S] (i : Fin r) :
    blockUpdate (d := d) i (1 : Matrix (Fin (d i)) (Fin (d i)) S) = 1 := by
  ext j a b; by_cases hj : j = i
  · subst hj; simp [blockUpdate]
  · simp [blockUpdate, hj]

private lemma blockUpdate_mul {S : Type*} [CommRing S] (i : Fin r)
    (M N : Matrix (Fin (d i)) (Fin (d i)) S) :
    blockUpdate (d := d) i (M * N) = blockUpdate (d := d) i M * blockUpdate (d := d) i N := by
  ext j a b; by_cases hj : j = i
  · subst hj; simp [blockUpdate]
  · simp [blockUpdate, hj]

private lemma list_prod_blockUpdate {S : Type*} [CommRing S]
    (M : ∀ i : Fin r, Matrix (Fin (d i)) (Fin (d i)) S) :
    ∀ (l : List (Fin r)), l.Nodup →
      ∀ (j : Fin r), (l.map fun i ↦ blockUpdate (d := d) i (M i)).prod j =
        if j ∈ l then M j else 1
  | [], _, j => by simp
  | i :: l, hnd, j => by
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.prod_cons, Pi.mul_apply, List.mem_cons]
    rw [list_prod_blockUpdate M l hnd.2 j]
    by_cases hj : j = i
    · subst hj; simp [blockUpdate, hnd.1]
    · simp [blockUpdate, hj]

private lemma eval_list_prod (D : PolynomialLaw.DeterminantLaw A R (∑ i : Fin r, d i))
    (S : Type w) [CommRing S] [Algebra A S] :
    ∀ (l : List (S ⊗[A] R)), D.eval S l.prod = (l.map (D.eval S)).prod
  | [] => by simp [D.eval_one]
  | x :: l => by simp [D.eval_mul, eval_list_prod D S l]

private lemma list_prod_finRange {M : Type*} [CommMonoid M] {n : ℕ} (f : Fin n → M) :
    ((List.finRange n).map f).prod = ∏ i : Fin n, f i := by
  rw [← List.prod_toFinset _ (List.nodup_finRange n)]; congr 1; ext i; simp

private lemma list_prod_diagonal_update {n : ℕ} {S : Type*} [CommRing S] (v : Fin n → S) :
    ∀ (l : List (Fin n)), l.Nodup →
      (l.map fun a ↦ Matrix.diagonal (Function.update (1 : Fin n → S) a (v a))).prod =
        Matrix.diagonal fun b ↦ if b ∈ l then v b else 1
  | [], _ => by simp
  | a :: l, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.prod_cons, list_prod_diagonal_update v l hnd.2,
      Matrix.diagonal_mul_diagonal]
    congr 1; ext b; by_cases hb : b = a <;> simp [hb, hnd.1]

private lemma eval_blockUpdate_of_mem (E : GMAStructure A R d)
    (D : PolynomialLaw.DeterminantLaw A R (∑ i : Fin r, d i))
    (hrank : ∀ (i : Fin r) (a : Fin (d i)),
      D.eval (Polynomial A) (Polynomial.X ⊗ₜ[A] E.matrixUnit i a a +
        (1 : Polynomial A) ⊗ₜ[A] (1 - E.matrixUnit i a a)) = Polynomial.X)
    (S : Type w) [CommRing S] [Algebra A S] (i : Fin r)
    {M : Matrix (Fin (d i)) (Fin (d i)) S} (hM : M ∈ transDiagSubmonoid (d i) S) :
    D.eval S (E.diagEmbeddingBaseChange S (blockUpdate (d := d) i M)) = M.det := by
  have hsingle : ∀ (a b : Fin (d i)) (c : S),
      E.diagEmbeddingBaseChange S (1 + Pi.single i (Matrix.single a b c)) =
        1 + c ⊗ₜ[A] E.matrixUnit i a b := fun a b c ↦ by
    rw [map_add, map_one, E.diagEmbeddingBaseChange_apply]; congr 1
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
        (fun h ↦ absurd (Finset.mem_univ i) h), Pi.single_eq_same,
      Finset.sum_eq_single a (fun p _ hp ↦ by simp [hp.symm])
        (fun h ↦ absurd (Finset.mem_univ a) h),
      Finset.sum_eq_single b (fun q _ hq ↦ by simp [hq.symm])
        (fun h ↦ absurd (Finset.mem_univ b) h),
      Matrix.single_apply_same]
  induction hM using Submonoid.closure_induction with
  | mem X hX =>
    rcases hX with ⟨a, b, hab, c, rfl⟩ | ⟨v, rfl⟩
    · have heq : blockUpdate (d := d) i (1 + Matrix.single a b c) =
          1 + Pi.single i (Matrix.single a b c) := by
        ext j p q; by_cases hj : j = i
        · subst hj; simp [blockUpdate]
        · simp [blockUpdate, hj]
      rw [heq, hsingle a b c,
        eval_one_add_offDiag_eq_one D S (e := (1 : S) ⊗ₜ[A] E.matrixUnit i a a)
          (by rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, E.matrixUnit_mul_same])
          (by rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, E.matrixUnit_mul_same])
          (by rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one,
            E.matrixUnit_mul_of_ne_col i a hab.symm a, TensorProduct.tmul_zero])]
      have hdet : (1 + Matrix.single a b c).det = 1 := by
        simpa [Matrix.transvection] using Matrix.det_transvection_of_ne a b hab c
      exact hdet.symm
    · have hsingle_diag : ∀ (a : Fin (d i)) (c : S),
          D.eval S (E.diagEmbeddingBaseChange S
            (blockUpdate (d := d) i (Matrix.diagonal (Function.update 1 a c)))) = c := by
        intro a c
        have heq : blockUpdate (d := d) i (Matrix.diagonal (Function.update 1 a c)) =
            1 + Pi.single i (Matrix.single a a (c - 1)) := by
          ext j p q; by_cases hj : j = i
          · subst hj; simp only [blockUpdate, Function.update_self, Matrix.diagonal_apply]
            by_cases hpq : p = q
            · subst hpq; by_cases hpa : p = a <;> simp [hpa, Ne.symm]
            · simp [hpq, show ¬ (a = p ∧ a = q) from fun h ↦ hpq (h.1.symm.trans h.2)]
          · simp [blockUpdate, hj]
        have harg : E.diagEmbeddingBaseChange S
            (blockUpdate (d := d) i (Matrix.diagonal (Function.update 1 a c))) =
            c ⊗ₜ[A] E.matrixUnit i a a + (1 : S) ⊗ₜ[A] (1 - E.matrixUnit i a a) := by
          rw [heq, hsingle a a (c - 1), TensorProduct.sub_tmul, TensorProduct.tmul_sub]
          change (1 : S) ⊗ₜ[A] (1 : R) +
              (c ⊗ₜ[A] E.matrixUnit i a a - (1 : S) ⊗ₜ[A] E.matrixUnit i a a) =
            c ⊗ₜ[A] E.matrixUnit i a a + ((1 : S) ⊗ₜ[A] (1 : R) - (1 : S) ⊗ₜ[A] E.matrixUnit i a a)
          abel
        rw [harg]
        let ev : Polynomial A →ₐ[A] S := Polynomial.aeval c
        have hc := D.eval_isCompat ev
          (Polynomial.X ⊗ₜ[A] E.matrixUnit i a a +
            (1 : Polynomial A) ⊗ₜ[A] (1 - E.matrixUnit i a a))
        rw [hrank i a, show ev Polynomial.X = c by simp [ev]] at hc
        conv_rhs => rw [hc]
        congr 1; simp [ev, map_add]
      have hdiag : Matrix.diagonal v = ((List.finRange (d i)).map fun a ↦
          Matrix.diagonal (Function.update (1 : Fin (d i) → S) a (v a))).prod := by
        rw [list_prod_diagonal_update v (List.finRange (d i)) (List.nodup_finRange (d i))]
        congr 1; ext b; simp
      let f : Matrix (Fin (d i)) (Fin (d i)) S →* (S ⊗[A] R) :=
        (E.diagEmbeddingBaseChange S).toMonoidHom.comp
          ⟨⟨blockUpdate (d := d) i, blockUpdate_one i⟩, blockUpdate_mul i⟩
      have hbu : E.diagEmbeddingBaseChange S (blockUpdate (d := d) i (Matrix.diagonal v)) =
          ((List.finRange (d i)).map fun a ↦ E.diagEmbeddingBaseChange S
            (blockUpdate (d := d) i (Matrix.diagonal (Function.update 1 a (v a))))).prod := by
        change f (Matrix.diagonal v) = _; rw [hdiag, map_list_prod, List.map_map]; rfl
      rw [hbu, eval_list_prod, Matrix.det_diagonal]
      have hmap : ((List.finRange (d i)).map fun a ↦ E.diagEmbeddingBaseChange S
            (blockUpdate (d := d) i (Matrix.diagonal (Function.update 1 a (v a))))).map
          (D.eval S) = (List.finRange (d i)).map v := by
        rw [List.map_map]; exact List.map_congr_left fun a _ ↦ hsingle_diag a (v a)
      rw [hmap]; exact list_prod_finRange v
  | one => rw [blockUpdate_one, map_one, D.eval_one, Matrix.det_one]
  | mul _ _ _ _ hX hY => rw [blockUpdate_mul, map_mul, D.eval_mul, Matrix.det_mul, hX, hY]

private lemma eval_diagEmbeddingBaseChange_eq_prod_det (E : GMAStructure A R d)
    (D : PolynomialLaw.DeterminantLaw A R (∑ i : Fin r, d i))
    (hrank : ∀ (i : Fin r) (a : Fin (d i)),
      D.eval (Polynomial A) (Polynomial.X ⊗ₜ[A] E.matrixUnit i a a +
        (1 : Polynomial A) ⊗ₜ[A] (1 - E.matrixUnit i a a)) = Polynomial.X)
    (S : Type w) [CommRing S] [Algebra A S]
    (M : ∀ i : Fin r, Matrix (Fin (d i)) (Fin (d i)) S) :
    D.eval S (E.diagEmbeddingBaseChange S M) = ∏ i : Fin r, (M i).det := by
  let σ := Σ i : Fin r, Fin (d i) × Fin (d i)
  let P := MvPolynomial σ A
  let XP : ∀ i : Fin r, Matrix (Fin (d i)) (Fin (d i)) P :=
    fun i ↦ Matrix.of fun a b ↦ MvPolynomial.X ⟨i, a, b⟩
  let s : P := ∏ i : Fin r, ∏ k : Fin (d i),
    (leadSubmatrix (XP i) k.val (Nat.le_of_lt k.isLt)).det
  have hs_reg : IsSMulRegular P s := by
    refine Finset.prod_induction _ (fun x ↦ IsSMulRegular P x)
      (fun _ _ ha hb ↦ ha.mul hb) (IsSMulRegular.one P) fun i _ ↦ ?_
    refine Finset.prod_induction _ (fun x ↦ IsSMulRegular P x)
      (fun _ _ ha hb ↦ ha.mul hb) (IsSMulRegular.one P) fun k _ ↦ ?_
    let ι : Fin k.val × Fin k.val ↪ σ :=
      ⟨fun p ↦ ⟨i, Fin.castLE (Nat.le_of_lt k.isLt) p.1, Fin.castLE (Nat.le_of_lt k.isLt) p.2⟩,
       fun ⟨p1, p2⟩ ⟨q1, q2⟩ h ↦ by
        have h2 := eq_of_heq (Sigma.mk.inj h).2; simp only [Prod.mk.injEq] at h2
        exact Prod.ext (Fin.castLE_injective _ h2.1) (Fin.castLE_injective _ h2.2)⟩
    exact isSMulRegular_det_generic (A := A) ι
  let L := Localization.Away s
  have hPL_inj : Function.Injective (algebraMap P L) :=
    IsLocalization.injective L (Submonoid.powers_le.mpr
      (mem_nonZeroDivisors_iff_right.mpr fun x hx ↦
        hs_reg (by change s * x = s * 0; rw [mul_zero, mul_comm, hx])))
  let XL : ∀ i : Fin r, Matrix (Fin (d i)) (Fin (d i)) L := fun i ↦ (XP i).map (algebraMap P L)
  have hXL_mem : ∀ i : Fin r, XL i ∈ transDiagSubmonoid (d i) L := fun i ↦
    mem_transDiag_of_isUnit_leadMinors (XL i) fun k hk ↦ by
      have hsub : leadSubmatrix (XL i) k (Nat.le_of_lt hk) =
          (algebraMap P L).mapMatrix (leadSubmatrix (XP i) k (Nat.le_of_lt hk)) := by ext a b; rfl
      rw [hsub, ← RingHom.map_det]
      have hdvd : (leadSubmatrix (XP i) k (Nat.le_of_lt hk)).det ∣ s :=
        dvd_trans (Finset.dvd_prod_of_mem
          (fun m : Fin (d i) ↦ (leadSubmatrix (XP i) m.val (Nat.le_of_lt m.isLt)).det)
          (Finset.mem_univ ⟨k, hk⟩)) (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
      exact isUnit_of_dvd_unit (map_dvd (algebraMap P L) hdvd)
        (IsLocalization.Away.algebraMap_isUnit s)
  have hL_eq : D.eval L (E.diagEmbeddingBaseChange L XL) = ∏ i : Fin r, (XL i).det := by
    have hXL_prod : XL = ((List.finRange r).map fun i ↦ blockUpdate (d := d) i (XL i)).prod := by
      ext j a b; rw [list_prod_blockUpdate XL (List.finRange r) (List.nodup_finRange r) j]; simp
    conv_lhs => rw [hXL_prod, map_list_prod, eval_list_prod]
    have hmap : (((List.finRange r).map fun i ↦ blockUpdate (d := d) i (XL i)).map
        (E.diagEmbeddingBaseChange L)).map (D.eval L) =
        (List.finRange r).map (fun i ↦ (XL i).det) := by
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun i _ ↦ eval_blockUpdate_of_mem E D hrank L i (hXL_mem i)
    rw [hmap]; exact list_prod_finRange (fun i ↦ (XL i).det)
  have hP_eq : D.eval P (E.diagEmbeddingBaseChange P XP) = ∏ i : Fin r, (XP i).det := by
    apply hPL_inj
    let j : P →ₐ[A] L := IsScalarTower.toAlgHom A P L
    change j (D.eval P (E.diagEmbeddingBaseChange P XP)) = j (∏ i : Fin r, (XP i).det)
    rw [D.eval_isCompat j, map_prod]
    have hj_arg : j.toLinearMap.rTensor R (E.diagEmbeddingBaseChange P XP) =
        E.diagEmbeddingBaseChange L XL := by
      simp only [E.diagEmbeddingBaseChange_apply, map_sum, LinearMap.rTensor_tmul,
        AlgHom.toLinearMap_apply]; rfl
    rw [hj_arg, hL_eq]
    exact Finset.prod_congr rfl fun i _ ↦ (RingHom.map_det (algebraMap P L) (XP i)).symm
  let ev : P →ₐ[A] S := MvPolynomial.aeval fun p : σ ↦ M p.1 p.2.1 p.2.2
  have hev := congrArg ev hP_eq
  rw [D.eval_isCompat ev, map_prod] at hev
  have hev_arg : ev.toLinearMap.rTensor R (E.diagEmbeddingBaseChange P XP) =
      E.diagEmbeddingBaseChange S M := by
    simp only [E.diagEmbeddingBaseChange_apply, map_sum, LinearMap.rTensor_tmul,
      AlgHom.toLinearMap_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦
      Finset.sum_congr rfl fun b _ ↦ congrArg (· ⊗ₜ[A] E.matrixUnit i a b)
        (MvPolynomial.aeval_X (fun p : σ ↦ M p.1 p.2.1 p.2.2) ⟨i, a, b⟩)
  rw [hev_arg] at hev; rw [hev]
  exact Finset.prod_congr rfl fun i _ ↦ by
    change ev.toRingHom (XP i).det = (M i).det; rw [RingHom.map_det]
    congr 1; ext a b; exact MvPolynomial.aeval_X (fun p : σ ↦ M p.1 p.2.1 p.2.2) ⟨i, a, b⟩

private lemma val_corner_sum {e : R} (he : IsIdempotentElem e) {α : Type*} (t : Finset α)
    (g : α → he.Corner) : (∑ x ∈ t, g x).1 = ∑ x ∈ t, (g x).1 := by
  classical
  induction t using Finset.induction_on with
  | empty => rfl
  | insert x t hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, IsIdempotentElem.Corner.val_add, ih]

private lemma blockEquiv_symm_val_eq_sum (E : GMAStructure A R d) (i : Fin r)
    (X : Matrix (Fin (d i)) (Fin (d i)) A) :
    ((E.blockEquiv i).symm X).1 =
      ∑ a : Fin (d i), ∑ b : Fin (d i), X a b • E.matrixUnit i a b := by
  have hmat : X = ∑ a : Fin (d i), ∑ b : Fin (d i), X a b • Matrix.single a b (1 : A) := by
    ext a b; simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single a (fun p _ hp ↦ Finset.sum_eq_zero fun q _ ↦ by simp [hp])
        (fun h ↦ absurd (Finset.mem_univ a) h),
      Finset.sum_eq_single b (fun q _ hq ↦ by simp [hq])
        (fun h ↦ absurd (Finset.mem_univ b) h)]; simp
  conv_lhs => rw [hmat]
  rw [map_sum, val_corner_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_sum, val_corner_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [map_smul, IsIdempotentElem.Corner.val_smul, E.matrixUnit_def]

/-- **Characteristic-Free Diagonal Determinant Compatibility**: over any commutative ring `A`,
if `E : GMAStructure A R d` and `D : PolynomialLaw.DeterminantLaw A R (∑ i, d i)` satisfy
`D(X e + (1 - e)) = X` for every diagonal matrix unit `e = E.matrixUnit i a a`, then
`IsCompatibleDetLaw D E`. -/
theorem isCompatibleDetLaw_of_rankOne_idems
    (E : GMAStructure A R d) (D : PolynomialLaw.DeterminantLaw A R (∑ i : Fin r, d i))
    (hrank : ∀ (i : Fin r) (a : Fin (d i)),
      D.eval (Polynomial A) (Polynomial.X ⊗ₜ[A] E.matrixUnit i a a +
        (1 : Polynomial A) ⊗ₜ[A] (1 - E.matrixUnit i a a)) = Polynomial.X) :
    IsCompatibleDetLaw D E := by
  rw [isCompatibleDetLaw_iff]
  apply PolynomialLaw.DeterminantLaw.ext_eval; intro S _ _ z
  rw [PolynomialLaw.DeterminantLaw.eval_compAlgHom, eval_diagDetLaw_eq_det_sigma]
  let M : ∀ i : Fin r, Matrix (Fin (d i)) (Fin (d i)) S := fun i ↦
    (matrixEquivTensor (Fin (d i)) A S).symm
      ((Pi.evalAlgHom A (fun j ↦ Matrix (Fin (d j)) (Fin (d j)) A) i).toLinearMap.baseChange S z)
  have hbase : E.diagEmbedding.toLinearMap.baseChange S z = E.diagEmbeddingBaseChange S M := by
    induction z using TensorProduct.inductionOn with
    | tmul s N =>
      rw [LinearMap.baseChange_tmul, AlgHom.toLinearMap_apply, E.diagEmbeddingBaseChange_apply,
        E.diagEmbedding_apply, TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [blockEquiv_symm_val_eq_sum E i (N i), TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hM_entry : M i a b = s * algebraMap A S (N i a b) := by
        simp [M, matrixEquivTensor_apply_symm, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
      rw [hM_entry, TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_comm]
    | add x y hx hy => rw [map_add, hx, hy, ← map_add]; congr 1; ext i a b; simp [M]
  rw [hbase, eval_diagEmbeddingBaseChange_eq_prod_det E D hrank S M]
  have hblk : Matrix.of (fun (p q : Σ i : Fin r, Fin (d i)) ↦
      if h : p.1 = q.1 then M p.1 p.2 (h ▸ q.2) else 0) = Matrix.blockDiagonal' M := by
    ext ⟨i, a⟩ ⟨j, b⟩; by_cases h : i = j
    · subst h; simp [Matrix.blockDiagonal'_apply]
    · simp [Matrix.blockDiagonal'_apply, h]
  rw [hblk, Matrix.det_blockDiagonal']

private lemma trace_diagDetLaw (M : ∀ i : Fin r, Matrix (Fin (d i)) (Fin (d i)) A) :
    (diagDetLaw A d).trace M = ∑ i : Fin r, (M i).trace := by
  rw [PolynomialLaw.DeterminantLaw.trace_eq_neg_coeff_charpolyRev_one,
    PolynomialLaw.DeterminantLaw.charpolyRev_def, eval_diagDetLaw_eq_det_sigma]
  let B : ∀ i : Fin r, Matrix (Fin (d i)) (Fin (d i)) (Polynomial A) := fun i ↦
    (1 : Matrix (Fin (d i)) (Fin (d i)) (Polynomial A)) -
      (Polynomial.X : Polynomial A) • (M i).map Polynomial.C
  have hmat : Matrix.of (fun (p q : Σ i : Fin r, Fin (d i)) ↦
      if h : p.1 = q.1 then
        ((matrixEquivTensor (Fin (d p.1)) A (Polynomial A)).symm
          ((Pi.evalAlgHom A (fun j ↦ Matrix (Fin (d j)) (Fin (d j)) A) p.1).toLinearMap.baseChange
            (Polynomial A)
            ((1 : Polynomial A) ⊗ₜ[A] (1 : ∀ j, Matrix (Fin (d j)) (Fin (d j)) A) -
              Polynomial.X ⊗ₜ[A] M))) p.2 (h ▸ q.2)
      else 0) = Matrix.blockDiagonal' B := by
    ext ⟨i, a⟩ ⟨j, b⟩; simp only [Matrix.of_apply, Matrix.blockDiagonal'_apply]
    split_ifs with h
    · subst h
      simp only [map_sub, LinearMap.baseChange_tmul, AlgHom.toLinearMap_apply, Pi.evalAlgHom_apply,
        matrixEquivTensor_apply_symm, one_smul, B]
      have h1 : (1 : ∀ j : Fin r, Matrix (Fin (d j)) (Fin (d j)) A) i = 1 := rfl
      rw [h1, Matrix.map_one (algebraMap A (Polynomial A)) (map_zero _) (map_one _)]; rfl
    · rfl
  rw [hmat, Matrix.det_blockDiagonal']
  have hdetB : ∀ i : Fin r, (B i).det =
      (PolynomialLaw.DeterminantLaw.ofMatrixDet A (Fin (d i))).charpolyRev (M i) := fun i ↦ by
    rw [PolynomialLaw.DeterminantLaw.charpolyRev_def,
      PolynomialLaw.DeterminantLaw.eval_ofMatrixDet]; congr 1
    simp only [map_sub, matrixEquivTensor_apply_symm, one_smul,
      Matrix.map_one (algebraMap A (Polynomial A)) (map_zero _) (map_one _), B]; rfl
  simp_rw [hdetB]
  have hprod_coeff : ∀ (s : Finset (Fin r)) (f : Fin r → Polynomial A),
      (∀ i ∈ s, (f i).coeff 0 = 1) → (∏ i ∈ s, f i).coeff 1 = ∑ i ∈ s, (f i).coeff 1 := by
    intro s f hf; classical
    induction s using Finset.induction_on with
    | empty => rw [Finset.prod_empty, Finset.sum_empty, Polynomial.coeff_one]; rfl
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, Polynomial.coeff_mul,
        show Finset.antidiagonal 1 = {(0, 1), (1, 0)} by decide,
        Finset.sum_pair (by decide : (0, 1) ≠ (1, 0))]
      have hprod0 : (∏ j ∈ s, f j).coeff 0 = 1 := by
        rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
        exact Finset.prod_eq_one fun j hj ↦ by
          rw [← Polynomial.coeff_zero_eq_eval_zero]; exact hf j (Finset.mem_insert_of_mem hj)
      rw [hf i (Finset.mem_insert_self i s), one_mul, hprod0, mul_one,
        ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)), add_comm]
  rw [hprod_coeff Finset.univ _ (fun i _ ↦
    (PolynomialLaw.DeterminantLaw.ofMatrixDet A (Fin (d i))).coeff_charpolyRev_zero (M i)),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by
    rw [← PolynomialLaw.DeterminantLaw.trace_eq_neg_coeff_charpolyRev_one,
      PolynomialLaw.DeterminantLaw.trace_ofMatrixDet]

/-- If `D` is diagonally compatible with a GMA structure `E`, then `E.traceLinearMap = D.trace`. -/
theorem traceLinearMap_eq_trace_of_isCompatibleDetLaw
    (E : GMAStructure A R d) (D : PolynomialLaw.DeterminantLaw A R (∑ i : Fin r, d i))
    (hD : IsCompatibleDetLaw D E) : E.traceLinearMap = D.trace := by
  rw [isCompatibleDetLaw_iff] at hD; ext x; rw [E.traceLinearMap_apply]
  have hx : x = ∑ i : Fin r, E.idem i * x := by
    rw [← Finset.sum_mul, E.completeOrthogonal.complete, one_mul]
  conv_rhs => rw [hx, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcyc : D.trace (E.idem i * x) = D.trace (E.idem i * x * E.idem i) := by
    conv_lhs => rw [← (E.completeOrthogonal.idem i).eq, mul_assoc]
    rw [D.trace_mul_comm, mul_assoc]
  rw [hcyc]
  let c : (E.completeOrthogonal.idem i).Corner := (E.completeOrthogonal.idem i).compress x
  have hc : E.idem i * x * E.idem i = E.diagEmbedding (Pi.single i (E.blockEquiv i c)) := by
    rw [E.diagEmbedding_apply,
      Finset.sum_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
        (fun h ↦ absurd (Finset.mem_univ i) h), Pi.single_eq_same, AlgEquiv.symm_apply_apply]
    exact (IsIdempotentElem.val_compress (E.completeOrthogonal.idem i) x).symm
  rw [hc, ← PolynomialLaw.DeterminantLaw.trace_compAlgHom D E.diagEmbedding, hD, trace_diagDetLaw,
    Finset.sum_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
      (fun h ↦ absurd (Finset.mem_univ i) h), Pi.single_eq_same]

/-- If every diagonal matrix unit `e = E.matrixUnit i a a` satisfies `D(X e + (1 - e)) = X`, then
`E.traceLinearMap = D.trace`. -/
theorem traceLinearMap_eq_trace_of_rankOne_idems
    (E : GMAStructure A R d) (D : PolynomialLaw.DeterminantLaw A R (∑ i : Fin r, d i))
    (hrank : ∀ (i : Fin r) (a : Fin (d i)),
      D.eval (Polynomial A) (Polynomial.X ⊗ₜ[A] E.matrixUnit i a a +
        (1 : Polynomial A) ⊗ₜ[A] (1 - E.matrixUnit i a a)) = Polynomial.X) :
    E.traceLinearMap = D.trace :=
  traceLinearMap_eq_trace_of_isCompatibleDetLaw E D (isCompatibleDetLaw_of_rankOne_idems E D hrank)

end DiagonalCompatibility

end

end GeneralizedMatrixAlgebra
