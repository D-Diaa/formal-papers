module

public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Traceless Square Matrices as Commutators (Shoda's Theorem)

This module proves that over a commutative ring, every commutator `X * Y - Y * X` of square
matrices has zero trace, and over any field `K` of characteristic zero, every finite square
matrix `A : Matrix n n K` with `Matrix.trace A = 0` can be written as a commutator
`X * Y - Y * X` (Shoda's theorem, 1936). The proof first constructs an explicit commutator
decomposition for any matrix with zero diagonal, and then shows by induction on dimension that
every traceless matrix over a field of characteristic zero is similar to a matrix with zero
diagonal.

## Main declarations

- `Matrix.trace_commutator`: `Matrix.trace (X * Y - Y * X) = 0` over any commutative ring.
- `Matrix.exists_commutator_eq_of_diag_eq_zero`: every square matrix over a characteristic-zero
  field whose diagonal entries vanish is a commutator `X * Y - Y * X`.
- `Matrix.exists_similar_diag_eq_zero_of_trace_eq_zero`: every traceless square matrix over a
  characteristic-zero field is similar to a matrix with zero diagonal.
- `Matrix.exists_commutator_eq_of_trace_eq_zero`: Shoda's theorem — every traceless square matrix
  over a characteristic-zero field is a commutator `X * Y - Y * X`.
-/

public section

namespace Matrix

section CommRing

variable {n : Type*} [Fintype n] {R : Type*} [CommRing R]

/-- The trace of a commutator `X * Y - Y * X` of square matrices vanishes. -/
theorem trace_commutator (X Y : Matrix n n R) :
    Matrix.trace (X * Y - Y * X) = 0 := by
  rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

end CommRing

section CharZeroField

variable {n : Type*} [Fintype n] {K : Type*} [Field K]

private lemma exists_not_smul_mulVec {m : ℕ} {A : Matrix (Fin m) (Fin m) K}
    (hns : ∀ c : K, A ≠ c • (1 : Matrix (Fin m) (Fin m) K)) :
    ∃ v : Fin m → K, ∀ c : K, A.mulVec v ≠ c • v := by
  by_contra! hall
  choose diagc hdiagc using fun j : Fin m ↦ hall (Pi.single j 1)
  obtain ⟨c₀, hc₀⟩ := hall (fun _ ↦ 1)
  have hAdiag : ∀ i j : Fin m, i ≠ j → A i j = 0 := by
    intro i j hij
    have h1 : (A.mulVec (Pi.single j 1)) i = (diagc j • (Pi.single j (1 : K))) i :=
      congrFun (hdiagc j) i
    simpa [mulVec_single, hij] using h1
  have hAii : ∀ j : Fin m, A j j = diagc j := by
    intro j
    have h1 := congrFun (hdiagc j) j
    simpa [mulVec_single] using h1
  have hdiagc_eq : ∀ j : Fin m, diagc j = c₀ := by
    intro j
    have h2 := congrFun hc₀ j
    simp only [mulVec, dotProduct, mul_one, Pi.smul_apply, smul_eq_mul] at h2
    rw [Finset.sum_eq_single j] at h2
    · rw [← hAii j]; exact h2
    · intro k _ hkj
      exact hAdiag j k (Ne.symm hkj)
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  refine hns c₀ ?_
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [hAii i, hdiagc_eq i]
  · simp [hAdiag i j hij, one_apply_ne hij]

private def permMat {m : ℕ} (σ : Fin m ≃ Fin m) : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun i j ↦ if σ j = i then 1 else 0

private lemma permMat_mul_symm {m : ℕ} (σ : Fin m ≃ Fin m) :
    (permMat σ : Matrix (Fin m) (Fin m) K) * permMat σ.symm = 1 := by
  ext i j
  simp only [permMat, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, boole_mul]
  rw [Finset.sum_eq_single (σ.symm i)]
  · simp [eq_comm]
  · intro b _ hb
    have hbi : σ b ≠ i := fun h ↦ hb (σ.symm_apply_eq.mpr h.symm).symm
    simp [hbi]
  · intro hi
    exact absurd (Finset.mem_univ _) hi

private lemma permMat_mulVec {m : ℕ} (σ : Fin m ≃ Fin m) (u : Fin m → K) :
    (permMat σ : Matrix (Fin m) (Fin m) K).mulVec u = fun i ↦ u (σ.symm i) := by
  ext i
  simp only [permMat, mulVec, dotProduct, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (σ.symm i)]
  · simp
  · intro b _ hb
    have hbi : σ b ≠ i := fun h ↦ hb (σ.symm_apply_eq.mpr h.symm).symm
    simp [hbi]
  · intro hi
    exact absurd (Finset.mem_univ _) hi

private lemma exists_perm_zero_one {m : ℕ} {i₀ i₁ : Fin (m + 1 + 1)} (h : i₀ ≠ i₁) :
    ∃ σ : Fin (m + 1 + 1) ≃ Fin (m + 1 + 1), σ 0 = i₀ ∧ σ 1 = i₁ := by
  let s₁ : Equiv.Perm (Fin (m + 1 + 1)) := Equiv.swap 1 i₁
  let s₀ : Equiv.Perm (Fin (m + 1 + 1)) := Equiv.swap 0 (s₁.symm i₀)
  refine ⟨s₀.trans s₁, ?_, ?_⟩
  · simp [s₀, Equiv.swap_apply_left]
  · have h10 : (1 : Fin (m + 1 + 1)) ≠ 0 := by simp
    have hs₁_ne1 : s₁.symm i₀ ≠ 1 := by
      intro heq
      have h' := congrArg s₁ heq
      simp only [s₁, Equiv.apply_symm_apply, Equiv.swap_apply_left] at h'
      exact h h'
    simp only [Equiv.trans_apply, s₀, s₁]
    rw [Equiv.swap_apply_of_ne_of_ne h10 hs₁_ne1.symm, Equiv.swap_apply_left]

private lemma similar_zero_topLeft_of_not_scalar :
    ∀ {k : ℕ} {A : Matrix (Fin (k + 1)) (Fin (k + 1)) K},
      (∀ c : K, A ≠ c • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) K)) →
      ∃ P : (Matrix (Fin (k + 1)) (Fin (k + 1)) K)ˣ,
        (P⁻¹.val * A * P.val) 0 0 = 0
  | 0, A, hns => by
    exfalso
    refine hns (A 0 0) ?_
    ext i j
    fin_cases i
    fin_cases j
    simp
  | m + 1, A, hns => by
    obtain ⟨v, hv⟩ := exists_not_smul_mulVec hns
    have hv0 : v ≠ 0 := fun h0 ↦ hv 0 (by simp [h0])
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, v i₀ ≠ 0 := Function.ne_iff.mp hv0
    let c : K := (A.mulVec v) i₀ / v i₀
    let w : Fin (m + 1 + 1) → K := A.mulVec v - c • v
    have hw0 : w ≠ 0 := fun h0 ↦ hv c (sub_eq_zero.mp h0)
    have hwi₀ : w i₀ = 0 := by
      simp [w, c, div_mul_cancel₀ _ hi₀]
    obtain ⟨i₁, hi₁⟩ : ∃ i₁, w i₁ ≠ 0 := Function.ne_iff.mp hw0
    have hi₀₁ : i₀ ≠ i₁ := fun h ↦ hi₁ (h ▸ hwi₀)
    obtain ⟨σ, hσ0, hσ1⟩ := exists_perm_zero_one hi₀₁
    let Smat : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) K := permMat σ
    let SinvMat : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) K := permMat σ.symm
    have hSSinv : Smat * SinvMat = 1 := permMat_mul_symm σ
    have hSinvS : SinvMat * Smat = 1 := by simpa using permMat_mul_symm σ.symm
    let A' : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) K := SinvMat * A * Smat
    let v' : Fin (m + 1 + 1) → K := fun i ↦ v (σ i)
    let w' : Fin (m + 1 + 1) → K := fun i ↦ w (σ i)
    have hv'0 : v' 0 ≠ 0 := by simpa [v', hσ0] using hi₀
    have hw'0 : w' 0 = 0 := by simpa [w', hσ0] using hwi₀
    have hw'1 : w' 1 ≠ 0 := by simpa [w', hσ1] using hi₁
    have hAv' : A'.mulVec v' = c • v' + w' := by
      ext i
      have hv_perm : Smat.mulVec v' = v := by
        ext j
        simp [Smat, permMat_mulVec, v']
      have hA_perm : (A * Smat).mulVec v' = c • v + w := by
        rw [← mulVec_mulVec, hv_perm]
        simp [w]
      calc (A'.mulVec v') i = (SinvMat.mulVec ((A * Smat).mulVec v')) i := by
            simp [A', Matrix.mul_assoc, mulVec_mulVec]
        _ = (SinvMat.mulVec (c • v + w)) i := by rw [hA_perm]
        _ = (c • v + w) (σ i) := by simp [SinvMat, permMat_mulVec]
        _ = (c • v' + w') i := rfl
    let L : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) K :=
      Matrix.of fun i j ↦
        if j = 0 then v' i
        else if j = 1 then w' i
        else if i = j then 1 else 0
    let Linv : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) K :=
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then (v' 0)⁻¹ else 0)
        else if i = 1 then
          (if j = 0 then -(w' 1)⁻¹ * v' 1 * (v' 0)⁻¹ else if j = 1 then (w' 1)⁻¹ else 0)
        else
          if j = 0 then -(v' i - w' i * (w' 1)⁻¹ * v' 1) * (v' 0)⁻¹
          else if j = 1 then -w' i * (w' 1)⁻¹
          else if i = j then 1 else 0
    have h21 : ∀ x : Fin m, x.succ.succ ≠ 1 := fun x h ↦ by
      have := congrArg Fin.val h; simp at this
    have h12 : ∀ x : Fin m, (1 : Fin (m + 1 + 1)) ≠ x.succ.succ := fun x h ↦ h21 x h.symm
    have h20 : ∀ x : Fin m, x.succ.succ ≠ 0 := fun x ↦ Fin.succ_ne_zero _
    have h02 : ∀ x : Fin m, (0 : Fin (m + 1 + 1)) ≠ x.succ.succ := fun x ↦ (h20 x).symm
    have h10 : (1 : Fin (m + 1 + 1)) ≠ 0 := by simp
    have h01 : (0 : Fin (m + 1 + 1)) ≠ 1 := by simp
    have hLLinv : L * Linv = 1 := by
      ext i j
      refine Fin.cases ?_ (fun i' ↦ Fin.cases ?_ (fun u ↦ ?_) i') i <;>
        refine Fin.cases ?_ (fun j' ↦ Fin.cases ?_ (fun t ↦ ?_) j') j
      · simp [Matrix.mul_apply, L, Linv, Fin.sum_univ_succ, h21, h02, hw'0, mul_inv_cancel₀ hv'0]
      · simp [Matrix.mul_apply, L, Linv, Fin.sum_univ_succ, h21, h02, hw'0, Matrix.one_apply]
      · simp [Matrix.mul_apply, L, Linv, Fin.sum_univ_succ, h21, h20, h02]
      · simp [Matrix.mul_apply, L, Linv, Fin.sum_univ_succ, h21, h12, Matrix.one_apply]
        field_simp [hv'0, hw'1]
        ring
      · simp [Matrix.mul_apply, L, Linv, Fin.sum_univ_succ, h21, h12, mul_inv_cancel₀ hw'1]
      · simp [Matrix.mul_apply, L, Linv, Fin.sum_univ_succ, h21, h12, h20, Matrix.one_apply]
      · simp [Matrix.mul_apply, L, Linv, Fin.sum_univ_succ, h21]
        field_simp [hv'0, hw'1]
        ring
      · simp [Matrix.mul_apply, L, Linv, Fin.sum_univ_succ, h21, Matrix.one_apply]
      · simp [Matrix.mul_apply, L, Linv, Fin.sum_univ_succ, h21, Matrix.one_apply]
    have hLinvL : Linv * L = 1 := by
      ext i j
      refine Fin.cases ?_ (fun i' ↦ Fin.cases ?_ (fun u ↦ ?_) i') i <;>
        refine Fin.cases ?_ (fun j' ↦ Fin.cases ?_ (fun t ↦ ?_) j') j
      · simp [Matrix.mul_apply, L, Linv, inv_mul_cancel₀ hv'0]
      · simp [Matrix.mul_apply, L, Linv, hw'0, Matrix.one_apply]
      · simp [Matrix.mul_apply, L, Linv, h21, h20, h02]
      · simp only [Matrix.mul_apply, L, Linv, Matrix.of_apply, Matrix.one_apply,
          Fin.sum_univ_succ, Fin.succ_zero_eq_one, h21, h20, h10, ↓reduceIte,
          zero_mul, add_zero, Finset.sum_const_zero]
        field_simp [hv'0, hw'1]
        ring
      · simp [Matrix.mul_apply, L, Linv, Fin.sum_univ_succ, h21,
          hw'0, inv_mul_cancel₀ hw'1]
      · simp [Matrix.mul_apply, L, Linv, h21, h12, h20, Matrix.one_apply]
      · simp [Matrix.mul_apply, L, Linv, Fin.sum_univ_succ, h21]
        field_simp [hv'0, hw'1]
        ring
      · simp [Matrix.mul_apply, L, Linv, Fin.sum_univ_succ, h21, hw'0, Matrix.one_apply]
        field_simp [hw'1]
        ring
      · simp [Matrix.mul_apply, L, Linv, h21, Matrix.one_apply]
    let E01 : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) K := Matrix.single 0 1 1
    let U : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) K := 1 + c • E01
    let Uinv : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) K := 1 - c • E01
    have hE01_sq : E01 * E01 = 0 := by
      ext i j
      simp only [E01, Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases hx1 : 1 = x
      · subst hx1
        simp
      · simp [hx1]
    have hUUinv : U * Uinv = 1 := by
      dsimp only [U, Uinv]
      simp [Matrix.add_mul, Matrix.mul_sub, hE01_sq]
    have hUinvU : Uinv * U = 1 := by
      dsimp only [U, Uinv]
      simp [Matrix.sub_mul, Matrix.mul_add, hE01_sq]
    let Pmat : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) K := Smat * L * U
    let Qmat : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) K := Uinv * Linv * SinvMat
    have hPQ : Pmat * Qmat = 1 := by
      calc Smat * L * U * (Uinv * Linv * SinvMat)
        _ = Smat * (L * ((U * Uinv) * Linv)) * SinvMat := by simp [Matrix.mul_assoc]
        _ = Smat * (L * Linv) * SinvMat := by rw [hUUinv, Matrix.one_mul]
        _ = Smat * SinvMat := by rw [hLLinv, Matrix.mul_one]
        _ = 1 := hSSinv
    have hQP : Qmat * Pmat = 1 := by
      calc Uinv * Linv * SinvMat * (Smat * L * U)
        _ = Uinv * (Linv * ((SinvMat * Smat) * L)) * U := by simp [Matrix.mul_assoc]
        _ = Uinv * (Linv * L) * U := by rw [hSinvS, Matrix.one_mul]
        _ = Uinv * U := by rw [hLinvL, Matrix.mul_one]
        _ = 1 := hUinvU
    let P : (Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) K)ˣ := ⟨Pmat, Qmat, hPQ, hQP⟩
    refine ⟨P, ?_⟩
    have hLcol0 : L.mulVec (Pi.single 0 1) = v' := by
      ext i
      simp [L, mulVec_single]
    have hLcol1 : L.mulVec (Pi.single 1 1) = w' := by
      ext i
      simp [L, mulVec_single]
    have hBcol0 : (Linv * A' * L).mulVec (Pi.single 0 1) =
        c • Pi.single 0 1 + Pi.single 1 1 := by
      calc (Linv * A' * L).mulVec (Pi.single 0 1)
        _ = Linv.mulVec (A'.mulVec (L.mulVec (Pi.single 0 1))) := by
              rw [← mulVec_mulVec, ← mulVec_mulVec]
        _ = Linv.mulVec (c • v' + w') := by rw [hLcol0, hAv']
        _ = c • Linv.mulVec (L.mulVec (Pi.single 0 1)) +
              Linv.mulVec (L.mulVec (Pi.single 1 1)) := by
              rw [hLcol0, hLcol1, mulVec_add, mulVec_smul]
        _ = c • Pi.single 0 1 + Pi.single 1 1 := by
              rw [mulVec_mulVec, mulVec_mulVec, hLinvL, one_mulVec, one_mulVec]
    have hUcol0 : U.mulVec (Pi.single 0 1) = Pi.single 0 1 := by
      ext i
      dsimp only [U, E01]
      simp only [mulVec_single, MulOpposite.op_one, one_smul]
      by_cases hi0 : i = 0 <;> simp [hi0]
    have hconj : P⁻¹.val * A * P.val = Uinv * (Linv * A' * L) * U := by
      change Qmat * A * Pmat = Uinv * (Linv * A' * L) * U
      simp only [Qmat, Pmat, A', Matrix.mul_assoc]
    rw [hconj]
    have hvec : (Uinv * (Linv * A' * L) * U).mulVec (Pi.single 0 1) = Pi.single 1 1 := by
      calc (Uinv * (Linv * A' * L) * U).mulVec (Pi.single 0 1)
        _ = Uinv.mulVec ((Linv * A' * L).mulVec (U.mulVec (Pi.single 0 1))) := by
              rw [← mulVec_mulVec, ← mulVec_mulVec]
        _ = Uinv.mulVec (c • Pi.single 0 1 + Pi.single 1 1) := by rw [hUcol0, hBcol0]
        _ = Pi.single 1 1 := by
              ext i
              dsimp only [Uinv, E01]
              simp only [mulVec_add, mulVec_smul, mulVec_single, Pi.add_apply,
                Pi.smul_apply, Pi.single_apply, smul_eq_mul, MulOpposite.op_one, one_smul]
              by_cases hi0 : i = 0
              · subst hi0; simp
              · by_cases hi1 : i = 1
                · subst hi1; simp
                · have h0i : (0 : Fin (m + 1 + 1)) ≠ i := Ne.symm hi0
                  simp [hi0, hi1, h0i]
    have h0 := congrFun hvec 0
    simpa [mulVec_single] using h0

private lemma reindex_mul_reindex {α β R : Type*} [Fintype α] [Fintype β]
    [NonUnitalNonAssocSemiring R] (e : α ≃ β) (M N : Matrix α α R) :
    Matrix.reindex e e M * Matrix.reindex e e N = Matrix.reindex e e (M * N) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm (fun k ↦ M (e.symm i) k * N k (e.symm j))

private def padTopLeftOne {k : ℕ} (M : Matrix (Fin k) (Fin k) K) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) K :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun a ↦ Fin.cases 0 (fun b ↦ M a b) j) i

private lemma padTopLeftOne_mul {k : ℕ} (M N : Matrix (Fin k) (Fin k) K) :
    padTopLeftOne M * padTopLeftOne N = padTopLeftOne (M * N) := by
  ext i j
  simp only [padTopLeftOne, Matrix.mul_apply, Matrix.of_apply]
  rw [Fin.sum_univ_succ]
  refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j <;> simp

private lemma padTopLeftOne_one {k : ℕ} :
    (padTopLeftOne (1 : Matrix (Fin k) (Fin k) K)) = 1 := by
  ext i j
  simp only [padTopLeftOne, Matrix.of_apply, Matrix.one_apply]
  refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j <;>
    simp [Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

variable [CharZero K]

/-- Every square matrix over a characteristic-zero field whose diagonal entries all vanish is a
commutator `X * Y - Y * X`. -/
theorem exists_commutator_eq_of_diag_eq_zero (A : Matrix n n K) (hdiag : ∀ i, A i i = 0) :
    ∃ X Y : Matrix n n K, X * Y - Y * X = A := by
  classical
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let X : Matrix n n K := Matrix.diagonal (fun i ↦ ((e i : ℕ) : K))
  let Y : Matrix n n K :=
    Matrix.of (fun i j ↦ if i = j then 0 else A i j / (((e i : ℕ) : K) - ((e j : ℕ) : K)))
  refine ⟨X, Y, ?_⟩
  ext i j
  dsimp only [X, Y]
  simp only [Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    simp [hdiag i]
  · have hne : ((e i : ℕ) : K) - ((e j : ℕ) : K) ≠ 0 := by
      intro h0
      have hval : (e i : ℕ) = (e j : ℕ) := Nat.cast_injective (sub_eq_zero.mp h0)
      exact hij (e.injective (Fin.ext hval))
    simp only [hij, ↓reduceIte]
    calc ((e i : ℕ) : K) * (A i j / (((e i : ℕ) : K) - ((e j : ℕ) : K))) -
          A i j / (((e i : ℕ) : K) - ((e j : ℕ) : K)) * ((e j : ℕ) : K)
      _ = (((e i : ℕ) : K) - ((e j : ℕ) : K)) *
            (A i j / (((e i : ℕ) : K) - ((e j : ℕ) : K))) := by ring
      _ = A i j := mul_div_cancel₀ _ hne

/-- Every traceless square matrix over a characteristic-zero field is similar to a matrix whose
diagonal entries all vanish. -/
theorem exists_similar_diag_eq_zero_of_trace_eq_zero :
    ∀ {m : ℕ} (A : Matrix (Fin m) (Fin m) K), Matrix.trace A = 0 →
      ∃ P : (Matrix (Fin m) (Fin m) K)ˣ,
        ∀ i, (P⁻¹.val * A * P.val) i i = 0
  | 0, _, _ => ⟨1, fun i ↦ Fin.elim0 i⟩
  | k + 1, A, htr => by
    by_cases hscalar : ∃ c : K, A = c • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) K)
    · obtain ⟨c, rfl⟩ := hscalar
      have htrc : c * ((k + 1 : ℕ) : K) = 0 := by
        simpa [Matrix.trace_smul, Matrix.trace_one, mul_comm] using htr
      have hk0 : ((k + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hc0 : c = 0 := (mul_eq_zero.mp htrc).resolve_right hk0
      subst hc0
      exact ⟨1, fun i ↦ by simp⟩
    · push Not at hscalar
      obtain ⟨P₁, hP₁0⟩ := similar_zero_topLeft_of_not_scalar hscalar
      let A₁ : Matrix (Fin (k + 1)) (Fin (k + 1)) K := P₁⁻¹.val * A * P₁.val
      have htrA₁ : Matrix.trace A₁ = 0 := by
        calc Matrix.trace (P₁⁻¹.val * A * P₁.val)
          _ = Matrix.trace (P₁.val * (P₁⁻¹.val * A)) := Matrix.trace_mul_comm _ _
          _ = Matrix.trace ((P₁.val * P₁⁻¹.val) * A) := by rw [Matrix.mul_assoc]
          _ = Matrix.trace A := by rw [Units.mul_inv, Matrix.one_mul]
          _ = 0 := htr
      let B : Matrix (Fin k) (Fin k) K := Matrix.of (fun i j ↦ A₁ i.succ j.succ)
      have htrB : Matrix.trace B = 0 := by
        have hsum : Matrix.trace A₁ = A₁ 0 0 + Matrix.trace B := by
          simp [Matrix.trace, Fin.sum_univ_succ, B]
        have h00 : A₁ 0 0 = 0 := hP₁0
        rw [htrA₁, h00, zero_add] at hsum
        exact hsum.symm
      obtain ⟨Q, hQdiag⟩ := exists_similar_diag_eq_zero_of_trace_eq_zero B htrB
      let Rmat : Matrix (Fin (k + 1)) (Fin (k + 1)) K := padTopLeftOne Q.val
      let RinvMat : Matrix (Fin (k + 1)) (Fin (k + 1)) K := padTopLeftOne Q⁻¹.val
      have hRRinv : Rmat * RinvMat = 1 := by
        dsimp only [Rmat, RinvMat]
        rw [padTopLeftOne_mul, Units.mul_inv, padTopLeftOne_one]
      have hRinvR : RinvMat * Rmat = 1 := by
        dsimp only [Rmat, RinvMat]
        rw [padTopLeftOne_mul, Units.inv_mul, padTopLeftOne_one]
      let R : (Matrix (Fin (k + 1)) (Fin (k + 1)) K)ˣ := ⟨Rmat, RinvMat, hRRinv, hRinvR⟩
      refine ⟨P₁ * R, fun i ↦ ?_⟩
      have hconj : ((P₁ * R)⁻¹ : (Matrix (Fin (k + 1)) (Fin (k + 1)) K)ˣ).val * A * (P₁ * R).val =
          RinvMat * A₁ * Rmat := by
        have hRinv : (R⁻¹ : (Matrix (Fin (k + 1)) (Fin (k + 1)) K)ˣ).val = RinvMat := rfl
        have hR : (R : Matrix (Fin (k + 1)) (Fin (k + 1)) K) = Rmat := rfl
        rw [mul_inv_rev, Units.val_mul, Units.val_mul, hRinv, hR]
        dsimp only [A₁]
        simp only [Matrix.mul_assoc]
      rw [hconj]
      refine Fin.cases ?_ ?_ i
      · simp only [RinvMat, Rmat, padTopLeftOne, Matrix.mul_apply, Matrix.of_apply,
          Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, one_mul, zero_mul, mul_zero,
          mul_one, Finset.sum_const_zero, add_zero]
        exact hP₁0
      · intro j
        have hblock : (RinvMat * A₁ * Rmat) j.succ j.succ = (Q⁻¹.val * B * Q.val) j j := by
          simp only [RinvMat, Rmat, padTopLeftOne, Matrix.mul_apply, Matrix.of_apply,
            Fin.sum_univ_succ, Fin.cases_succ, Fin.cases_zero, zero_mul, mul_zero, zero_add, B]
        rw [hblock, hQdiag j]

/-- **Shoda's Theorem (1936)**: over any field `K` of characteristic zero, every finite square
matrix `A : Matrix n n K` with `Matrix.trace A = 0` is a commutator `X * Y - Y * X`. -/
theorem exists_commutator_eq_of_trace_eq_zero (A : Matrix n n K) (htr : Matrix.trace A = 0) :
    ∃ X Y : Matrix n n K, X * Y - Y * X = A := by
  classical
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let A₀ : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) K := Matrix.reindex e e A
  have htrA₀ : Matrix.trace A₀ = 0 := by
    have hsum : Matrix.trace A₀ = ∑ i : n, A i i := by
      simp only [A₀, Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
      exact Equiv.sum_comp e.symm (fun i ↦ A i i)
    exact hsum.trans htr
  obtain ⟨P, hPdiag⟩ := exists_similar_diag_eq_zero_of_trace_eq_zero A₀ htrA₀
  obtain ⟨X₀, Y₀, hXY₀⟩ := exists_commutator_eq_of_diag_eq_zero (P⁻¹.val * A₀ * P.val) hPdiag
  let X₁ : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) K := P.val * X₀ * P⁻¹.val
  let Y₁ : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) K := P.val * Y₀ * P⁻¹.val
  have hXY₁ : X₁ * Y₁ - Y₁ * X₁ = A₀ := by
    have h1 : X₁ * Y₁ - Y₁ * X₁ = P.val * (X₀ * Y₀ - Y₀ * X₀) * P⁻¹.val := by
      dsimp only [X₁, Y₁]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Units.inv_mul_cancel_left]
    rw [h1, hXY₀]
    simp [Matrix.mul_assoc]
  refine ⟨Matrix.reindex e.symm e.symm X₁, Matrix.reindex e.symm e.symm Y₁, ?_⟩
  rw [reindex_mul_reindex, reindex_mul_reindex]
  ext i j
  have hsub : (X₁ * Y₁ - Y₁ * X₁) (e i) (e j) = A₀ (e i) (e j) :=
    congrFun (congrFun hXY₁ (e i)) (e j)
  simpa [Matrix.reindex_apply, A₀] using hsub

end CharZeroField

end Matrix
