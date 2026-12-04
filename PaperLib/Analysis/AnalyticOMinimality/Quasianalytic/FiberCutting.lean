/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.Quasianalytic.CompactCube

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Jacobian Minors, Constant-Rank Fiber Cutting, and Empty-Interior Dimension Drop

Develops the differential-geometric core needed for both Rolin–Speissegger–Wilkie complement
closure and polynomial boundedness / rational exponents:

1. **Jacobian matrices and minors**: `jacobianMatrix`, `jacobianMinor`, membership of Jacobian
   minors in `C k`, and agreement with `fderiv ℝ ψ x`.
2. **Elementary minor linear algebra**: vanishing bordered `(r + 1) × (r + 1)` minors imply row
   linear dependence (`exists_linearComb_of_bordered_det_eq_zero`), and conversely row rank `≤ r`
   forces all `(r + 1) × (r + 1)` minors to vanish (`det_submatrix_eq_zero_of_row_linearComb`).
3. **Constant-rank fiber cutting (`exists_fiberCutting_minor`)**: for a quasianalytic map
   `ψ : unitCube k → unitCube n` whose Jacobian has maximum rank `r` with `0 < r < k`, some test
   function `h_t` in `{∏ (1 - x_j^2), (2 + x_i) ∏ (1 - x_j^2)}` yields a nonzero
   `(r + 1) × (r + 1)` minor `M ∈ C k` of `D(ψ, h_t)` satisfying
   `ψ '' openUnitCube k = ψ '' {x ∈ openUnitCube k | M x = 0}`.
4. **Dispatcher and empty-interior dimension drop**: `exists_fullRank_or_dim_drop` and
   `exists_lt_dim_parametrization_of_emptyInterior` (reducing empty-interior parametrizations in
   `ℝ^n` to pieces of dimension `< n`, in particular 1D curves and points when `n = 2`).

## Main declarations

* `Real.jacobianMatrix`, `Real.jacobianMinor`: Jacobian matrix and square minors.
* `Real.IsQuasianalyticClass.jacobianMinor_mem`: every Jacobian minor of a `C k` map lies in `C k`.
* `Real.IsQuasianalyticClass.exists_fiberCutting_minor`: RSW fiber-cutting theorem.
* `Real.IsQuasianalyticClass.exists_fullRank_or_dim_drop`: trichotomy for `ψ '' openUnitCube k`.
* `Real.IsQuasianalyticClass.exists_lt_dim_parametrization_of_emptyInterior`: dimension drop for
  empty-interior parametrizations.
-/

@[expose] public section

namespace Real

/-! ### 1. Jacobian matrices, minors, and Fréchet derivatives -/

/-- The `n × k` Jacobian matrix `(∂ψ_i / ∂x_j)(x)` of a map `ψ : (Fin k → ℝ) → (Fin n → ℝ)`. -/
noncomputable def jacobianMatrix {k n : ℕ} (ψ : (Fin k → ℝ) → (Fin n → ℝ))
    (x : Fin k → ℝ) : Matrix (Fin n) (Fin k) ℝ :=
  Matrix.of fun i j ↦ Real.partialDeriv j (fun y ↦ ψ y i) x

@[simp] lemma jacobianMatrix_apply {k n : ℕ} (ψ : (Fin k → ℝ) → (Fin n → ℝ))
    (x : Fin k → ℝ) (i : Fin n) (j : Fin k) :
    jacobianMatrix ψ x i j = Real.partialDeriv j (fun y ↦ ψ y i) x := rfl

/-- The `r × r` Jacobian minor of `ψ` selected by row indices `I` and column indices `J`. -/
noncomputable def jacobianMinor {k n r : ℕ} (ψ : (Fin k → ℝ) → (Fin n → ℝ))
    (I : Fin r → Fin n) (J : Fin r → Fin k) (x : Fin k → ℝ) : ℝ :=
  ((jacobianMatrix ψ x).submatrix I J).det

@[simp] lemma jacobianMinor_apply {k n r : ℕ} (ψ : (Fin k → ℝ) → (Fin n → ℝ))
    (I : Fin r → Fin n) (J : Fin r → Fin k) (x : Fin k → ℝ) :
    jacobianMinor ψ I J x = ((jacobianMatrix ψ x).submatrix I J).det := rfl

lemma fderiv_apply_eq_mulVec {k n : ℕ} {ψ : (Fin k → ℝ) → (Fin n → ℝ)} {x : Fin k → ℝ}
    (hψ : DifferentiableAt ℝ ψ x) (v : Fin k → ℝ) (i : Fin n) :
    fderiv ℝ ψ x v i = ∑ j : Fin k, jacobianMatrix ψ x i j * v j := by
  have hcomp : ∀ i', DifferentiableAt ℝ (fun y ↦ ψ y i') x := fun i' ↦
    (differentiableAt_pi.mp hψ) i'
  have hfd_i : fderiv ℝ ψ x v i = fderiv ℝ (fun y ↦ ψ y i) x v := by
    have h1 := ((ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt.comp x hψ.hasFDerivAt).fderiv
    simpa [Function.comp_def] using congrArg (fun L : (Fin k → ℝ) →L[ℝ] ℝ ↦ L v) h1.symm
  rw [hfd_i]
  have hv : v = ∑ j : Fin k, v j • Pi.single j (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm, jacobianMatrix, Matrix.of_apply,
    Real.partialDeriv_eq_fderiv_single j (hcomp i)]

lemma fderiv_scalar_apply_eq_sum {k : ℕ} {f : (Fin k → ℝ) → ℝ} {x : Fin k → ℝ}
    (hf : DifferentiableAt ℝ f x) (v : Fin k → ℝ) :
    fderiv ℝ f x v = ∑ j : Fin k, Real.partialDeriv j f x * v j := by
  have hv : v = ∑ j : Fin k, v j • Pi.single j (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm, Real.partialDeriv_eq_fderiv_single j hf]

lemma isConst_of_jacobianMatrix_eq_zero {k n : ℕ} {ψ : (Fin k → ℝ) → (Fin n → ℝ)}
    {s : Set (Fin k → ℝ)} (hs_open : IsOpen s) (hs_conv : Convex ℝ s)
    (hψ_diff : DifferentiableOn ℝ ψ s) (hzero : ∀ x ∈ s, jacobianMatrix ψ x = 0)
    {x y : Fin k → ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    ψ x = ψ y := by
  refine hs_conv.is_const_of_fderivWithin_eq_zero hψ_diff (fun z hz ↦ ?_) hx hy
  rw [fderivWithin_of_isOpen hs_open hz]
  ext v i
  rw [fderiv_apply_eq_mulVec (hψ_diff.differentiableAt (hs_open.mem_nhds hz)), hzero z hz]
  simp

/-! ### 2. Elementary linear algebra of bordered minors -/

private lemma det_submatrix_eq_zero_of_row_linearComb {m k r : ℕ}
    (A : Matrix (Fin m) (Fin k) ℝ) (w : Fin r → (Fin k → ℝ))
    (hspan : ∀ i : Fin m, ∃ c : Fin r → ℝ, ∀ j : Fin k, A i j = ∑ a : Fin r, c a * w a j)
    (I : Fin (r + 1) → Fin m) (J : Fin (r + 1) → Fin k) :
    (A.submatrix I J).det = 0 := by
  choose c hc using hspan
  let C : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := Matrix.of fun p q ↦
    Fin.lastCases 0 (fun a ↦ c (I p) a) q
  let W : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := Matrix.of fun q t ↦
    Fin.lastCases 0 (fun a ↦ w a (J t)) q
  have hmul : A.submatrix I J = C * W := by
    ext p t
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, Fin.sum_univ_castSucc, C, W,
      Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last, mul_zero, add_zero]
    exact hc (I p) (J t)
  have hCdet : C.det = 0 := Matrix.det_eq_zero_of_column_eq_zero (Fin.last r) fun p ↦ by
    simp [C]
  rw [hmul, Matrix.det_mul, hCdet, zero_mul]

private lemma exists_linearComb_of_bordered_det_eq_zero {r k : ℕ}
    (R : Fin r → (Fin k → ℝ)) (row : Fin k → ℝ) (J : Fin r → Fin k)
    (hM_ne : (Matrix.of fun a b : Fin r ↦ R a (J b)).det ≠ 0)
    (hborder : ∀ j₀ : Fin k,
      (Matrix.of fun (p q : Fin (r + 1)) ↦
        Fin.snoc (α := fun _ ↦ Fin k → ℝ) R row p
          (Fin.snoc (α := fun _ ↦ Fin k) J j₀ q)).det = 0) :
    ∃ c : Fin r → ℝ, ∀ j : Fin k, row j = ∑ a : Fin r, c a * R a j := by
  let M : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun a b ↦ R a (J b)
  let v : Fin r → ℝ := fun b ↦ row (J b)
  let c : Fin r → ℝ := Matrix.vecMul v M⁻¹
  have hc_match : ∀ b : Fin r, ∑ a : Fin r, c a * M a b = row (J b) := fun b ↦ by
    have hmul : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM_ne)
    have hvm : Matrix.vecMul c M = v := by
      rw [show c = Matrix.vecMul v M⁻¹ from rfl, Matrix.vecMul_vecMul, hmul, Matrix.vecMul_one]
    simpa [Matrix.vecMul, dotProduct] using congrFun hvm b
  refine ⟨c, fun j₀ ↦ ?_⟩
  let B : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
    Matrix.of fun p q ↦
      Fin.snoc (α := fun _ ↦ Fin k → ℝ) R row p (Fin.snoc (α := fun _ ↦ Fin k) J j₀ q)
  let E : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := Matrix.of fun p q ↦
    if p = q then 1
    else if p = Fin.last r then Fin.lastCases 0 (fun a ↦ -c a) q
    else 0
  have hE_det : E.det = 1 := by
    rw [Matrix.det_succ_column E (Fin.last r)]
    rw [Finset.sum_eq_single (Fin.last r)]
    · have hE_ll : E (Fin.last r) (Fin.last r) = 1 := by simp [E]
      have hsub : E.submatrix (Fin.last r).succAbove (Fin.last r).succAbove = 1 := by
        ext a b
        simp only [Matrix.submatrix_apply, Fin.succAbove_last, E, Matrix.of_apply,
          Matrix.one_apply]
        by_cases hab : a = b
        · subst hab; simp
        · have hne1 : a.castSucc ≠ b.castSucc := fun h ↦ hab (Fin.castSucc_injective r h)
          have hne2 : a.castSucc ≠ Fin.last r := Fin.castSucc_ne_last a
          simp [hab, hne1, hne2]
      rw [hE_ll, hsub, Matrix.det_one, mul_one, mul_one, ← two_mul, pow_mul, neg_one_sq, one_pow]
    · intro p _ hp
      have hEp : E p (Fin.last r) = 0 := by simp [E, hp]
      rw [hEp, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hEB_det : (E * B).det = 0 := by
    rw [Matrix.det_mul, hE_det, one_mul]; exact hborder j₀
  have hEB_last : ∀ b : Fin r, (E * B) (Fin.last r) b.castSucc = 0 := fun b ↦ by
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    have hlast : E (Fin.last r) (Fin.last r) * B (Fin.last r) b.castSucc = row (J b) := by
      simp [E, B]
    have hsum : ∑ a : Fin r, E (Fin.last r) a.castSucc * B a.castSucc b.castSucc =
        -(∑ a : Fin r, c a * M a b) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hne : Fin.last r ≠ a.castSucc := (Fin.castSucc_ne_last a).symm
      simp only [E, B, M, Matrix.of_apply, ite_eq_right hne, ↓reduceIte, Fin.lastCases_castSucc,
        Fin.snoc_castSucc, neg_mul]
    rw [hlast, hsum, hc_match b, neg_add_cancel]
  have hEB_sub : (E * B).submatrix (Fin.last r).succAbove (Fin.last r).succAbove = M := by
    ext a b
    simp only [Matrix.submatrix_apply, Fin.succAbove_last, Matrix.mul_apply]
    rw [Finset.sum_eq_single a.castSucc]
    · simp [E, B, M]
    · intro q _ hqa
      have hne1 : a.castSucc ≠ q := hqa.symm
      have hne2 : a.castSucc ≠ Fin.last r := Fin.castSucc_ne_last a
      simp [E, hne1, hne2]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hEB_ll : (E * B) (Fin.last r) (Fin.last r) = row j₀ - ∑ a : Fin r, c a * R a j₀ := by
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    have hlast : E (Fin.last r) (Fin.last r) * B (Fin.last r) (Fin.last r) = row j₀ := by
      simp [E, B]
    have hsum : ∑ a : Fin r, E (Fin.last r) a.castSucc * B a.castSucc (Fin.last r) =
        -(∑ a : Fin r, c a * R a j₀) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hne : Fin.last r ≠ a.castSucc := (Fin.castSucc_ne_last a).symm
      simp only [E, B, Matrix.of_apply, ite_eq_right hne, ↓reduceIte, Fin.lastCases_castSucc,
        Fin.snoc_castSucc, Fin.snoc_last, neg_mul]
    rw [hlast, hsum, neg_add_eq_sub]
  rw [Matrix.det_succ_row (E * B) (Fin.last r), Fin.sum_univ_castSucc] at hEB_det
  have hsum0 : ∑ b : Fin r, (-1 : ℝ) ^ ((Fin.last r : ℕ) + (b.castSucc : ℕ)) *
      (E * B) (Fin.last r) b.castSucc *
      ((E * B).submatrix (Fin.last r).succAbove b.castSucc.succAbove).det = 0 :=
    Finset.sum_eq_zero fun b _ ↦ by rw [hEB_last b, mul_zero, zero_mul]
  rw [hsum0, zero_add, hEB_ll, hEB_sub, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    at hEB_det
  have hdiff0 : row j₀ - ∑ a : Fin r, c a * R a j₀ = 0 :=
    (mul_eq_zero.mp hEB_det).resolve_right hM_ne
  exact sub_eq_zero.mp hdiff0

private lemma det_replace_rows_eq {k r : ℕ} (J : Fin r ↪ Fin k)
    (R : Fin r → (Fin k → ℝ)) :
    (Matrix.of fun (i j : Fin k) ↦
      if h : ∃ a : Fin r, J a = i then R h.choose j
      else if i = j then (1 : ℝ) else 0).det =
    (Matrix.of fun a b : Fin r ↦ R a (J b)).det := by
  classical
  -- Permute Fin k to Fin r ⊕ {i // i ∉ range J} to get a block upper-triangular matrix.
  let S : Finset (Fin k) := Finset.univ.filter fun i ↦ i ∉ Set.range J
  let eS : Fin S.card ≃ {i : Fin k // i ∈ S} := S.equivFin.symm
  have hcard : r + S.card = k := by
    have hdisj : Disjoint (Finset.univ.image J) S := by
      rw [Finset.disjoint_left]
      intro i hi hS
      rcases Finset.mem_image.mp hi with ⟨a, _, rfl⟩
      exact (Finset.mem_filter.mp hS).2 ⟨a, rfl⟩
    have hunion : Finset.univ.image J ∪ S = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter,
        S, Set.mem_range, iff_true]
      exact em (∃ a, J a = i)
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injective _ J.injective, Finset.card_univ, Fintype.card_fin] at hsum
    exact hsum.symm
  let σ : Fin (r + S.card) ≃ Fin k :=
    Equiv.ofBijective (Fin.addCases (fun a ↦ J a) (fun b ↦ (eS b).1)) <| by
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp [hcard]⟩
      intro x y hxy
      refine Fin.addCases (fun a₁ ↦ Fin.addCases (fun a₂ ↦ ?_) (fun b₂ ↦ ?_) y)
        (fun b₁ ↦ Fin.addCases (fun a₂ ↦ ?_) (fun b₂ ↦ ?_) y) x hxy
      · intro h; simp only [Fin.addCases_left] at h; rw [J.injective h]
      · intro h; simp only [Fin.addCases_left, Fin.addCases_right] at h
        exact absurd ⟨a₁, h⟩ (Finset.mem_filter.mp (eS b₂).2).2
      · intro h; simp only [Fin.addCases_left, Fin.addCases_right] at h
        exact absurd ⟨a₂, h.symm⟩ (Finset.mem_filter.mp (eS b₁).2).2
      · intro h; simp only [Fin.addCases_right] at h
        have hb : eS b₁ = eS b₂ := Subtype.ext h
        rw [eS.injective hb]
  let A : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j ↦
    if h : ∃ a : Fin r, J a = i then R h.choose j else if i = j then 1 else 0
  let B : Matrix (Fin (r + S.card)) (Fin (r + S.card)) ℝ := A.submatrix σ σ
  have hAB : B.det = A.det := by
    have hperm := Matrix.det_reindex_self σ.symm A
    have hsub : Matrix.reindex σ.symm σ.symm A = B := rfl
    rwa [hsub] at hperm
  rw [← hAB]
  -- Now prove by induction on m = S.card that an (r + m) × (r + m) matrix whose last m rows
  -- agree with the identity has determinant equal to its top-left r × r block.
  have hblock : ∀ (m : ℕ) (P : Matrix (Fin (r + m)) (Fin (r + m)) ℝ),
      (∀ (b : Fin m) (q : Fin (r + m)),
        P (Fin.natAdd r b) q = if Fin.natAdd r b = q then 1 else 0) →
      P.det = (P.submatrix (Fin.castAdd m) (Fin.castAdd m)).det := by
    intro m
    induction m with
    | zero =>
      intro P _
      have hcast : P.submatrix (Fin.castAdd 0) (Fin.castAdd 0) = P := by
        ext a b; rfl
      rw [hcast]
    | succ m ih =>
      intro P hP
      let Q : Matrix (Fin ((r + m) + 1)) (Fin ((r + m) + 1)) ℝ := P
      have hlast_eq : Fin.last (r + m) = Fin.natAdd r (Fin.last m) := by ext; simp
      change Q.det = (P.submatrix (Fin.castAdd (m + 1)) (Fin.castAdd (m + 1))).det
      rw [Matrix.det_succ_row Q (Fin.last (r + m))]
      rw [Finset.sum_eq_single (Fin.last (r + m))]
      · have hdiag : Q (Fin.last (r + m)) (Fin.last (r + m)) = 1 := by
          change P (Fin.last (r + m)) (Fin.last (r + m)) = 1
          rw [hlast_eq, hP (Fin.last m)]; simp
        rw [hdiag, mul_one, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
        let P' : Matrix (Fin (r + m)) (Fin (r + m)) ℝ :=
          Q.submatrix (Fin.last (r + m)).succAbove (Fin.last (r + m)).succAbove
        have hP' : ∀ (b : Fin m) (q : Fin (r + m)),
            P' (Fin.natAdd r b) q = if Fin.natAdd r b = q then 1 else 0 := fun b q ↦ by
          dsimp only [P']
          rw [Matrix.submatrix_apply, Fin.succAbove_last]
          change P (Fin.natAdd r b).castSucc q.castSucc = if Fin.natAdd r b = q then 1 else 0
          have h1 : (Fin.natAdd r b).castSucc = Fin.natAdd r b.castSucc := by ext; simp
          rw [h1, hP b.castSucc]
          by_cases hbq : Fin.natAdd r b = q
          · rw [ite_eq_left hbq, ← hbq, ← h1, ite_eq_left rfl]
          · rw [ite_eq_right hbq,
              ite_eq_right (fun heq ↦ hbq (Fin.castSucc_injective _ (h1 ▸ heq)))]
        have heq_sub : P'.submatrix (Fin.castAdd m) (Fin.castAdd m) =
            P.submatrix (Fin.castAdd (m + 1)) (Fin.castAdd (m + 1)) := by
          ext a b
          simp only [P', Q, Matrix.submatrix_apply, Fin.succAbove_last]
          have hca : ∀ x : Fin r, (Fin.castAdd m x).castSucc = Fin.castAdd (m + 1) x := fun x ↦ by
            ext; rfl
          rw [hca a, hca b]
        rw [ih P' hP', heq_sub]
      · intro q _ hq
        have hPq : Q (Fin.last (r + m)) q = 0 := by
          change P (Fin.last (r + m)) q = 0
          rw [hlast_eq, hP (Fin.last m), ite_eq_right (by rwa [← hlast_eq, eq_comm])]
        rw [hPq, mul_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hB_bot : ∀ (b : Fin S.card) (q : Fin (r + S.card)),
      B (Fin.natAdd r b) q = if Fin.natAdd r b = q then 1 else 0 := fun b q ↦ by
    dsimp only [B, A]
    rw [Matrix.submatrix_apply, Matrix.of_apply]
    have hσb : σ (Fin.natAdd r b) = (eS b).1 := by
      simp [σ, Equiv.ofBijective_apply]
    have hnot : ¬ ∃ a : Fin r, J a = σ (Fin.natAdd r b) := by
      rw [hσb]; exact (Finset.mem_filter.mp (eS b).2).2
    rw [dite_eq_right hnot]
    by_cases hbq : Fin.natAdd r b = q
    · rw [ite_eq_left hbq, ite_eq_left (congrArg σ hbq)]
    · rw [ite_eq_right hbq, ite_eq_right (fun h ↦ hbq (σ.injective h))]
  rw [hblock S.card B hB_bot]
  congr 1
  ext a b
  dsimp only [B, A]
  simp only [Matrix.submatrix_apply, Matrix.of_apply]
  have hσa : σ (Fin.castAdd S.card a) = J a := by simp [σ, Equiv.ofBijective_apply]
  have hσb : σ (Fin.castAdd S.card b) = J b := by simp [σ, Equiv.ofBijective_apply]
  rw [hσa, hσb]
  have hex : ∃ a' : Fin r, J a' = J a := ⟨a, rfl⟩
  rw [dite_eq_left hex, J.injective hex.choose_spec]

/-! ### 3. Test functions and Lagrange-multiplier fiber cutting -/

/-- Auxiliary positive barrier function `∏_j (1 - x_j^2)` on `openUnitCube k`, vanishing on the
boundary `Real.unitCube k \ openUnitCube k`. -/
def cubeBarrier (k : ℕ) (x : Fin k → ℝ) : ℝ :=
  ∏ j : Fin k, (1 - (x j) ^ 2)

/-- Augmented barrier functions `h_0 = cubeBarrier k` and `h_{i+1} = (2 + x_i) * cubeBarrier k`. -/
def fiberTestFun (k : ℕ) (t : Fin (k + 1)) (x : Fin k → ℝ) : ℝ :=
  Fin.cases (cubeBarrier k x) (fun i ↦ (2 + x i) * cubeBarrier k x) t

private lemma cubeBarrier_pos {k : ℕ} {x : Fin k → ℝ} (hx : x ∈ openUnitCube k) :
    0 < cubeBarrier k x :=
  Finset.prod_pos fun j _ ↦ by
    have ⟨h1, h2⟩ := mem_openUnitCube_iff.mp hx j
    nlinarith

private lemma cubeBarrier_eq_zero_of_notMem {k : ℕ} {x : Fin k → ℝ}
    (hx_cube : x ∈ Real.unitCube k) (hx_not : x ∉ openUnitCube k) :
    cubeBarrier k x = 0 := by
  have hex : ∃ j : Fin k, x j = -1 ∨ x j = 1 := by
    by_contra hall; push Not at hall
    refine hx_not (mem_openUnitCube_iff.mpr fun j ↦ ?_)
    have ⟨hlo, hhi⟩ := Real.mem_unitCube_iff.mp hx_cube j
    exact ⟨lt_of_le_of_ne hlo (Ne.symm (hall j).1), lt_of_le_of_ne hhi (hall j).2⟩
  obtain ⟨j, hj⟩ := hex
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  rcases hj with h | h <;> rw [h] <;> norm_num

private lemma fiberTestFun_pos {k : ℕ} (t : Fin (k + 1)) {x : Fin k → ℝ}
    (hx : x ∈ openUnitCube k) : 0 < fiberTestFun k t x := by
  refine Fin.cases (cubeBarrier_pos hx) (fun i ↦ ?_) t
  exact mul_pos (by linarith [(mem_openUnitCube_iff.mp hx i).1]) (cubeBarrier_pos hx)

private lemma fiberTestFun_eq_zero_of_notMem {k : ℕ} (t : Fin (k + 1)) {x : Fin k → ℝ}
    (hx_cube : x ∈ Real.unitCube k) (hx_not : x ∉ openUnitCube k) :
    fiberTestFun k t x = 0 := by
  refine Fin.cases (cubeBarrier_eq_zero_of_notMem hx_cube hx_not) (fun i ↦ ?_) t
  simp only [fiberTestFun, Fin.cases_succ, cubeBarrier_eq_zero_of_notMem hx_cube hx_not, mul_zero]

private lemma cubeBarrier_mem {C : FunctionFamily} (hC : IsQuasianalyticClass C) (k : ℕ) :
    cubeBarrier k ∈ C k :=
  hC.finset_prod Finset.univ fun j _ ↦ hC.sub (hC.const k 1) (hC.pow (hC.proj j) 2)

private lemma fiberTestFun_mem {C : FunctionFamily} (hC : IsQuasianalyticClass C) (k : ℕ)
    (t : Fin (k + 1)) : fiberTestFun k t ∈ C k := by
  refine Fin.cases (cubeBarrier_mem hC k) (fun i ↦ ?_) t
  exact hC.mul (hC.add (hC.const k 2) (hC.proj i)) (cubeBarrier_mem hC k)

private lemma partialDeriv_fiberTestFun_succ {k : ℕ} (i j : Fin k) (x : Fin k → ℝ) :
    Real.partialDeriv j (fiberTestFun k i.succ) x =
      (if j = i then (1 : ℝ) else 0) * cubeBarrier k x +
        (2 + x i) * Real.partialDeriv j (cubeBarrier k) x := by
  have hfun : fiberTestFun k i.succ = fun y ↦ (2 + y i) * cubeBarrier k y := by
    ext y; simp [fiberTestFun]
  rw [hfun]
  have hf : HasDerivAt (fun s : ℝ ↦ 2 + Function.update x j s i)
      (if j = i then (1 : ℝ) else 0) (x j) := by
    by_cases hji : j = i
    · subst hji
      simpa using (hasDerivAt_id (x j)).const_add (2 : ℝ)
    · have hne : i ≠ j := Ne.symm hji
      simp only [ite_eq_right hji, Function.update_of_ne hne]
      exact hasDerivAt_const (x j) (2 + x i)
  have hg : DifferentiableAt ℝ (fun s : ℝ ↦ cubeBarrier k (Function.update x j s)) (x j) := by
    change DifferentiableAt ℝ (fun s : ℝ ↦ ∏ a : Fin k, (1 - (Function.update x j s a) ^ 2)) (x j)
    refine DifferentiableAt.fun_finsetProd fun a _ ↦ ?_
    by_cases haj : a = j
    · subst haj; simp only [Function.update_self]
      exact (differentiableAt_const 1).sub ((differentiableAt_id).pow 2)
    · simp only [Function.update_of_ne haj]; exact differentiableAt_const _
  have hprod := hf.fun_mul hg.hasDerivAt
  have hder := hprod.deriv
  simpa [Real.partialDeriv_apply, Function.update_eq_self] using hder

namespace IsQuasianalyticClass

variable {C : FunctionFamily}

/-- Every `r × r` Jacobian minor of a map with components in `C k` belongs to `C k`. -/
theorem jacobianMinor_mem (hC : IsQuasianalyticClass C) {k n r : ℕ}
    {ψ : (Fin k → ℝ) → (Fin n → ℝ)} (hψ : ∀ i, (fun x ↦ ψ x i) ∈ C k)
    (I : Fin r → Fin n) (J : Fin r → Fin k) :
    jacobianMinor ψ I J ∈ C k := by
  have heq : jacobianMinor ψ I J = fun x ↦
      ∑ σ : Equiv.Perm (Fin r), (Equiv.Perm.sign σ : ℝ) *
        ∏ a : Fin r, Real.partialDeriv (J a) (fun y ↦ ψ y (I (σ a))) x := by
    ext x
    simp only [jacobianMinor, Matrix.det_apply, Matrix.submatrix_apply, jacobianMatrix,
      Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
  rw [heq]
  exact hC.finset_sum Finset.univ fun σ _ ↦
    hC.smul _ (hC.finset_prod Finset.univ fun a _ ↦ hC.partialDeriv (J a) (hψ (I (σ a))))

/-- **Constant-rank fiber cutting (RSW Lemma 2.6)**: if `ψ : unitCube k → unitCube n` is a
quasianalytic map whose Jacobian attains rank `r` (`0 < r < k`) on `Real.unitCube k` and all
`(r + 1) × (r + 1)` minors vanish identically on `Real.unitCube k`, then there exists `M ∈ C k`,
not identically zero on `Real.unitCube k`, such that
`ψ '' openUnitCube k = ψ '' {x ∈ openUnitCube k | M x = 0}`. -/
theorem exists_fiberCutting_minor (hC : IsQuasianalyticClass C) {k n r : ℕ}
    {ψ : (Fin k → ℝ) → (Fin n → ℝ)} (hψ : IsQuasianalyticMap C ψ)
    (hr_lt : r < k)
    (hr_att : ∃ (I : Fin r ↪ Fin n) (J : Fin r ↪ Fin k) (x : Fin k → ℝ),
      x ∈ Real.unitCube k ∧ jacobianMinor ψ I J x ≠ 0)
    (hr_max : ∀ (I' : Fin (r + 1) → Fin n) (J' : Fin (r + 1) → Fin k),
      ∀ x ∈ Real.unitCube k, jacobianMinor ψ I' J' x = 0) :
    ∃ M ∈ C k, (∃ x ∈ Real.unitCube k, M x ≠ 0) ∧
      ψ '' openUnitCube k = ψ '' {x ∈ openUnitCube k | M x = 0} := by
  classical
  -- Step 1: pick x₀ ∈ openUnitCube k where some r × r minor I₀, J₀ is nonzero.
  obtain ⟨I₀, J₀, x_cube, hx_cube, hmin_ne⟩ := hr_att
  have hmin_cont : ContinuousOn (jacobianMinor ψ I₀ J₀) (Real.unitCube k) :=
    hC.continuousOn_unitCube (hC.jacobianMinor_mem hψ.1 I₀ J₀)
  have hx₀_ex : ∃ x₀ ∈ openUnitCube k, jacobianMinor ψ I₀ J₀ x₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have hcl : Set.EqOn (jacobianMinor ψ I₀ J₀) (fun _ ↦ 0) (Real.unitCube k) := by
      have h0 : closure (openUnitCube k) = Real.unitCube k := closure_openUnitCube k
      have hclosed : IsClosed {z ∈ Real.unitCube k | jacobianMinor ψ I₀ J₀ z = 0} := by
        have hcomp : IsClosed (Real.unitCube k) := by
          rw [Real.unitCube_def]; exact isClosed_set_pi fun _ _ ↦ isClosed_Icc
        exact hmin_cont.preimage_isClosed_of_isClosed hcomp isClosed_singleton
      have hsub : openUnitCube k ⊆ {z ∈ Real.unitCube k | jacobianMinor ψ I₀ J₀ z = 0} :=
        fun z hz ↦ ⟨openUnitCube_subset_unitCube k hz, hall z hz⟩
      intro z hz
      exact (hclosed.closure_subset_iff.mpr hsub (h0.symm ▸ hz)).2
    exact hmin_ne (hcl hx_cube)
  obtain ⟨x₀, hx₀_open, hx₀_ne⟩ := hx₀_ex
  -- Step 2: find t : Fin (k + 1) and j₀ : Fin k such that the (r + 1) × (r + 1) minor of
  -- (ψ, fiberTestFun k t) with rows (I₀, last) and cols (J₀, j₀) is nonzero at x₀.
  let augMap : Fin (k + 1) → (Fin k → ℝ) → (Fin (n + 1) → ℝ) := fun t x ↦
    Fin.snoc (ψ x) (fiberTestFun k t x)
  have haug_mem : ∀ t i, (fun x ↦ augMap t x i) ∈ C k := fun t i ↦
    Fin.lastCases (by simpa [augMap] using fiberTestFun_mem hC k t)
      (fun a ↦ by simpa [augMap] using hψ.1 a) i
  have haug_ex : ∃ (t : Fin (k + 1)) (j₀ : Fin k),
      jacobianMinor (augMap t) (Fin.snoc (fun a ↦ (I₀ a).castSucc) (Fin.last n))
        (Fin.snoc J₀ j₀) x₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have hlin : ∀ t : Fin (k + 1), ∃ c : Fin r → ℝ, ∀ j : Fin k,
        Real.partialDeriv j (fiberTestFun k t) x₀ =
          ∑ a : Fin r, c a * jacobianMatrix ψ x₀ (I₀ a) j := fun t ↦ by
      refine exists_linearComb_of_bordered_det_eq_zero
        (fun a j ↦ jacobianMatrix ψ x₀ (I₀ a) j)
        (fun j ↦ Real.partialDeriv j (fiberTestFun k t) x₀) J₀ hx₀_ne fun j₀ ↦ ?_
      have h0 := hall t j₀
      dsimp only [jacobianMinor] at h0
      rw [← h0]; congr 1
      ext p q
      refine Fin.lastCases ?_ (fun a ↦ ?_) p <;>
        simp [jacobianMatrix, augMap]
    obtain ⟨c₀, hc₀⟩ := hlin 0
    have he_span : ∀ i : Fin k, ∃ c : Fin r → ℝ, ∀ j : Fin k,
        (if i = j then (1 : ℝ) else 0) =
          ∑ a : Fin r, c a * jacobianMatrix ψ x₀ (I₀ a) j := fun i ↦ by
      obtain ⟨ci, hci⟩ := hlin i.succ
      have hb_pos : 0 < cubeBarrier k x₀ := cubeBarrier_pos hx₀_open
      have hb_ne : cubeBarrier k x₀ ≠ 0 := ne_of_gt hb_pos
      refine ⟨fun a ↦ (ci a - (2 + x₀ i) * c₀ a) / cubeBarrier k x₀, fun j ↦ ?_⟩
      have hder := partialDeriv_fiberTestFun_succ i j x₀
      have h0j : Real.partialDeriv j (cubeBarrier k) x₀ =
          ∑ a : Fin r, c₀ a * jacobianMatrix ψ x₀ (I₀ a) j := by
        simpa [fiberTestFun] using hc₀ j
      have hij := hci j
      rw [hder, h0j] at hij
      have hlin_comb : (if j = i then (1 : ℝ) else 0) * cubeBarrier k x₀ =
          ∑ a : Fin r, (ci a - (2 + x₀ i) * c₀ a) * jacobianMatrix ψ x₀ (I₀ a) j := by
        rw [Finset.sum_congr rfl fun a _ ↦ sub_mul _ _ _, Finset.sum_sub_distrib,
          Finset.sum_congr rfl fun a _ ↦ mul_assoc _ _ _, ← Finset.mul_sum]
        linarith
      have hdiv : (if j = i then (1 : ℝ) else 0) =
          ∑ a : Fin r, ((ci a - (2 + x₀ i) * c₀ a) / cubeBarrier k x₀) *
            jacobianMatrix ψ x₀ (I₀ a) j := by
        rw [Finset.sum_congr rfl fun a _ ↦ div_mul_eq_mul_div _ _ _, ← Finset.sum_div,
          ← hlin_comb, mul_div_cancel_right₀ _ hb_ne]
      by_cases hij_eq : i = j
      · subst hij_eq; simpa using hdiv
      · have hji : j ≠ i := Ne.symm hij_eq
        simpa [hij_eq, hji] using hdiv
    -- Contradiction: (1 : Matrix (Fin k) (Fin k) ℝ) has an (r + 1) × (r + 1) minor equal to 1!
    let emb : Fin (r + 1) → Fin k := fun p ↦ ⟨p.1, Nat.lt_of_lt_of_le p.2 hr_lt⟩
    have hdet0 : ((1 : Matrix (Fin k) (Fin k) ℝ).submatrix emb emb).det = 0 :=
      det_submatrix_eq_zero_of_row_linearComb 1 (fun a j ↦ jacobianMatrix ψ x₀ (I₀ a) j)
        (fun i ↦ by
          obtain ⟨c, hc⟩ := he_span i
          exact ⟨c, fun j ↦ by simpa [Matrix.one_apply] using hc j⟩) emb emb
    have hsub1 : (1 : Matrix (Fin k) (Fin k) ℝ).submatrix emb emb = 1 := by
      ext p q
      simp only [Matrix.submatrix_apply, Matrix.one_apply, emb, Fin.ext_iff]
    rw [hsub1, Matrix.det_one] at hdet0
    exact one_ne_zero hdet0
  obtain ⟨t, j₀, hM_x₀⟩ := haug_ex
  let M : (Fin k → ℝ) → ℝ :=
    jacobianMinor (augMap t) (Fin.snoc (fun a ↦ (I₀ a).castSucc) (Fin.last n)) (Fin.snoc J₀ j₀)
  have hM_mem : M ∈ C k := hC.jacobianMinor_mem (haug_mem t) _ _
  refine ⟨M, hM_mem, ⟨x₀, openUnitCube_subset_unitCube k hx₀_open, hM_x₀⟩, ?_⟩
  -- Step 3: show ψ '' openUnitCube k = ψ '' {x ∈ openUnitCube k | M x = 0}.
  refine Set.Subset.antisymm ?_ (Set.image_mono fun _ hx ↦ hx.1)
  rintro _ ⟨x₁, hx₁_open, rfl⟩
  let F : Set (Fin k → ℝ) := {x ∈ Real.unitCube k | ψ x = ψ x₁}
  have hcube_comp : IsCompact (Real.unitCube k) := by
    rw [Real.unitCube_def]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hψ_cont : ContinuousOn ψ (Real.unitCube k) := hψ.continuousOn hC
  have hF_closed : IsClosed F := by
    have hcube_closed : IsClosed (Real.unitCube k) := hcube_comp.isClosed
    exact hψ_cont.preimage_isClosed_of_isClosed hcube_closed isClosed_singleton
  have hF_comp : IsCompact F := hcube_comp.of_isClosed_subset hF_closed fun _ hx ↦ hx.1
  have hF_ne : F.Nonempty := ⟨x₁, openUnitCube_subset_unitCube k hx₁_open, rfl⟩
  have hht_cont : ContinuousOn (fiberTestFun k t) F :=
    (hC.continuousOn_unitCube (fiberTestFun_mem hC k t)).mono fun _ hx ↦ hx.1
  obtain ⟨x_star, hx_star_F, hx_star_max⟩ := hF_comp.exists_isMaxOn hF_ne hht_cont
  have hx_star_open : x_star ∈ openUnitCube k := by
    by_contra hnot
    have h0 := fiberTestFun_eq_zero_of_notMem t hx_star_F.1 hnot
    have hpos := fiberTestFun_pos t hx₁_open
    have hle : fiberTestFun k t x₁ ≤ fiberTestFun k t x_star :=
      hx_star_max ⟨openUnitCube_subset_unitCube k hx₁_open, rfl⟩
    linarith
  refine ⟨x_star, ⟨hx_star_open, ?_⟩, hx_star_F.2⟩
  -- Show M x_star = 0 by splitting on whether any r × r minor of Dψ(x_star) is nonzero.
  by_cases hrank : ∃ (I : Fin r ↪ Fin n) (J : Fin r ↪ Fin k), jacobianMinor ψ I J x_star ≠ 0
  · obtain ⟨I, J, hIJ_ne⟩ := hrank
    -- Build smooth map G : Fin k → ℝ → Fin k → ℝ with G x (J a) = ψ x (I a), G x j = x j off J.
    obtain ⟨Uψ, hUψ_open, hUψ_sub, hψ_cd⟩ := hψ.smooth hC
    obtain ⟨Uh, hUh_open, hUh_sub, hh_cd⟩ := hC.smooth (fiberTestFun_mem hC k t)
    let U : Set (Fin k → ℝ) := Uψ ∩ Uh ∩ openUnitCube k
    have hU_open : IsOpen U := (hUψ_open.inter hUh_open).inter (isOpen_openUnitCube k)
    have hx_star_U : x_star ∈ U :=
      ⟨⟨hUψ_sub (openUnitCube_subset_unitCube k hx_star_open),
        hUh_sub (openUnitCube_subset_unitCube k hx_star_open)⟩, hx_star_open⟩
    let G : (Fin k → ℝ) → (Fin k → ℝ) := fun x j ↦
      if h : ∃ a : Fin r, J a = j then ψ x (I h.choose) else x j
    have hG_cd : ContDiffOn ℝ ⊤ G U := by
      refine contDiffOn_pi.mpr fun j ↦ ?_
      dsimp only [G]
      split_ifs with h
      · exact ((contDiffOn_pi.mp hψ_cd (I h.choose)).mono
          (Set.inter_subset_left.trans Set.inter_subset_left))
      · exact contDiffOn_pi.mp contDiffOn_id j
    have hG_cd_at : ContDiffAt ℝ ⊤ G x_star := hG_cd.contDiffAt (hU_open.mem_nhds hx_star_U)
    have hG_jac : jacobianMatrix G x_star = Matrix.of fun (i j : Fin k) ↦
        if h : ∃ a : Fin r, J a = i then jacobianMatrix ψ x_star (I h.choose) j
        else if i = j then (1 : ℝ) else 0 := by
      ext i j
      simp only [jacobianMatrix, Matrix.of_apply, G]
      split_ifs with h hij
      · rfl
      · subst hij
        have heq : (fun s : ℝ ↦ Function.update x_star i s i) = id := by ext s; simp
        change deriv (fun s : ℝ ↦ Function.update x_star i s i) (x_star i) = 1
        rw [heq]; exact deriv_id _
      · have hne : i ≠ j := hij
        change deriv (fun s : ℝ ↦ Function.update x_star j s i) (x_star j) = 0
        simp only [Function.update_of_ne hne, deriv_const]
    have hG_det_ne : (jacobianMatrix G x_star).det ≠ 0 := by
      rw [hG_jac, det_replace_rows_eq J (fun a j ↦ jacobianMatrix ψ x_star (I a) j)]
      exact hIJ_ne
    -- Build ContinuousLinearEquiv e corresponding to fderiv ℝ G x_star.
    let Astar : Matrix (Fin k) (Fin k) ℝ := jacobianMatrix G x_star
    have hA_unit : IsUnit Astar := (Matrix.isUnit_iff_isUnit_det Astar).mpr
      (isUnit_iff_ne_zero.mpr hG_det_ne)
    let eLin : (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ) :=
      LinearEquiv.ofLinearMap Astar.toLin' Astar⁻¹.toLin'
        (by
          rw [← Matrix.toLin'_mul,
            Matrix.mul_nonsing_inv Astar (isUnit_iff_ne_zero.mpr hG_det_ne), Matrix.toLin'_one])
        (by
          rw [← Matrix.toLin'_mul,
            Matrix.nonsing_inv_mul Astar (isUnit_iff_ne_zero.mpr hG_det_ne), Matrix.toLin'_one])
    let e : (Fin k → ℝ) ≃L[ℝ] (Fin k → ℝ) := eLin.toContinuousLinearEquiv
    have hG_strict : HasStrictFDerivAt G (e : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)) x_star := by
      have h1 : HasStrictFDerivAt G (fderiv ℝ G x_star) x_star :=
        hG_cd_at.hasStrictFDerivAt_fderiv (by simp)
      have heq : fderiv ℝ G x_star = (e : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)) := by
        ext v i
        rw [fderiv_apply_eq_mulVec h1.differentiableAt v i]
        change ∑ j, Astar i j * v j = Matrix.mulVec Astar v i
        rfl
      rwa [heq] at h1
    let H : (Fin k → ℝ) → (Fin k → ℝ) := hG_strict.localInverse G e x_star
    -- Define projection P w j := if j ∈ range J then G x_star j else w j, and γ := H ∘ P.
    let Lcomp : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ) :=
      (Matrix.of fun (i j : Fin k) ↦
        if (∃ a : Fin r, J a = i) then (0 : ℝ) else if i = j then 1 else 0
      ).toLin'.toContinuousLinearMap
    let Pconst : Fin k → ℝ := fun j ↦ if (∃ a : Fin r, J a = j) then G x_star j else 0
    let P : (Fin k → ℝ) → (Fin k → ℝ) := fun w ↦ Pconst + Lcomp w
    have hP_apply : ∀ w j,
        P w j = if (∃ a : Fin r, J a = j) then G x_star j else w j := fun w j ↦ by
      simp only [P, Pconst, Lcomp, Pi.add_apply, LinearMap.coe_toContinuousLinearMap',
        Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
      split_ifs with h
      · simp
      · rw [zero_add, Finset.sum_eq_single j]
        · simp
        · intro b _ hbj; simp [Ne.symm hbj]
        · intro hmem; exact absurd (Finset.mem_univ j) hmem
    have hP_xstar : P x_star = G x_star := funext fun j ↦ by
      rw [hP_apply]; split_ifs with h
      · rfl
      · simp [G, h]
    let γ : (Fin k → ℝ) → (Fin k → ℝ) := H ∘ P
    have hγ_xstar : γ x_star = x_star := by
      simp [γ, H, hP_xstar]
    have hP_strict : HasStrictFDerivAt P Lcomp x_star :=
      (Lcomp.hasStrictFDerivAt (x := x_star)).const_add Pconst
    have hH_strict : HasStrictFDerivAt H (e.symm : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)) (G x_star) :=
      hG_strict.to_localInverse
    have hγ_strict : HasStrictFDerivAt γ ((e.symm : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)).comp Lcomp)
        x_star := by
      have h1 := hH_strict
      rw [← hP_xstar] at h1
      exact h1.comp x_star hP_strict
    -- Choose a small ball B(x_star, δ) mapped by γ into U where G(γ w) = P w and minor IJ ≠ 0.
    have hγ_cont : ContinuousAt γ x_star := hγ_strict.continuousAt
    have hP_cont : ContinuousAt P x_star := hP_strict.continuousAt
    have hH_ev_diff : ∀ᶠ y in nhds (G x_star), DifferentiableAt ℝ H y := by
      have hopen := (hG_strict.toOpenPartialHomeomorph G).open_target
      have hmem := hG_strict.image_mem_toOpenPartialHomeomorph_target
      have hev_eq : ∀ᶠ y in nhds (G x_star), G (H y) = y := hG_strict.eventually_right_inverse
      have hH_tend := hG_strict.localInverse_tendsto
      have hG_inv_near : ∀ᶠ x in nhds x_star, (jacobianMatrix G x).det ≠ 0 := by
        have hcont : ContinuousAt (fun x ↦ (jacobianMatrix G x).det) x_star := by
          have hmem_G : ∀ i, (fun x ↦ G x i) ∈ C k := fun i ↦ by
            dsimp only [G]; split_ifs with h
            · exact hψ.1 (I h.choose)
            · exact hC.proj i
          have hdet_mem : jacobianMinor G id id ∈ C k := hC.jacobianMinor_mem hmem_G id id
          have hdet_eq : (fun x ↦ (jacobianMatrix G x).det) = jacobianMinor G id id := by
            ext x; simp [jacobianMinor]
          rw [hdet_eq]
          exact (hC.continuousOn_unitCube hdet_mem).continuousAt
            ((isOpen_openUnitCube k).mem_nhds hx_star_open |> fun h ↦
              Filter.mem_of_superset h (openUnitCube_subset_unitCube k))
        exact hcont.eventually_ne hG_det_ne
      filter_upwards [hopen.mem_nhds hmem, hev_eq, hH_tend.eventually hG_inv_near,
        hH_tend.eventually (hU_open.mem_nhds hx_star_U),
        hH_tend.eventually ((hG_strict.toOpenPartialHomeomorph G).open_source.mem_nhds
          hG_strict.mem_toOpenPartialHomeomorph_source)] with y hyT hGHy hdetHy hHyU hyS
      have hcdHy : ContDiffAt ℝ ⊤ G (H y) := hG_cd.contDiffAt (hU_open.mem_nhds hHyU)
      let Ay := jacobianMatrix G (H y)
      let eLy : (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ) :=
        LinearEquiv.ofLinearMap Ay.toLin' Ay⁻¹.toLin'
          (by rw [← Matrix.toLin'_mul, Matrix.mul_nonsing_inv Ay (isUnit_iff_ne_zero.mpr hdetHy),
                Matrix.toLin'_one])
          (by rw [← Matrix.toLin'_mul, Matrix.nonsing_inv_mul Ay (isUnit_iff_ne_zero.mpr hdetHy),
                Matrix.toLin'_one])
      let ey : (Fin k → ℝ) ≃L[ℝ] (Fin k → ℝ) := eLy.toContinuousLinearEquiv
      have hGy : HasStrictFDerivAt G (ey : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)) (H y) := by
        have h1 := hcdHy.hasStrictFDerivAt_fderiv (by simp)
        have heq : fderiv ℝ G (H y) = (ey : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)) := by
          ext v i; rw [fderiv_apply_eq_mulVec h1.differentiableAt v i]; rfl
        rwa [heq] at h1
      have hleft : ∀ᶠ z in nhds (H y), H (G z) = z := by
        filter_upwards [(hG_strict.toOpenPartialHomeomorph G).open_source.mem_nhds hyS] with z hz
        exact (hG_strict.toOpenPartialHomeomorph G).left_inv hz
      have hHy_strict := hGy.to_local_left_inverse hleft
      rw [hGHy] at hHy_strict
      exact hHy_strict.differentiableAt
    have hIJ_ev : ∀ᶠ x in nhds x_star, jacobianMinor ψ I J x ≠ 0 :=
      ((hC.continuousOn_unitCube (hC.jacobianMinor_mem hψ.1 I J)).continuousAt
        (Filter.mem_of_superset ((isOpen_openUnitCube k).mem_nhds hx_star_open)
          (openUnitCube_subset_unitCube k))).eventually_ne hIJ_ne
    have hball_ev : ∀ᶠ w in nhds x_star,
        γ w ∈ U ∧ G (γ w) = P w ∧ DifferentiableAt ℝ γ w ∧ jacobianMinor ψ I J (γ w) ≠ 0 := by
      have hP_tend : Filter.Tendsto P (nhds x_star) (nhds (G x_star)) := by
        rw [← hP_xstar]; exact hP_cont.tendsto
      have hγ_tend : Filter.Tendsto γ (nhds x_star) (nhds x_star) := by
        simpa [hγ_xstar] using hγ_cont.tendsto
      filter_upwards [hγ_tend.eventually (hU_open.mem_nhds hx_star_U),
        hP_tend.eventually hG_strict.eventually_right_inverse,
        hP_tend.eventually hH_ev_diff, hγ_tend.eventually hIJ_ev]
        with w hwU hGPw hHdiff hIJw
      refine ⟨hwU, hGPw, hHdiff.comp w ((Lcomp.differentiableAt (x := w)).const_add Pconst), hIJw⟩
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp hball_ev
    -- Show ψ (γ w) = ψ x_star for all w ∈ Metric.ball x_star δ.
    have hψγ_const : ∀ w ∈ Metric.ball x_star δ, ψ (γ w) = ψ x_star := by
      intro w hw
      have hψγ_diff : DifferentiableOn ℝ (ψ ∘ γ) (Metric.ball x_star δ) := fun z hz ↦ by
        have ⟨hzU, _, hγd, _⟩ := hball (Metric.mem_ball.mp hz)
        exact ((hψ_cd.differentiableOn (by simp)).differentiableAt
          (hUψ_open.mem_nhds hzU.1.1)).comp z hγd |>.differentiableWithinAt
      have hψγ_zero : ∀ z ∈ Metric.ball x_star δ, jacobianMatrix (ψ ∘ γ) z = 0 := by
        intro z hz
        have ⟨hzU, hGPz, hγd, hIJz⟩ := hball (Metric.mem_ball.mp hz)
        have hψd : DifferentiableAt ℝ ψ (γ z) :=
          (hψ_cd.differentiableOn (by simp)).differentiableAt (hUψ_open.mem_nhds hzU.1.1)
        -- On Metric.ball x_star δ, ψ (γ z') (I a) = G (γ z') (J a) = P z' (J a) = G x_star (J a).
        have hI_zero : ∀ a : Fin r, ∀ l : Fin k,
            fderiv ℝ (fun u ↦ ψ (γ u) (I a)) z (Pi.single l 1) = 0 := fun a l ↦ by
          have hev : (fun u ↦ ψ (γ u) (I a)) =ᶠ[nhds z] Function.const _ (G x_star (J a)) := by
            filter_upwards [Metric.isOpen_ball.mem_nhds hz] with u hu
            have ⟨_, hGPu, _, _⟩ := hball (Metric.mem_ball.mp hu)
            have hJa : G (γ u) (J a) = ψ (γ u) (I a) := by
              have hex : ∃ a' : Fin r, J a' = J a := ⟨a, rfl⟩
              dsimp only [G]; rw [dite_eq_left hex, J.injective hex.choose_spec]
            rw [← hJa, hGPu, hP_apply, ite_eq_left ⟨a, rfl⟩]
            rfl
          rw [hev.fderiv_eq, fderiv_const]; simp
        -- Every row i of Dψ(γ z) is a linear combination of rows {I a} by hr_max!
        have hrow_lin : ∀ i : Fin n, ∃ c : Fin r → ℝ, ∀ j : Fin k,
            jacobianMatrix ψ (γ z) i j = ∑ a : Fin r, c a * jacobianMatrix ψ (γ z) (I a) j :=
          fun i ↦ exists_linearComb_of_bordered_det_eq_zero
            (fun a j ↦ jacobianMatrix ψ (γ z) (I a) j)
            (fun j ↦ jacobianMatrix ψ (γ z) i j) J hIJz fun j₀ ↦ by
              have h0 := hr_max (Fin.snoc I i) (Fin.snoc J j₀) (γ z)
                (openUnitCube_subset_unitCube k hzU.2)
              dsimp only [jacobianMinor] at h0
              rw [← h0]; congr 1
              ext p q; refine Fin.lastCases ?_ (fun a ↦ ?_) p <;> simp [jacobianMatrix]
        ext i l
        simp only [jacobianMatrix, Matrix.of_apply, Matrix.zero_apply]
        have hcomp_i : DifferentiableAt ℝ (fun u ↦ ψ (γ u) i) z :=
          (differentiableAt_pi.mp (hψd.comp z hγd)) i
        change Real.partialDeriv l (fun u ↦ ψ (γ u) i) z = 0
        rw [Real.partialDeriv_eq_fderiv_single l hcomp_i]
        have hchain : fderiv ℝ (fun u ↦ ψ (γ u) i) z (Pi.single l 1) =
            ∑ j : Fin k, jacobianMatrix ψ (γ z) i j * fderiv ℝ γ z (Pi.single l 1) j := by
          have h1 : fderiv ℝ (fun u ↦ ψ (γ u) i) z =
              (fderiv ℝ (fun y ↦ ψ y i) (γ z)).comp (fderiv ℝ γ z) :=
            ((differentiableAt_pi.mp hψd i).hasFDerivAt.comp z hγd.hasFDerivAt).fderiv
          rw [h1, ContinuousLinearMap.comp_apply,
            fderiv_scalar_apply_eq_sum (differentiableAt_pi.mp hψd i)]
          rfl
        rw [hchain]
        obtain ⟨c, hc⟩ := hrow_lin i
        simp_rw [hc, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        simp_rw [mul_assoc]
        rw [← Finset.mul_sum]
        have hchain_a : ∑ j : Fin k, jacobianMatrix ψ (γ z) (I a) j *
            fderiv ℝ γ z (Pi.single l 1) j =
            fderiv ℝ (fun u ↦ ψ (γ u) (I a)) z (Pi.single l 1) := by
          have h1 : fderiv ℝ (fun u ↦ ψ (γ u) (I a)) z =
              (fderiv ℝ (fun y ↦ ψ y (I a)) (γ z)).comp (fderiv ℝ γ z) :=
            ((differentiableAt_pi.mp hψd (I a)).hasFDerivAt.comp z hγd.hasFDerivAt).fderiv
          rw [h1, ContinuousLinearMap.comp_apply,
            fderiv_scalar_apply_eq_sum (differentiableAt_pi.mp hψd (I a))]
          rfl
        rw [hchain_a, hI_zero a l, mul_zero]
      have heq := isConst_of_jacobianMatrix_eq_zero Metric.isOpen_ball
        (convex_ball x_star δ) hψγ_diff hψγ_zero hw (Metric.mem_ball_self hδ_pos)
      simpa [Function.comp_def, hγ_xstar] using heq
    -- Therefore h_t ∘ γ has a local maximum at x_star!
    have hloc_max : IsLocalMax (fiberTestFun k t ∘ γ) x_star := by
      refine Filter.eventually_of_mem (Metric.ball_mem_nhds x_star hδ_pos) fun w hw ↦ ?_
      have ⟨hwU, _, _, _⟩ := hball (Metric.mem_ball.mp hw)
      have hmemF : γ w ∈ F := ⟨openUnitCube_subset_unitCube k hwU.2,
        (hψγ_const w hw).trans hx_star_F.2⟩
      simpa [Function.comp_def, hγ_xstar] using hx_star_max hmemF
    have hder0 : fderiv ℝ (fiberTestFun k t ∘ γ) x_star = 0 := hloc_max.fderiv_eq_zero
    -- Deduce ∇h_t(x_star) lies in span {Dψ_{I a}(x_star)}.
    have hh_diff : DifferentiableAt ℝ (fiberTestFun k t) x_star :=
      (hh_cd.differentiableOn (by simp)).differentiableAt (hUh_open.mem_nhds hx_star_U.1.2)
    have hchain0 : ∀ v : Fin k → ℝ,
        fderiv ℝ (fiberTestFun k t) x_star (e.symm (Lcomp v)) = 0 := fun v ↦ by
      have h1 : fderiv ℝ (fiberTestFun k t ∘ γ) x_star =
          (fderiv ℝ (fiberTestFun k t) x_star).comp
            ((e.symm : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)).comp Lcomp) := by
        have hhd := hh_diff.hasFDerivAt
        rw [← hγ_xstar] at hhd
        simpa [hγ_xstar] using (hhd.comp x_star hγ_strict.hasFDerivAt).fderiv
      have := congrArg (fun L : (Fin k → ℝ) →L[ℝ] ℝ ↦ L v) (h1.symm.trans hder0)
      simpa using this
    let Mstar : Matrix (Fin r) (Fin r) ℝ := (jacobianMatrix ψ x_star).submatrix I J
    let c : Fin r → ℝ := Matrix.vecMul (fun b ↦ Real.partialDeriv (J b) (fiberTestFun k t) x_star)
      Mstar⁻¹
    have hc_match : ∀ b : Fin r,
        ∑ a : Fin r, c a * jacobianMatrix ψ x_star (I a) (J b) =
          Real.partialDeriv (J b) (fiberTestFun k t) x_star := fun b ↦ by
      have hmul : Mstar⁻¹ * Mstar = 1 :=
        Matrix.nonsing_inv_mul Mstar (isUnit_iff_ne_zero.mpr hIJ_ne)
      have hvm : Matrix.vecMul c Mstar =
          fun b ↦ Real.partialDeriv (J b) (fiberTestFun k t) x_star := by
        rw [show c = Matrix.vecMul _ Mstar⁻¹ from rfl, Matrix.vecMul_vecMul, hmul,
          Matrix.vecMul_one]
      simpa [Matrix.vecMul, dotProduct, Mstar] using congrFun hvm b
    have hgrad_span : ∀ j : Fin k, Real.partialDeriv j (fiberTestFun k t) x_star =
        ∑ a : Fin r, c a * jacobianMatrix ψ x_star (I a) j := by
      intro j
      by_cases hj : ∃ a : Fin r, J a = j
      · obtain ⟨b, rfl⟩ := hj; exact (hc_match b).symm
      · let u : Fin k → ℝ := e.symm (Pi.single j 1)
        have hLu : Lcomp (Pi.single j 1) = Pi.single j 1 := by
          ext i
          simp only [Lcomp, LinearMap.coe_toContinuousLinearMap',
            Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.single_apply]
          rw [Finset.sum_eq_single j]
          · by_cases hij : i = j
            · subst hij; simp [hj]
            · simp [hij]
          · intro b _ hbj; simp [hbj]
          · intro hmem; exact absurd (Finset.mem_univ j) hmem
        have hAu : Matrix.mulVec Astar u = Pi.single j 1 := by
          have heu : e u = Pi.single j 1 := e.apply_symm_apply _
          simpa [e, eLin] using heu
        have hu_rowI : ∀ a : Fin r, ∑ l : Fin k, jacobianMatrix ψ x_star (I a) l * u l = 0 :=
          fun a ↦ by
            have hJa := congrFun hAu (J a)
            have hne : J a ≠ j := fun heq ↦ hj ⟨a, heq⟩
            rw [Pi.single_eq_of_ne hne] at hJa
            have hrow : Astar (J a) = fun l ↦ jacobianMatrix ψ x_star (I a) l := by
              ext l; simp only [Astar, hG_jac, Matrix.of_apply]
              have hex : ∃ a' : Fin r, J a' = J a := ⟨a, rfl⟩
              rw [dite_eq_left hex, J.injective hex.choose_spec]
            simpa [Matrix.mulVec, dotProduct, hrow] using hJa
        have hu_off : ∀ l : Fin k, (¬ ∃ a : Fin r, J a = l) → u l = if l = j then 1 else 0 :=
          fun l hl ↦ by
            have hl_eq := congrFun hAu l
            have hrow : Astar l = fun m ↦ if l = m then (1 : ℝ) else 0 := by
              ext m; simp [Astar, hG_jac, hl]
            have hmul_l : Matrix.mulVec Astar u l = u l := by
              simp [Matrix.mulVec, dotProduct, hrow]
            rw [hmul_l, Pi.single_apply] at hl_eq
            exact hl_eq
        have h0 : ∑ l : Fin k, Real.partialDeriv l (fiberTestFun k t) x_star * u l = 0 := by
          have h := hchain0 (Pi.single j 1)
          rw [hLu, fderiv_scalar_apply_eq_sum hh_diff] at h
          exact h
        let δ : Fin k → ℝ := fun l ↦
          Real.partialDeriv l (fiberTestFun k t) x_star -
            ∑ a : Fin r, c a * jacobianMatrix ψ x_star (I a) l
        have hδ_sum : ∑ l : Fin k, δ l * u l = 0 := by
          simp_rw [δ, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
          rw [h0, Finset.sum_comm]
          have h2 : ∑ a : Fin r, ∑ l : Fin k, c a * jacobianMatrix ψ x_star (I a) l * u l = 0 :=
            Finset.sum_eq_zero fun a _ ↦ by
              simp_rw [mul_assoc, ← Finset.mul_sum, hu_rowI a, mul_zero]
          rw [h2, sub_zero]
        have hδ_j : ∑ l : Fin k, δ l * u l = δ j := by
          rw [Finset.sum_eq_single j]
          · rw [hu_off j hj, ite_eq_left rfl, mul_one]
          · intro l _ hlj
            by_cases hl : ∃ a : Fin r, J a = l
            · obtain ⟨b, rfl⟩ := hl
              have hδb : δ (J b) = 0 := sub_eq_zero.mpr (hc_match b).symm
              rw [hδb, zero_mul]
            · rw [hu_off l hl, ite_eq_right hlj, mul_zero]
          · intro hmem; exact absurd (Finset.mem_univ j) hmem
        rw [hδ_j] at hδ_sum
        exact sub_eq_zero.mp hδ_sum
    -- Every row of D(augMap t)(x_star) lies in span {Dψ_{I a}(x_star)} (dimension ≤ r)!
    have haug_span : ∀ i : Fin (n + 1), ∃ c' : Fin r → ℝ, ∀ j : Fin k,
        jacobianMatrix (augMap t) x_star i j =
          ∑ a : Fin r, c' a * jacobianMatrix ψ x_star (I a) j := fun i ↦ by
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · exact ⟨c, fun j ↦ by simpa [jacobianMatrix, augMap] using hgrad_span j⟩
      · obtain ⟨ci, hci⟩ := exists_linearComb_of_bordered_det_eq_zero
          (fun a j ↦ jacobianMatrix ψ x_star (I a) j)
          (fun j ↦ jacobianMatrix ψ x_star i' j) J hIJ_ne fun j₁ ↦ by
            have h0 := hr_max (Fin.snoc I i') (Fin.snoc J j₁) x_star
              (openUnitCube_subset_unitCube k hx_star_open)
            dsimp only [jacobianMinor] at h0
            rw [← h0]; congr 1
            ext p q; refine Fin.lastCases ?_ (fun a ↦ ?_) p <;> simp [jacobianMatrix]
        exact ⟨ci, fun j ↦ by simpa [jacobianMatrix, augMap] using hci j⟩
    exact det_submatrix_eq_zero_of_row_linearComb (jacobianMatrix (augMap t) x_star)
      (fun a j ↦ jacobianMatrix ψ x_star (I a) j) haug_span _ _
  · -- Subcase: all r × r minors of Dψ(x_star) vanish, so M x_star = 0 by Laplace expansion!
    push Not at hrank
    have hM_all : ∀ (I : Fin r → Fin n) (J : Fin r → Fin k), jacobianMinor ψ I J x_star = 0 := by
      intro I J
      by_cases hI : Function.Injective I
      · by_cases hJ : Function.Injective J
        · exact hrank ⟨I, hI⟩ ⟨J, hJ⟩
        · obtain ⟨b₁, b₂, hEq, hne⟩ := Function.not_injective_iff.mp hJ
          exact Matrix.det_zero_of_column_eq hne (fun a ↦ by simp [hEq])
      · obtain ⟨a₁, a₂, hEq, hne⟩ := Function.not_injective_iff.mp hI
        exact Matrix.det_zero_of_row_eq hne (funext fun b ↦ by simp [hEq])
    dsimp only [M, jacobianMinor]
    rw [Matrix.det_succ_row _ (Fin.last r)]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    have hsub_zero : (((jacobianMatrix (augMap t) x_star).submatrix
        (Fin.snoc (fun a ↦ (I₀ a).castSucc) (Fin.last n)) (Fin.snoc J₀ j₀)).submatrix
        (Fin.last r).succAbove q.succAbove).det = 0 := by
      have hsub_eq : ((jacobianMatrix (augMap t) x_star).submatrix
          (Fin.snoc (fun a ↦ (I₀ a).castSucc) (Fin.last n)) (Fin.snoc J₀ j₀)).submatrix
          (Fin.last r).succAbove q.succAbove =
          (jacobianMatrix ψ x_star).submatrix I₀ (Fin.snoc J₀ j₀ ∘ q.succAbove) := by
        ext a b
        simp [jacobianMatrix, augMap, Fin.succAbove_last]
      rw [hsub_eq]
      exact hM_all I₀ (Fin.snoc J₀ j₀ ∘ q.succAbove)
    rw [hsub_zero, mul_zero]

/-! ### 4. Trichotomy dispatcher and empty-interior dimension drop -/

/-- **Dimension-dropping trichotomy for `ψ '' openUnitCube k`**: for every quasianalytic map
`ψ : unitCube k → unitCube n`, either
1. `ψ '' openUnitCube k = {ψ 0}` (constant on `openUnitCube k`, covering `k = 0` and rank `0`),
2. `ψ '' openUnitCube k` is a finite union of `η t '' openUnitCube (d t)` with `d t < k` and
   `IsQuasianalyticMap C (η t)`, or
3. `0 < k`, `k ≤ n`, and some `k × k` minor `jacobianMinor ψ I id` is not identically zero on
   `Real.unitCube k`. -/
theorem exists_fullRank_or_dim_drop (hC : IsQuasianalyticClass C)
    (hdiv : HasMonomialDivisionAtOrigin C) {k n : ℕ}
    {ψ : (Fin k → ℝ) → (Fin n → ℝ)} (hψ : IsQuasianalyticMap C ψ) :
    (ψ '' openUnitCube k = {ψ 0}) ∨
    (∃ (R : ℕ) (d : Fin R → ℕ) (η : ∀ t : Fin R, (Fin (d t) → ℝ) → (Fin n → ℝ)),
      (∀ t, d t < k) ∧ (∀ t, IsQuasianalyticMap C (η t)) ∧
      ψ '' openUnitCube k = ⋃ t : Fin R, η t '' openUnitCube (d t)) ∨
    (0 < k ∧ k ≤ n ∧ ∃ I : Fin k ↪ Fin n, ∃ x ∈ Real.unitCube k,
      jacobianMinor ψ I id x ≠ 0) := by
  classical
  -- Find maximum r ≤ k such that some r × r minor of Dψ is nonzero on unitCube k.
  let P : ℕ → Prop := fun r ↦
    ∃ (I : Fin r ↪ Fin n) (J : Fin r ↪ Fin k) (x : Fin k → ℝ),
      x ∈ Real.unitCube k ∧ jacobianMinor ψ I J x ≠ 0
  have hP0 : P 0 := ⟨⟨Fin.elim0, fun a ↦ a.elim0⟩, ⟨Fin.elim0, fun a ↦ a.elim0⟩,
    0, IsQuasianalyticClass.zero_mem_unitCube k, by simp [jacobianMinor]⟩
  have hP_le : ∀ r, P r → r ≤ k := fun r ⟨_, J, _⟩ ↦ by
    have := Fintype.card_le_of_injective J J.injective
    simpa using this
  let S : Finset ℕ := (Finset.range (k + 1)).filter P
  have hS_ne : S.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ k), hP0⟩⟩
  let r : ℕ := S.max' hS_ne
  have hr_mem : r ∈ S := Finset.max'_mem S hS_ne
  have hr_P : P r := (Finset.mem_filter.mp hr_mem).2
  have hr_le : r ≤ k := hP_le r hr_P
  have hr_max : ∀ (I' : Fin (r + 1) → Fin n) (J' : Fin (r + 1) → Fin k),
      ∀ x ∈ Real.unitCube k, jacobianMinor ψ I' J' x = 0 := by
    intro I' J' x hx
    by_cases hI : Function.Injective I'
    · by_cases hJ : Function.Injective J'
      · by_contra hne
        have hP1 : P (r + 1) := ⟨⟨I', hI⟩, ⟨J', hJ⟩, x, hx, hne⟩
        have hle1 : r + 1 ≤ k := hP_le (r + 1) hP1
        have hmem1 : r + 1 ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle1), hP1⟩
        have := Finset.le_max' S (r + 1) hmem1
        omega
      · obtain ⟨b₁, b₂, hEq, hne⟩ := Function.not_injective_iff.mp hJ
        exact Matrix.det_zero_of_column_eq hne (fun a ↦ by simp [hEq])
    · obtain ⟨a₁, a₂, hEq, hne⟩ := Function.not_injective_iff.mp hI
      exact Matrix.det_zero_of_row_eq hne (funext fun b ↦ by simp [hEq])
  rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
  · -- Rank 0: ψ is constant on openUnitCube k.
    left
    have hjac0 : ∀ x ∈ openUnitCube k, jacobianMatrix ψ x = 0 := fun x hx ↦ by
      ext i j
      have h0 : jacobianMinor ψ (fun _ : Fin 1 ↦ i) (fun _ : Fin 1 ↦ j) x = 0 := by
        have h := hr_max (fun _ : Fin (r + 1) ↦ i) (fun _ : Fin (r + 1) ↦ j) x
          (openUnitCube_subset_unitCube k hx)
        generalize hreq : r = r' at hr0 h
        subst hr0; exact h
      simpa [jacobianMinor, Matrix.det_fin_one] using h0
    obtain ⟨U, hU_open, hU_sub, hψ_cd⟩ := hψ.smooth hC
    have hψ_diff : DifferentiableOn ℝ ψ (openUnitCube k) :=
      (hψ_cd.differentiableOn (by simp)).mono ((openUnitCube_subset_unitCube k).trans hU_sub)
    have h0_mem : (0 : Fin k → ℝ) ∈ openUnitCube k :=
      mem_openUnitCube_iff.mpr fun _ ↦ by norm_num
    have hconv : Convex ℝ (openUnitCube k) := convex_pi fun _ _ ↦ convex_Ioo (-1 : ℝ) 1
    ext y
    simp only [Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact isConst_of_jacobianMatrix_eq_zero (isOpen_openUnitCube k) hconv hψ_diff hjac0 hx h0_mem
    · rintro rfl; exact ⟨0, h0_mem, rfl⟩
  · rcases lt_or_eq_of_le hr_le with hr_lt | hr_eq
    · -- 0 < r < k: fiber cutting + zero-locus parametrization drops dimension strictly below k!
      right; left
      obtain ⟨M, hM_mem, hM_ne, hcut⟩ :=
        hC.exists_fiberCutting_minor hψ hr_lt hr_P hr_max
      have hB_qf : IsCompactQF C {x ∈ openUnitCube k | M x = 0} := by
        refine ((IsCompactQF.openUnitCube hC k).inter
          (IsCompactQF.eqLocus hC hM_mem (hC.const k 0))).of_eq ?_
        ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
        exact ⟨fun ⟨hx, _, h0⟩ ↦ ⟨hx, h0⟩,
          fun ⟨hx, h0⟩ ↦ ⟨hx, openUnitCube_subset_unitCube k hx, h0⟩⟩
      obtain ⟨R, d, θ, hd_lt, hθ_map, hBeq⟩ :=
        hC.parametrization_of_isCompactQF_zeroLocus hdiv hB_qf hM_mem hM_ne (fun _ hx ↦ hx.2)
      refine ⟨R, d, fun t ↦ ψ ∘ θ t, hd_lt, fun t ↦ hψ.comp hC (hθ_map t), ?_⟩
      rw [hcut, hBeq, Set.image_iUnion]
      congr 1; ext t; rw [Set.image_comp]
    · -- r = k > 0: J : Fin k ↪ Fin k is a bijection, so det with J = id is also nonzero!
      right; right
      have hr_Pk : P k := hr_eq ▸ hr_P
      have hk_pos : 0 < k := hr_eq ▸ hr_pos
      obtain ⟨I, J, x, hx, hIJ_ne⟩ := hr_Pk
      have hkn : k ≤ n := by
        have := Fintype.card_le_of_injective I I.injective; simpa using this
      refine ⟨hk_pos, hkn, I, x, hx, ?_⟩
      let eJ : Equiv.Perm (Fin k) :=
        Equiv.ofBijective J (Finite.injective_iff_bijective.mp J.injective)
      have hdet_eq : jacobianMinor ψ I J x =
          (Equiv.Perm.sign eJ : ℝ) * jacobianMinor ψ I id x := by
        dsimp only [jacobianMinor]
        have hsub : (jacobianMatrix ψ x).submatrix I J =
            ((jacobianMatrix ψ x).submatrix I id).submatrix id eJ := rfl
        rw [hsub, Matrix.det_permute']
      rw [hdet_eq] at hIJ_ne
      exact right_ne_zero_of_mul hIJ_ne

/-- If `ψ : unitCube n → unitCube n` has a nonzero Jacobian determinant at some point of
`Real.unitCube n`, then `ψ '' openUnitCube n` has nonempty interior in `ℝ^n`. -/
theorem nonempty_interior_of_jacobianMinor_ne_zero (hC : IsQuasianalyticClass C) {n : ℕ}
    {ψ : (Fin n → ℝ) → (Fin n → ℝ)} (hψ : IsQuasianalyticMap C ψ)
    {I : Fin n ↪ Fin n} {x_cube : Fin n → ℝ} (hx_cube : x_cube ∈ Real.unitCube n)
    (hne : jacobianMinor ψ I id x_cube ≠ 0) :
    (interior (ψ '' openUnitCube n)).Nonempty := by
  have hcont : ContinuousOn (jacobianMinor ψ I id) (Real.unitCube n) :=
    hC.continuousOn_unitCube (hC.jacobianMinor_mem hψ.1 I id)
  have hx₀_ex : ∃ x₀ ∈ openUnitCube n, jacobianMinor ψ I id x₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have hcomp : IsClosed (Real.unitCube n) := by
      rw [Real.unitCube_def]; exact isClosed_set_pi fun _ _ ↦ isClosed_Icc
    have hclosed : IsClosed {z ∈ Real.unitCube n | jacobianMinor ψ I id z = 0} :=
      hcont.preimage_isClosed_of_isClosed hcomp isClosed_singleton
    have hsub : openUnitCube n ⊆ {z ∈ Real.unitCube n | jacobianMinor ψ I id z = 0} :=
      fun z hz ↦ ⟨openUnitCube_subset_unitCube n hz, hall z hz⟩
    exact hne (hclosed.closure_subset_iff.mpr hsub ((closure_openUnitCube n).symm ▸ hx_cube)).2
  obtain ⟨x₀, hx₀_open, hx₀_ne⟩ := hx₀_ex
  let eI : Equiv.Perm (Fin n) := Equiv.ofBijective I (Finite.injective_iff_bijective.mp I.injective)
  have hdet_ne : (jacobianMatrix ψ x₀).det ≠ 0 := by
    have hsub : (jacobianMatrix ψ x₀).submatrix I id =
        (jacobianMatrix ψ x₀).submatrix eI id := rfl
    have hperm : ((jacobianMatrix ψ x₀).submatrix eI id).det =
        (Equiv.Perm.sign eI : ℝ) * (jacobianMatrix ψ x₀).det := by
      rw [Matrix.det_permute]
    dsimp only [jacobianMinor] at hx₀_ne
    rw [hsub, hperm] at hx₀_ne
    exact right_ne_zero_of_mul hx₀_ne
  obtain ⟨U, hU_open, hU_sub, hψ_cd⟩ := hψ.smooth hC
  let A := jacobianMatrix ψ x₀
  let eLin : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    LinearEquiv.ofLinearMap A.toLin' A⁻¹.toLin'
      (by rw [← Matrix.toLin'_mul, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet_ne),
            Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hdet_ne),
            Matrix.toLin'_one])
  let e : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) := eLin.toContinuousLinearEquiv
  have hstrict : HasStrictFDerivAt ψ (e : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) x₀ := by
    have h1 := (hψ_cd.contDiffAt (hU_open.mem_nhds
      (hU_sub (openUnitCube_subset_unitCube n hx₀_open)))).hasStrictFDerivAt_fderiv (by simp)
    have heq : fderiv ℝ ψ x₀ = (e : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) := by
      ext v i; rw [fderiv_apply_eq_mulVec h1.differentiableAt v i]; rfl
    rwa [heq] at h1
  have hnhds : ψ '' openUnitCube n ∈ nhds (ψ x₀) := by
    have hmap := hstrict.map_nhds_eq_of_equiv
    rw [← hmap]
    exact Filter.image_mem_map ((isOpen_openUnitCube n).mem_nhds hx₀_open)
  exact ⟨ψ x₀, mem_interior_iff_mem_nhds.mpr hnhds⟩

/-- **Empty-interior dimension drop**: for `n ≥ 1`, every quasianalytic image `ψ '' openUnitCube k`
with empty interior in `ℝ^n` is a finite union of `η t '' openUnitCube (d t)` with `d t < n`. -/
theorem exists_lt_dim_parametrization_of_emptyInterior (hC : IsQuasianalyticClass C)
    (hdiv : HasMonomialDivisionAtOrigin C) {n : ℕ} (hn : 0 < n) :
    ∀ (k : ℕ) (ψ : (Fin k → ℝ) → (Fin n → ℝ)),
      IsQuasianalyticMap C ψ → interior (ψ '' openUnitCube k) = ∅ →
      ∃ (R : ℕ) (d : Fin R → ℕ) (η : ∀ t : Fin R, (Fin (d t) → ℝ) → (Fin n → ℝ)),
        (∀ t, d t < n) ∧ (∀ t, IsQuasianalyticMap C (η t)) ∧
        ψ '' openUnitCube k = ⋃ t : Fin R, η t '' openUnitCube (d t) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro ψ hψ hempty
    rcases hC.exists_fullRank_or_dim_drop hdiv hψ with hconst | hdrop | ⟨hk_pos, hkn, I, x, hx, hne⟩
    · refine ⟨1, fun _ ↦ 0, fun _ _ ↦ ψ 0, fun _ ↦ hn,
        fun _ ↦ ⟨fun i ↦ hC.const 0 (ψ 0 i), fun _ _ ↦ hψ.2 0 (zero_mem_unitCube k)⟩, ?_⟩
      rw [hconst]
      ext y
      simp only [Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_image]
      exact ⟨fun h ↦ ⟨0, 0, mem_openUnitCube_iff.mpr fun i ↦ i.elim0, h.symm⟩,
        fun ⟨_, _, _, h⟩ ↦ h.symm⟩
    · obtain ⟨R, d, η, hd_lt, hη_map, hEq⟩ := hdrop
      have hsub : ∀ t : Fin R, ∃ (Rt : ℕ) (dt : Fin Rt → ℕ)
          (θt : ∀ s : Fin Rt, (Fin (dt s) → ℝ) → (Fin n → ℝ)),
          (∀ s, dt s < n) ∧ (∀ s, IsQuasianalyticMap C (θt s)) ∧
          η t '' openUnitCube (d t) = ⋃ s : Fin Rt, θt s '' openUnitCube (dt s) := fun t ↦ by
        have hsub_empty : interior (η t '' openUnitCube (d t)) = ∅ := by
          refine Set.eq_empty_of_subset (interior_mono ?_) hempty
          rw [hEq]; exact Set.subset_iUnion (fun s ↦ η s '' openUnitCube (d s)) t
        exact ih (d t) (hd_lt t) (η t) (hη_map t) hsub_empty
      choose Rt dt θt hdt hθt hEq_t using hsub
      let Idx := Σ t : Fin R, Fin (Rt t)
      let e : Fin (Fintype.card Idx) ≃ Idx := (Fintype.equivFin Idx).symm
      refine ⟨Fintype.card Idx, fun p ↦ dt (e p).1 (e p).2, fun p ↦ θt (e p).1 (e p).2,
        fun p ↦ hdt (e p).1 (e p).2, fun p ↦ hθt (e p).1 (e p).2, ?_⟩
      rw [hEq]
      ext y
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨t, hy⟩
        rw [hEq_t t] at hy
        rcases Set.mem_iUnion.mp hy with ⟨s, hys⟩
        refine ⟨e.symm ⟨t, s⟩, ?_⟩
        generalize hp : e (e.symm ⟨t, s⟩) = p
        rw [e.apply_symm_apply] at hp; subst hp; exact hys
      · rintro ⟨p, hyp⟩
        refine ⟨(e p).1, ?_⟩
        rw [hEq_t (e p).1]
        exact Set.mem_iUnion.mpr ⟨(e p).2, hyp⟩
    · rcases lt_or_eq_of_le hkn with hlt | rfl
      · exact ⟨1, fun _ ↦ k, fun _ ↦ ψ, fun _ ↦ hlt, fun _ ↦ hψ, by ext y; simp⟩
      · exfalso
        obtain ⟨y, hy⟩ := hC.nonempty_interior_of_jacobianMinor_ne_zero hψ hx hne
        rw [hempty] at hy; exact hy

end IsQuasianalyticClass

end Real
