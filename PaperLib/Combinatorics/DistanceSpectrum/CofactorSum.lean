module

public import PaperLib.Combinatorics.DistanceSpectrum.SignlessLaplacian

/-!
# Matrix Cofactor Sums, Cut-Vertex Gluing, and Distance Polynomial Coefficients

This module develops, under standard Lean axioms, matrix cofactor sums, rank-one all-ones
determinant updates, cut-vertex additive matrix gluing over arbitrary commutative rings, and the
distance determinant, distance cofactor sum, monic distance characteristic polynomial, and signed
distance characteristic coefficient sequence of finite simple graphs.

## Main declarations

- **Matrix cofactor sums & cut-vertex gluing (`Matrix`)**: `cofactorSum`, `cofactorSum_transpose`,
  `cofactorSum_reindex`, `cofactorSum_subsingleton`, `det_add_smul_ones`, `det_add_ones`,
  `cofactorSum_eq_mul_of_cut_add`, `det_eq_add_mul_cofactorSum_of_cut_add`.
- **Distance polynomial invariants & coefficients (`SimpleGraph`)**: `distCofactorSum`, `distDet`,
  `distCharpoly`, `Iso.distCofactorSum_eq`, `Iso.distDet_eq`, `Iso.distCharpoly_eq`,
  `monic_distCharpoly`, `natDegree_distCharpoly`, `splits_distCharpoly_real`,
  `coeff_distCharpoly_card_sub_one`, `coeff_distCharpoly_zero`, `distDetCoeff`,
  `distDetCoeff_eq_coeff_det_sub_X`, `signedDistCoeff`, `signedDistCoeff_eq_neg_coeff`,
  `signedDistCoeff_zero_eq`, `signedDistCoeff_card_sub_one`, `signedDistCoeff_card`,
  `Iso.distDetCoeff_eq`, `Iso.signedDistCoeff_eq`, `signedDistCoeffSeq`,
  `Iso.signedDistCoeffSeq_eq`.
-/

public section

open scoped Matrix Polynomial

/-! ### 1. Matrix Cofactor Sums, Rank-One All-Ones Updates, and Cut-Vertex Gluing -/

namespace Matrix

section CofactorSumBasic

variable {m n R : Type*}

/-- The *cofactor sum* `cof(A) = ∑ u, ∑ v, (adj A)_{u, v}` of a finite square matrix `A` over a
commutative ring `R`. -/
def cofactorSum [Fintype n] [DecidableEq n] [CommRing R] (A : Matrix n n R) : R :=
  ∑ u : n, ∑ v : n, A.adjugate u v

theorem cofactorSum_def [Fintype n] [DecidableEq n] [CommRing R] (A : Matrix n n R) :
    A.cofactorSum = ∑ u : n, ∑ v : n, A.adjugate u v := by rfl

/-- Transposition leaves the cofactor sum invariant. -/
@[simp] theorem cofactorSum_transpose [Fintype n] [DecidableEq n] [CommRing R] (A : Matrix n n R) :
    Aᵀ.cofactorSum = A.cofactorSum := by
  rw [cofactorSum_def, cofactorSum_def, ← adjugate_transpose]
  simp only [transpose_apply]; exact Finset.sum_comm

/-- Simultaneous row-and-column reindexing by an equivalence preserves the cofactor sum. -/
theorem cofactorSum_reindex [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    [CommRing R] (e : m ≃ n) (A : Matrix m m R) :
    (A.reindex e e).cofactorSum = A.cofactorSum := by
  rw [cofactorSum_def, cofactorSum_def, adjugate_reindex]
  exact Fintype.sum_equiv e.symm _ _ fun _ ↦ Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl

/-- On a singleton index type, every square matrix has cofactor sum `1`. -/
@[simp] theorem cofactorSum_subsingleton [Unique n] [DecidableEq n] [CommRing R]
    (A : Matrix n n R) : A.cofactorSum = 1 := by
  rw [cofactorSum_def, adjugate_subsingleton]; simp

end CofactorSumBasic

section AllOnesUpdate

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

private lemma det_updateRow_ones_eq_sum_adjugate (A : Matrix n n R) (i : n) :
    (A.updateRow i fun _ ↦ (1 : R)).det = ∑ j : n, A.adjugate j i := by
  rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose]
  simp [mulVec, dotProduct]

/-- Rank-one all-ones determinant update: adding `x` times the all-ones matrix shifts `det A` by
`x * A.cofactorSum`. -/
theorem det_add_smul_ones (A : Matrix n n R) (x : R) :
    (A + x • Matrix.of fun _ _ ↦ (1 : R)).det = A.det + x * A.cofactorSum := by
  have hS : ∀ S : Finset n,
      (∀ a ∉ S, ((Matrix.of fun i j ↦ if i ∈ S then A i j + x else A i j).updateRow a
        fun _ ↦ (1 : R)).det = (A.updateRow a fun _ ↦ (1 : R)).det) ∧
      (Matrix.of fun i j ↦ if i ∈ S then A i j + x else A i j).det =
        A.det + x * ∑ i ∈ S, (A.updateRow i fun _ ↦ (1 : R)).det := fun S ↦ by
    induction S using Finset.induction_on with
    | empty =>
      have h0 : (Matrix.of fun i j ↦ if i ∈ (∅ : Finset n) then A i j + x else A i j) = A := by
        ext i j; simp
      rw [h0, Finset.sum_empty, mul_zero, add_zero]; exact ⟨fun _ _ ↦ rfl, rfl⟩
    | @insert b S hb ih =>
      let BS : Matrix n n R := Matrix.of fun i j ↦ if i ∈ S then A i j + x else A i j
      have hUpd : (Matrix.of fun i j ↦ if i ∈ insert b S then A i j + x else A i j) =
          BS.updateRow b (A b + x • fun _ ↦ (1 : R)) := by
        ext i j; by_cases hib : i = b <;> simp [BS, hib]
      have hBSb : BS.updateRow b (A b) = BS := by
        ext i j
        by_cases hib : i = b
        · subst hib; simp [BS, hb]
        · simp [hib]
      refine ⟨fun a haIns ↦ ?_, ?_⟩
      · have hab : a ≠ b := fun h ↦ haIns (h ▸ Finset.mem_insert_self b S)
        let M : Matrix n n R := BS.updateRow a fun _ ↦ (1 : R)
        have hComm : (BS.updateRow b (A b + x • fun _ ↦ (1 : R))).updateRow a (fun _ ↦ (1 : R)) =
            M.updateRow b (A b + x • fun _ ↦ (1 : R)) := by
          ext i j
          by_cases hia : i = a
          · subst hia; simp [M, hab]
          · by_cases hib : i = b
            · subst hib; simp [M, hia]
            · simp [M, hia, hib]
        have hMb : M.updateRow b (A b) = M := by
          ext i j
          by_cases hib : i = b
          · subst hib; simp [M, BS, hab.symm, hb]
          · simp [hib]
        have hZero : (M.updateRow b fun _ ↦ (1 : R)).det = 0 :=
          det_zero_of_row_eq hab (by ext j; simp [M, hab])
        rw [hUpd, hComm, det_updateRow_add, det_updateRow_smul, hMb, hZero, mul_zero, add_zero]
        exact ih.1 a (fun h ↦ haIns (Finset.mem_insert_of_mem h))
      · rw [hUpd, det_updateRow_add, det_updateRow_smul, hBSb, ih.2, ih.1 b hb,
          Finset.sum_insert hb]; ring
  have hUniv : (A + x • Matrix.of fun _ _ ↦ (1 : R)) =
      Matrix.of fun i j ↦ if i ∈ (Finset.univ : Finset n) then A i j + x else A i j := by
    ext i j; simp
  rw [hUniv, (hS Finset.univ).2, cofactorSum_def]; congr 2
  exact (Finset.sum_congr rfl fun i _ ↦ det_updateRow_ones_eq_sum_adjugate A i).trans
    Finset.sum_comm

/-- Adding the all-ones matrix shifts `det A` by `A.cofactorSum`. -/
theorem det_add_ones (A : Matrix n n R) :
    (A + Matrix.of fun _ _ ↦ (1 : R)).det = A.det + A.cofactorSum := by
  simpa using det_add_smul_ones A 1

end AllOnesUpdate

section CutAddGluing

variable {W V R : Type*} [CommRing R]

private def pivotEquiv [DecidableEq W] (v₀ : W) : Unit ⊕ {u : W // u ≠ v₀} ≃ W where
  toFun := Sum.elim (fun _ ↦ v₀) Subtype.val
  invFun w := if hw : w = v₀ then .inl () else .inr ⟨w, hw⟩
  left_inv x := by
    rcases x with ⟨⟩ | ⟨u, hu⟩
    · simp
    · simp [hu]
  right_inv w := by by_cases hw : w = v₀ <;> simp [hw]

private def reducedBlock (B : Matrix W W R) (v₀ : W) :
    Matrix {u : W // u ≠ v₀} {u : W // u ≠ v₀} R :=
  Matrix.of fun u u' ↦ B u.1 u'.1 - B u.1 v₀ - B v₀ u'.1

private def borderedZeroMatrix (B : Matrix W W R) (v₀ : W) :
    Matrix (Unit ⊕ {u : W // u ≠ v₀}) (Unit ⊕ {u : W // u ≠ v₀}) R :=
  fromBlocks 0 (Matrix.of fun _ u ↦ B v₀ u.1) (Matrix.of fun u _ ↦ B u.1 v₀) (reducedBlock B v₀)

private lemma det_add_smul_ones_eq_bordered [Fintype W] [DecidableEq W] (B : Matrix W W R)
    {v₀ : W} (hv₀ : B v₀ v₀ = 0) (x : R) :
    (B + x • Matrix.of fun _ _ ↦ (1 : R)).det =
      (borderedZeroMatrix B v₀).det + x * (reducedBlock B v₀).det := by
  let U := {u : W // u ≠ v₀}
  let e := pivotEquiv v₀
  let E : Matrix U Unit R := Matrix.of fun _ _ ↦ 1
  let L : Matrix (Unit ⊕ U) (Unit ⊕ U) R := fromBlocks 1 0 (-E) 1
  have hLdet : L.det = 1 := by rw [det_fromBlocks_zero₁₂, det_one, det_one, mul_one]
  let M : Matrix (Unit ⊕ U) (Unit ⊕ U) R := (B + x • Matrix.of fun _ _ ↦ (1 : R)).submatrix e e
  have hMblk : M = fromBlocks (Matrix.of fun _ _ ↦ x) (Matrix.of fun _ u ↦ B v₀ u.1 + x)
      (Matrix.of fun u _ ↦ B u.1 v₀ + x) (Matrix.of fun u u' ↦ B u.1 u'.1 + x) := by
    ext i j; rcases i with ⟨⟩ | u <;> rcases j with ⟨⟩ | u' <;> simp [M, e, pivotEquiv, hv₀]
  let N : Matrix (Unit ⊕ U) (Unit ⊕ U) R :=
    fromBlocks (Matrix.of fun _ _ ↦ x) (Matrix.of fun _ u ↦ B v₀ u.1)
      (Matrix.of fun u _ ↦ B u.1 v₀) (reducedBlock B v₀)
  have hLM : L * M * Lᵀ = N := by
    rw [hMblk]
    simp only [L, fromBlocks_transpose, fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
      Matrix.zero_mul, Matrix.mul_zero, add_zero, transpose_one, transpose_zero, transpose_neg]
    ext i j; rcases i with ⟨⟩ | u <;> rcases j with ⟨⟩ | u'
    · simp [N, E, reducedBlock]
    · simp [N, E, reducedBlock, Matrix.mul_apply]
    · simp [N, E, reducedBlock, Matrix.mul_apply]
    · simp [N, E, reducedBlock, Matrix.mul_apply]; ring
  have hNdet : N.det = (B + x • Matrix.of fun _ _ ↦ (1 : R)).det := by
    rw [← hLM, det_mul, det_mul, det_transpose, hLdet, one_mul, mul_one,
      det_submatrix_equiv_self e]
  let rowA : Unit ⊕ U → R := Sum.elim 0 fun u ↦ B v₀ u.1
  let rowX : Unit ⊕ U → R := Sum.elim (fun _ ↦ x) 0
  have hNupd : N = (borderedZeroMatrix B v₀).updateRow (.inl ()) (rowA + rowX) := by
    ext i j; rcases i with ⟨⟩ | u <;> rcases j with ⟨⟩ | u' <;>
      simp [N, borderedZeroMatrix, rowA, rowX]
  have hUpdA : (borderedZeroMatrix B v₀).updateRow (.inl ()) rowA = borderedZeroMatrix B v₀ := by
    ext i j; rcases i with ⟨⟩ | u <;> rcases j with ⟨⟩ | u' <;> simp [borderedZeroMatrix, rowA]
  have hUpdX : (borderedZeroMatrix B v₀).updateRow (.inl ()) rowX =
      fromBlocks (Matrix.of fun _ _ ↦ x) 0 (Matrix.of fun u _ ↦ B u.1 v₀) (reducedBlock B v₀) := by
    ext i j; rcases i with ⟨⟩ | u <;> rcases j with ⟨⟩ | u' <;> simp [borderedZeroMatrix, rowX]
  rw [← hNdet, hNupd, det_updateRow_add, hUpdA, hUpdX, det_fromBlocks_zero₁₂]
  have hxDet : (Matrix.of fun _ _ : Unit ↦ x).det = x := by simp
  rw [hxDet]

private lemma det_eq_borderedZeroMatrix_det [Fintype W] [DecidableEq W] (B : Matrix W W R)
    {v₀ : W} (hv₀ : B v₀ v₀ = 0) : B.det = (borderedZeroMatrix B v₀).det := by
  simpa using det_add_smul_ones_eq_bordered B hv₀ 0

private lemma cofactorSum_eq_reducedBlock_det [Fintype W] [DecidableEq W] (B : Matrix W W R)
    {v₀ : W} (hv₀ : B v₀ v₀ = 0) : B.cofactorSum = (reducedBlock B v₀).det := by
  have h1 := det_add_smul_ones_eq_bordered B hv₀ 1
  rw [one_smul, det_add_ones, one_mul, ← det_eq_borderedZeroMatrix_det B hv₀] at h1
  exact add_left_cancel h1

private def cutSplitEquiv [Fintype V] [DecidableEq V] {V₁ V₂ : Finset V} {v : V}
    (hunion : V₁ ∪ V₂ = Finset.univ) (hinter : V₁ ∩ V₂ = {v}) (hv₁ : v ∈ V₁) (hv₂ : v ∈ V₂) :
    {u : V₁ // u ≠ ⟨v, hv₁⟩} ⊕ {w : V₂ // w ≠ ⟨v, hv₂⟩} ≃ {z : V // z ≠ v} where
  toFun := Sum.elim (fun u ↦ ⟨u.1.1, fun h ↦ u.2 (Subtype.ext h)⟩)
    (fun w ↦ ⟨w.1.1, fun h ↦ w.2 (Subtype.ext h)⟩)
  invFun z :=
    if hz₁ : z.1 ∈ V₁ then .inl ⟨⟨z.1, hz₁⟩, fun h ↦ z.2 (congrArg Subtype.val h)⟩
    else .inr ⟨⟨z.1, (Finset.mem_union.mp (hunion ▸ Finset.mem_univ z.1)).resolve_left hz₁⟩,
      fun h ↦ z.2 (congrArg Subtype.val h)⟩
  left_inv x := by
    rcases x with ⟨⟨u, hu₁⟩, hu⟩ | ⟨⟨w, hw₂⟩, hw⟩
    · simp [hu₁]
    · have hwnot₁ : w ∉ V₁ := fun hw₁ ↦ hw <| Subtype.ext <|
        Finset.mem_singleton.mp (hinter ▸ Finset.mem_inter.mpr ⟨hw₁, hw₂⟩)
      simp [hwnot₁]
  right_inv z := by by_cases hz₁ : z.1 ∈ V₁ <;> simp [hz₁]

/-- Cut-vertex multiplicativity of the cofactor sum: if `V = V₁ ∪ V₂` with `V₁ ∩ V₂ = {v}`,
`A v v = 0`, and cross-entries between `V₁ \ {v}` and `V₂ \ {v}` decompose additively through `v`,
then `cof(A) = cof(A|_{V₁ × V₁}) * cof(A|_{V₂ × V₂})`. -/
theorem cofactorSum_eq_mul_of_cut_add [Fintype V] [DecidableEq V]
    {V₁ V₂ : Finset V} {v : V} (hunion : V₁ ∪ V₂ = Finset.univ) (hinter : V₁ ∩ V₂ = {v})
    (A : Matrix V V R) (hvv : A v v = 0)
    (hadd : ∀ u ∈ V₁, u ≠ v → ∀ w ∈ V₂, w ≠ v →
      A u w = A u v + A v w ∧ A w u = A w v + A v u) :
    A.cofactorSum =
      (A.submatrix Subtype.val Subtype.val : Matrix V₁ V₁ R).cofactorSum *
        (A.submatrix Subtype.val Subtype.val : Matrix V₂ V₂ R).cofactorSum := by
  obtain ⟨hv₁, hv₂⟩ := Finset.mem_inter.mp (hinter ▸ Finset.mem_singleton_self v)
  let A₁ : Matrix V₁ V₁ R := A.submatrix Subtype.val Subtype.val
  let A₂ : Matrix V₂ V₂ R := A.submatrix Subtype.val Subtype.val
  let e := cutSplitEquiv hunion hinter hv₁ hv₂
  rw [cofactorSum_eq_reducedBlock_det A hvv,
    cofactorSum_eq_reducedBlock_det A₁ (show A₁ ⟨v, hv₁⟩ ⟨v, hv₁⟩ = 0 from hvv),
    cofactorSum_eq_reducedBlock_det A₂ (show A₂ ⟨v, hv₂⟩ ⟨v, hv₂⟩ = 0 from hvv),
    ← det_submatrix_equiv_self e (reducedBlock A v)]
  have hBlocks : (reducedBlock A v).submatrix e e =
      fromBlocks (reducedBlock A₁ ⟨v, hv₁⟩) 0 0 (reducedBlock A₂ ⟨v, hv₂⟩) := by
    ext x y; rcases x with ⟨⟨u, hu₁⟩, hu⟩ | ⟨⟨w, hw₂⟩, hw⟩ <;>
      rcases y with ⟨⟨u', hu'₁⟩, hu'⟩ | ⟨⟨w', hw'₂⟩, hw'⟩
    · rfl
    · have h1 := (hadd u hu₁ (fun h ↦ hu (Subtype.ext h)) w' hw'₂ (fun h ↦ hw' (Subtype.ext h))).1
      simp only [submatrix_apply, e, cutSplitEquiv, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr,
        reducedBlock, of_apply, fromBlocks_apply₁₂, Matrix.zero_apply]; linear_combination h1
    · have h2 := (hadd u' hu'₁ (fun h ↦ hu' (Subtype.ext h)) w hw₂ (fun h ↦ hw (Subtype.ext h))).2
      simp only [submatrix_apply, e, cutSplitEquiv, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr,
        reducedBlock, of_apply, fromBlocks_apply₂₁, Matrix.zero_apply]; linear_combination h2
    · rfl
  rw [hBlocks, det_fromBlocks_zero₁₂]

private lemma det_bordered_cut_left [Fintype V] [DecidableEq V]
    {V₁ V₂ : Finset V} {v : V} (hunion : V₁ ∪ V₂ = Finset.univ) (hinter : V₁ ∩ V₂ = {v})
    (hv₁ : v ∈ V₁) (hv₂ : v ∈ V₂) (A : Matrix V V R)
    (hadd : ∀ u ∈ V₁, u ≠ v → ∀ w ∈ V₂, w ≠ v →
      A u w = A u v + A v w ∧ A w u = A w v + A v u) :
    (((borderedZeroMatrix A v).submatrix
        ((Equiv.refl Unit).sumCongr (cutSplitEquiv hunion hinter hv₁ hv₂))
        ((Equiv.refl Unit).sumCongr (cutSplitEquiv hunion hinter hv₁ hv₂))).updateRow (.inl ())
      (Sum.elim 0 (Sum.elim (fun u ↦ A v u.1.1) 0))).det =
      (borderedZeroMatrix (A.submatrix Subtype.val Subtype.val : Matrix V₁ V₁ R) ⟨v, hv₁⟩).det *
        (reducedBlock (A.submatrix Subtype.val Subtype.val : Matrix V₂ V₂ R) ⟨v, hv₂⟩).det := by
  let I := {u : V₁ // u ≠ ⟨v, hv₁⟩}
  let K := {w : V₂ // w ≠ ⟨v, hv₂⟩}
  let A₁ : Matrix V₁ V₁ R := A.submatrix Subtype.val Subtype.val
  let A₂ : Matrix V₂ V₂ R := A.submatrix Subtype.val Subtype.val
  let e := cutSplitEquiv hunion hinter hv₁ hv₂
  let eB : Unit ⊕ (I ⊕ K) ≃ Unit ⊕ {z : V // z ≠ v} := (Equiv.refl Unit).sumCongr e
  let r₁ : Unit ⊕ (I ⊕ K) → R := Sum.elim 0 (Sum.elim (fun u ↦ A v u.1.1) 0)
  let assoc₁ : (Unit ⊕ I) ⊕ K ≃ Unit ⊕ (I ⊕ K) := Equiv.sumAssoc Unit I K
  rw [← det_submatrix_equiv_self assoc₁]
  have hBlk : (((borderedZeroMatrix A v).submatrix eB eB).updateRow (.inl ()) r₁).submatrix
      assoc₁ assoc₁ =
      fromBlocks (borderedZeroMatrix A₁ ⟨v, hv₁⟩) 0
        (Matrix.of fun w x ↦ Sum.elim (fun _ ↦ A w.1.1 v) (fun _ ↦ (0 : R)) x)
        (reducedBlock A₂ ⟨v, hv₂⟩) := by
    ext x y; rcases x with (⟨⟩ | ⟨⟨u, hu₁⟩, hu⟩) | ⟨⟨w, hw₂⟩, hw⟩ <;>
      rcases y with (⟨⟩ | ⟨⟨u', hu'₁⟩, hu'⟩) | ⟨⟨w', hw'₂⟩, hw'⟩
    · simp [assoc₁, eB, r₁, borderedZeroMatrix]
    · simp [assoc₁, eB, e, cutSplitEquiv, r₁, borderedZeroMatrix, A₁]
    · simp [assoc₁, r₁]
    · simp [assoc₁, eB, e, cutSplitEquiv, borderedZeroMatrix, A₁]
    · simp [assoc₁, eB, e, cutSplitEquiv, borderedZeroMatrix, reducedBlock, A₁]
    · have h1 := (hadd u hu₁ (fun h ↦ hu (Subtype.ext h)) w' hw'₂ (fun h ↦ hw' (Subtype.ext h))).1
      simp only [submatrix_apply, assoc₁, Equiv.sumAssoc_apply_inl_inr, Equiv.sumAssoc_apply_inr,
        updateRow_ne Sum.inr_ne_inl, eB, Equiv.sumCongr_apply, Sum.map_inr, borderedZeroMatrix,
        fromBlocks_apply₂₂, fromBlocks_apply₁₂, Matrix.zero_apply, e, cutSplitEquiv,
        Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, reducedBlock, of_apply]; linear_combination h1
    · simp [assoc₁, eB, e, cutSplitEquiv, borderedZeroMatrix]
    · have h2 := (hadd u' hu'₁ (fun h ↦ hu' (Subtype.ext h)) w hw₂ (fun h ↦ hw (Subtype.ext h))).2
      simp only [submatrix_apply, assoc₁, Equiv.sumAssoc_apply_inl_inr, Equiv.sumAssoc_apply_inr,
        updateRow_ne Sum.inr_ne_inl, eB, Equiv.sumCongr_apply, Sum.map_inr, borderedZeroMatrix,
        fromBlocks_apply₂₂, fromBlocks_apply₂₁, e, cutSplitEquiv, Equiv.coe_fn_mk, Sum.elim_inl,
        Sum.elim_inr, reducedBlock, of_apply]; linear_combination h2
    · simp [assoc₁, eB, e, cutSplitEquiv, borderedZeroMatrix, reducedBlock, A₂]
  rw [hBlk, det_fromBlocks_zero₁₂]

/-- Cut-vertex determinant gluing law: if `V = V₁ ∪ V₂` with `V₁ ∩ V₂ = {v}`, `A v v = 0`, and
cross-entries between `V₁ \ {v}` and `V₂ \ {v}` decompose additively through `v`, then
`det A = det(A|_{V₁ × V₁}) * cof(A|_{V₂ × V₂}) + cof(A|_{V₁ × V₁}) * det(A|_{V₂ × V₂})`. -/
theorem det_eq_add_mul_cofactorSum_of_cut_add [Fintype V] [DecidableEq V]
    {V₁ V₂ : Finset V} {v : V} (hunion : V₁ ∪ V₂ = Finset.univ) (hinter : V₁ ∩ V₂ = {v})
    (A : Matrix V V R) (hvv : A v v = 0)
    (hadd : ∀ u ∈ V₁, u ≠ v → ∀ w ∈ V₂, w ≠ v →
      A u w = A u v + A v w ∧ A w u = A w v + A v u) :
    A.det =
      (A.submatrix Subtype.val Subtype.val : Matrix V₁ V₁ R).det *
        (A.submatrix Subtype.val Subtype.val : Matrix V₂ V₂ R).cofactorSum +
      (A.submatrix Subtype.val Subtype.val : Matrix V₁ V₁ R).cofactorSum *
        (A.submatrix Subtype.val Subtype.val : Matrix V₂ V₂ R).det := by
  obtain ⟨hv₁, hv₂⟩ := Finset.mem_inter.mp (hinter ▸ Finset.mem_singleton_self v)
  let A₁ : Matrix V₁ V₁ R := A.submatrix Subtype.val Subtype.val
  let A₂ : Matrix V₂ V₂ R := A.submatrix Subtype.val Subtype.val
  let I := {u : V₁ // u ≠ ⟨v, hv₁⟩}
  let K := {w : V₂ // w ≠ ⟨v, hv₂⟩}
  let e : I ⊕ K ≃ {z : V // z ≠ v} := cutSplitEquiv hunion hinter hv₁ hv₂
  let eB : Unit ⊕ (I ⊕ K) ≃ Unit ⊕ {z : V // z ≠ v} := (Equiv.refl Unit).sumCongr e
  rw [det_eq_borderedZeroMatrix_det A hvv,
    det_eq_borderedZeroMatrix_det A₁ (show A₁ ⟨v, hv₁⟩ ⟨v, hv₁⟩ = 0 from hvv),
    det_eq_borderedZeroMatrix_det A₂ (show A₂ ⟨v, hv₂⟩ ⟨v, hv₂⟩ = 0 from hvv),
    cofactorSum_eq_reducedBlock_det A₁ (show A₁ ⟨v, hv₁⟩ ⟨v, hv₁⟩ = 0 from hvv),
    cofactorSum_eq_reducedBlock_det A₂ (show A₂ ⟨v, hv₂⟩ ⟨v, hv₂⟩ = 0 from hvv),
    ← det_submatrix_equiv_self eB (borderedZeroMatrix A v)]
  let B₀ := (borderedZeroMatrix A v).submatrix eB eB
  let r₁ : Unit ⊕ (I ⊕ K) → R := Sum.elim 0 (Sum.elim (fun u ↦ A v u.1.1) 0)
  let r₂ : Unit ⊕ (I ⊕ K) → R := Sum.elim 0 (Sum.elim 0 fun w ↦ A v w.1.1)
  have hRow : B₀ (.inl ()) = r₁ + r₂ := by
    ext j; rcases j with ⟨⟩ | (u | w) <;>
      simp [B₀, borderedZeroMatrix, eB, e, cutSplitEquiv, r₁, r₂]
  have hSplit : B₀.det = (B₀.updateRow (.inl ()) r₁).det + (B₀.updateRow (.inl ()) r₂).det := by
    rw [← det_updateRow_add, ← hRow, updateRow_eq_self]
  have hDet₁ := det_bordered_cut_left hunion hinter hv₁ hv₂ A hadd
  have hunion' : V₂ ∪ V₁ = Finset.univ := Finset.union_comm V₂ V₁ ▸ hunion
  have hinter' : V₂ ∩ V₁ = {v} := Finset.inter_comm V₂ V₁ ▸ hinter
  have hadd' : ∀ w ∈ V₂, w ≠ v → ∀ u ∈ V₁, u ≠ v →
      A w u = A w v + A v u ∧ A u w = A u v + A v w :=
    fun w hw hwv u hu huv ↦ (hadd u hu huv w hw hwv).symm
  let swapIK : Unit ⊕ (K ⊕ I) ≃ Unit ⊕ (I ⊕ K) := (Equiv.refl Unit).sumCongr (Equiv.sumComm K I)
  have hSwap : (B₀.updateRow (.inl ()) r₂).submatrix swapIK swapIK =
      ((borderedZeroMatrix A v).submatrix
        ((Equiv.refl Unit).sumCongr (cutSplitEquiv hunion' hinter' hv₂ hv₁))
        ((Equiv.refl Unit).sumCongr (cutSplitEquiv hunion' hinter' hv₂ hv₁))).updateRow (.inl ())
        (Sum.elim 0 (Sum.elim (fun w ↦ A v w.1.1) 0)) := by
    ext x y; rcases x with ⟨⟩ | (w | u) <;> rcases y with ⟨⟩ | (w' | u') <;>
      simp [B₀, swapIK, eB, e, cutSplitEquiv, r₂]
  have hDet₂ : (B₀.updateRow (.inl ()) r₂).det =
      (borderedZeroMatrix A₂ ⟨v, hv₂⟩).det * (reducedBlock A₁ ⟨v, hv₁⟩).det := by
    rw [← det_submatrix_equiv_self swapIK, hSwap]
    exact det_bordered_cut_left hunion' hinter' hv₂ hv₁ A hadd'
  rw [hSplit, hDet₁, hDet₂]; ring

end CutAddGluing

end Matrix

/-! ### 2. Graph Distance Invariants and Characteristic Coefficients -/

namespace SimpleGraph

section DistanceInvariants

variable {V W : Type*}

/-- The *distance cofactor sum* `cof D(G)` of a finite simple graph `G` over a commutative ring
`R`. -/
noncomputable def distCofactorSum (G : SimpleGraph V) (R : Type*) [Fintype V] [CommRing R] : R :=
  by classical exact (G.distanceMatrix R).cofactorSum

/-- The *distance determinant* `det D(G)` of a finite simple graph `G` over a commutative ring
`R`. -/
noncomputable def distDet (G : SimpleGraph V) (R : Type*) [Fintype V] [CommRing R] : R :=
  by classical exact (G.distanceMatrix R).det

/-- The monic *distance characteristic polynomial* `p_{D(G)}(X) = det(X I - D(G))` of a finite
simple graph `G` over a commutative ring `R`. -/
noncomputable def distCharpoly (G : SimpleGraph V) (R : Type*) [Fintype V] [CommRing R] :
    Polynomial R :=
  by classical exact (G.distanceMatrix R).charpoly

theorem distCofactorSum_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) (R : Type*)
    [CommRing R] : G.distCofactorSum R = (G.distanceMatrix R).cofactorSum := by
  unfold distCofactorSum; congr

@[simp, grind =] theorem distCofactorSum_eq_cofactorSum [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (R : Type*) [CommRing R] :
    G.distCofactorSum R = (G.distanceMatrix R).cofactorSum := G.distCofactorSum_def R

theorem distDet_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) (R : Type*) [CommRing R] :
    G.distDet R = (G.distanceMatrix R).det := by unfold distDet; congr

@[simp, grind =] theorem distDet_eq_det [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (R : Type*) [CommRing R] : G.distDet R = (G.distanceMatrix R).det := G.distDet_def R

theorem distCharpoly_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) (R : Type*)
    [CommRing R] : G.distCharpoly R = (G.distanceMatrix R).charpoly := by
  unfold distCharpoly; congr

@[simp, grind =] theorem distCharpoly_eq_charpoly [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (R : Type*) [CommRing R] : G.distCharpoly R = (G.distanceMatrix R).charpoly :=
  G.distCharpoly_def R

/-- Isomorphic finite simple graphs have equal distance cofactor sums. -/
theorem Iso.distCofactorSum_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (R : Type*) [CommRing R] : G.distCofactorSum R = H.distCofactorSum R := by
  classical rw [distCofactorSum_eq_cofactorSum, distCofactorSum_eq_cofactorSum,
    ← e.reindex_distanceMatrix R, Matrix.cofactorSum_reindex]

/-- Isomorphic finite simple graphs have equal distance determinants. -/
theorem Iso.distDet_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (R : Type*) [CommRing R] : G.distDet R = H.distDet R := by
  classical rw [distDet_eq_det, distDet_eq_det, ← e.reindex_distanceMatrix R,
    Matrix.det_reindex_self]

/-- Isomorphic finite simple graphs have equal distance characteristic polynomials. -/
theorem Iso.distCharpoly_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (R : Type*) [CommRing R] : G.distCharpoly R = H.distCharpoly R := by
  classical rw [distCharpoly_eq_charpoly, distCharpoly_eq_charpoly, ← e.reindex_distanceMatrix R,
    Matrix.charpoly_reindex]

/-- The distance characteristic polynomial of a finite simple graph is monic. -/
theorem monic_distCharpoly [Fintype V] (G : SimpleGraph V) (R : Type*) [CommRing R] :
    (G.distCharpoly R).Monic := by
  classical rw [distCharpoly_eq_charpoly]; exact Matrix.charpoly_monic _

/-- Over a nontrivial commutative ring, `G.distCharpoly R` has degree `Fintype.card V`. -/
@[simp] theorem natDegree_distCharpoly [Fintype V] (G : SimpleGraph V) (R : Type*) [CommRing R]
    [Nontrivial R] : (G.distCharpoly R).natDegree = Fintype.card V := by
  classical rw [distCharpoly_eq_charpoly]; exact Matrix.charpoly_natDegree_eq_dim _

/-- The real distance characteristic polynomial `G.distCharpoly ℝ` splits into linear factors over
`ℝ`. -/
theorem splits_distCharpoly_real [Fintype V] (G : SimpleGraph V) :
    (G.distCharpoly ℝ).Splits := by
  classical rw [distCharpoly_eq_charpoly]; exact (G.isHermitian_distanceMatrix ℝ).splits_charpoly

/-- Because `G.distanceMatrix R` has zero diagonal, the `(Fintype.card V - 1)`-st coefficient of
`G.distCharpoly R` vanishes whenever `1 ≤ Fintype.card V`. -/
theorem coeff_distCharpoly_card_sub_one [Fintype V] (G : SimpleGraph V) (R : Type*) [CommRing R]
    (hV : 1 ≤ Fintype.card V) : (G.distCharpoly R).coeff (Fintype.card V - 1) = 0 := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp hV
  rw [distCharpoly_eq_charpoly]
  have htr : (G.distanceMatrix R).trace = 0 := by simp [Matrix.trace]
  have hcoeff := Matrix.trace_eq_neg_charpoly_coeff (G.distanceMatrix R)
  rw [htr] at hcoeff; exact neg_eq_zero.mp hcoeff.symm

/-- The constant coefficient of `G.distCharpoly R` equals `(-1) ^ Fintype.card V * G.distDet R`. -/
theorem coeff_distCharpoly_zero [Fintype V] (G : SimpleGraph V) (R : Type*) [CommRing R] :
    (G.distCharpoly R).coeff 0 = (-1 : R) ^ Fintype.card V * G.distDet R := by
  classical rw [distCharpoly_eq_charpoly, distDet_eq_det, Matrix.det_eq_sign_charpoly_coeff,
    ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

/-- The `k`-th *distance determinant coefficient* `c_k(G) = (-1)^{|V|} [X^k] p_{D(G)}(X)` of a
finite simple graph `G` over `ℝ`. -/
noncomputable def distDetCoeff (G : SimpleGraph V) [Fintype V] (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ Fintype.card V * (G.distCharpoly ℝ).coeff k

theorem distDetCoeff_def [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.distDetCoeff k = (-1 : ℝ) ^ Fintype.card V * (G.distCharpoly ℝ).coeff k := by rfl

/-- `G.distDetCoeff k` agrees with the `X^k`-coefficient of `det(D(G) - X I)` in `ℝ[X]`. -/
theorem distDetCoeff_eq_coeff_det_sub_X [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ) :
    G.distDetCoeff k =
      ((G.distanceMatrix ℝ).map (Polynomial.C : ℝ →+* ℝ[X]) -
        (Polynomial.X : ℝ[X]) • (1 : Matrix V V ℝ[X])).det.coeff k := by
  rw [distDetCoeff_def, distCharpoly_eq_charpoly, Matrix.charpoly, Matrix.charmatrix,
    RingHom.mapMatrix_apply]
  have hNeg : (G.distanceMatrix ℝ).map (Polynomial.C : ℝ →+* ℝ[X]) -
      (Polynomial.X : ℝ[X]) • (1 : Matrix V V ℝ[X]) =
      -(Matrix.scalar V (Polynomial.X : ℝ[X]) -
        (G.distanceMatrix ℝ).map (Polynomial.C : ℝ →+* ℝ[X])) := by
    ext u v; by_cases huv : u = v <;> simp [Matrix.scalar_apply, huv]
  have hPow : (-1 : ℝ[X]) ^ Fintype.card V = Polynomial.C ((-1 : ℝ) ^ Fintype.card V) := by simp
  rw [hNeg, Matrix.det_neg, hPow, Polynomial.coeff_C_mul]

/-- The `k`-th *signed distance characteristic coefficient* `(-1)^{|V| - 1} c_k(G)` of a finite
simple graph `G` over `ℝ`. -/
noncomputable def signedDistCoeff (G : SimpleGraph V) [Fintype V] (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ (Fintype.card V - 1) * G.distDetCoeff k

theorem signedDistCoeff_def [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.signedDistCoeff k = (-1 : ℝ) ^ (Fintype.card V - 1) * G.distDetCoeff k := by rfl

/-- When `1 ≤ Fintype.card V`, `G.signedDistCoeff k` equals `-(G.distCharpoly ℝ).coeff k`. -/
theorem signedDistCoeff_eq_neg_coeff [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (hV : 1 ≤ Fintype.card V) : G.signedDistCoeff k = -(G.distCharpoly ℝ).coeff k := by
  rw [signedDistCoeff_def, distDetCoeff_def, ← mul_assoc]
  have hpow : (-1 : ℝ) ^ (Fintype.card V - 1) * (-1 : ℝ) ^ Fintype.card V = -1 := by
    have hexp : Fintype.card V - 1 + Fintype.card V = 2 * (Fintype.card V - 1) + 1 := by omega
    rw [← pow_add, hexp, pow_add, pow_mul]; norm_num
  rw [hpow, neg_one_mul]

/-- At `k = 0`, `G.signedDistCoeff 0 = (-1) ^ (Fintype.card V - 1) * G.distDet ℝ`. -/
theorem signedDistCoeff_zero_eq [Fintype V] (G : SimpleGraph V) :
    G.signedDistCoeff 0 = (-1 : ℝ) ^ (Fintype.card V - 1) * G.distDet ℝ := by
  rw [signedDistCoeff_def, distDetCoeff_def, coeff_distCharpoly_zero]
  have hsq : (-1 : ℝ) ^ Fintype.card V * (-1 : ℝ) ^ Fintype.card V = 1 := by
    rw [← mul_pow]; norm_num
  linear_combination ((-1 : ℝ) ^ (Fintype.card V - 1) * G.distDet ℝ) * hsq

/-- When `1 ≤ Fintype.card V`, `G.signedDistCoeff (Fintype.card V - 1) = 0`. -/
theorem signedDistCoeff_card_sub_one [Fintype V] (G : SimpleGraph V) (hV : 1 ≤ Fintype.card V) :
    G.signedDistCoeff (Fintype.card V - 1) = 0 := by
  rw [G.signedDistCoeff_eq_neg_coeff _ hV, G.coeff_distCharpoly_card_sub_one ℝ hV, neg_zero]

/-- When `1 ≤ Fintype.card V`, `G.signedDistCoeff (Fintype.card V) = -1`. -/
theorem signedDistCoeff_card [Fintype V] (G : SimpleGraph V) (hV : 1 ≤ Fintype.card V) :
    G.signedDistCoeff (Fintype.card V) = -1 := by
  rw [G.signedDistCoeff_eq_neg_coeff _ hV, ← G.natDegree_distCharpoly ℝ,
    (G.monic_distCharpoly ℝ).coeff_natDegree]

/-- Isomorphic finite simple graphs have equal distance determinant coefficients. -/
theorem Iso.distDetCoeff_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) : G.distDetCoeff k = H.distDetCoeff k := by
  rw [distDetCoeff_def, distDetCoeff_def, Fintype.card_congr e.toEquiv, e.distCharpoly_eq ℝ]

/-- Isomorphic finite simple graphs have equal signed distance characteristic coefficients. -/
theorem Iso.signedDistCoeff_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) : G.signedDistCoeff k = H.signedDistCoeff k := by
  rw [signedDistCoeff_def, signedDistCoeff_def, Fintype.card_congr e.toEquiv, e.distDetCoeff_eq k]

/-- The sequence of the lower `Fintype.card V - 1` signed distance characteristic coefficients of a
finite simple graph `G`, indexed by `Fin (Fintype.card V - 1)`. -/
noncomputable def signedDistCoeffSeq (G : SimpleGraph V) [Fintype V] :
    Fin (Fintype.card V - 1) → ℝ := fun k ↦ G.signedDistCoeff k.1

theorem signedDistCoeffSeq_def [Fintype V] (G : SimpleGraph V) :
    G.signedDistCoeffSeq = fun k : Fin (Fintype.card V - 1) ↦ G.signedDistCoeff k.1 := by rfl

@[simp, grind =] theorem signedDistCoeffSeq_apply [Fintype V] (G : SimpleGraph V)
    (k : Fin (Fintype.card V - 1)) : G.signedDistCoeffSeq k = G.signedDistCoeff k.1 := by rfl

/-- Graph isomorphisms preserve `signedDistCoeffSeq` up to the canonical index cast induced by
`Fintype.card_congr`. -/
theorem Iso.signedDistCoeffSeq_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : Fin (Fintype.card V - 1)) :
    G.signedDistCoeffSeq k =
      H.signedDistCoeffSeq (k.cast (congrArg (· - 1) (Fintype.card_congr e.toEquiv))) := by
  simpa only [signedDistCoeffSeq_apply, Fin.val_cast] using e.signedDistCoeff_eq k.1

end DistanceInvariants

section CofactorSumWitness

/-- Concrete evaluation on the two-vertex complete graph `⊤ : SimpleGraph (Fin 2)` (`K_2`):
`distDet ℝ = -1`, `distCofactorSum ℝ = -2`, and `signedDistCoeff 0 = 1`. -/
theorem distDet_and_cofactorSum_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).distDet ℝ = -1 ∧
      (⊤ : SimpleGraph (Fin 2)).distCofactorSum ℝ = -2 ∧
      (⊤ : SimpleGraph (Fin 2)).signedDistCoeff 0 = 1 := by
  have hd01 : (⊤ : SimpleGraph (Fin 2)).dist 0 1 = 1 :=
    dist_eq_one_iff_adj.mpr (by decide)
  have hd10 : (⊤ : SimpleGraph (Fin 2)).dist 1 0 = 1 :=
    dist_eq_one_iff_adj.mpr (by decide)
  have hdet : (⊤ : SimpleGraph (Fin 2)).distDet ℝ = -1 := by
    rw [distDet_eq_det, Matrix.det_fin_two]
    simp [distanceMatrix_apply, hd01, hd10]
  have hcof : (⊤ : SimpleGraph (Fin 2)).distCofactorSum ℝ = -2 := by
    rw [distCofactorSum_eq_cofactorSum]
    have h1 := Matrix.det_add_ones ((⊤ : SimpleGraph (Fin 2)).distanceMatrix ℝ)
    rw [← distDet_eq_det, hdet, Matrix.det_fin_two] at h1
    simp [distanceMatrix_apply, hd01, hd10] at h1
    linarith
  refine ⟨hdet, hcof, ?_⟩
  rw [signedDistCoeff_zero_eq, hdet, Fintype.card_fin]
  norm_num

end CofactorSumWitness

end SimpleGraph
