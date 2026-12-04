module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Parry–Sullivan Determinant and Bowen–Franks Group

This file defines the Parry–Sullivan determinant $\mathrm{PS}(A) = \det(I - A)$ and the
Bowen–Franks group $\mathrm{BF}(A) = \mathbb{Z}^I / (I - A)\mathbb{Z}^I$ of a finite integer matrix
$A$, together with Parry–Sullivan edge subdivision $A \mapsto A'$, and proves their invariance under
elementary strong shift equivalence ($RS \leftrightarrow SR$) and edge subdivision.

## Main declarations

* `Matrix.parrySullivanDet`: the Parry–Sullivan determinant $\det(1 - A)$ of an integer matrix.
* `Matrix.BowenFranks`: the Bowen–Franks abelian cokernel $(I \to \mathbb{Z}) \mathbin{/}
  \mathrm{range}(1 - A)$.
* `Matrix.bowenFranksMk`: the canonical quotient homomorphism $(I \to \mathbb{Z}) \to+
  \mathrm{BowenFranks}\,A$.
* `Matrix.edgeSubdivision`: the Parry–Sullivan edge subdivision of $A \in M_n(\mathbb{Z})$ at entry
  $(i_0, j_0)$.
* `Matrix.parrySullivanDet_mul_comm`: invariance $\mathrm{PS}(RS) = \mathrm{PS}(SR)$ under
  elementary strong shift equivalence.
* `Matrix.bowenFranksMulCommEquiv`: explicit group isomorphism $\mathrm{BF}(RS) \simeq+
  \mathrm{BF}(SR)$ induced by $v \mapsto Sv$ and $w \mapsto Rw$.
* `Matrix.parrySullivanDet_edgeSubdivision`: invariance $\mathrm{PS}(A') = \mathrm{PS}(A)$ under
  Parry–Sullivan edge subdivision.
* `Matrix.bowenFranksEdgeSubdivisionEquiv`: explicit group isomorphism $\mathrm{BF}(A') \simeq+
  \mathrm{BF}(A)$ under Parry–Sullivan edge subdivision.
-/

public section

namespace Matrix

section General

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- The Parry–Sullivan determinant $\mathrm{PS}(A) = \det(1 - A)$ of a square integer matrix $A$
indexed by a finite type $I$. -/
def parrySullivanDet (A : Matrix I I ℤ) : ℤ :=
  (1 - A).det

/-- Definitional unfolding of `Matrix.parrySullivanDet`. -/
theorem parrySullivanDet_def (A : Matrix I I ℤ) :
    parrySullivanDet A = (1 - A).det := by
  rfl

/-- The Parry–Sullivan determinant of the zero matrix is `1`. -/
@[simp, grind =]
theorem parrySullivanDet_zero :
    parrySullivanDet (0 : Matrix I I ℤ) = 1 := by
  simp [parrySullivanDet]

/-- Reindexing rows and columns by the same equivalence preserves the Parry–Sullivan determinant. -/
theorem parrySullivanDet_reindex (e : I ≃ J) (A : Matrix I I ℤ) :
    parrySullivanDet (A.reindex e e) = parrySullivanDet A := by
  have hsub : (1 : Matrix J J ℤ) - A.reindex e e = (1 - A).reindex e e := by
    ext i j
    rw [Matrix.sub_apply, reindex_apply, submatrix_apply, reindex_apply, submatrix_apply,
      Matrix.sub_apply, Matrix.one_apply, Matrix.one_apply]
    simp only [e.symm.injective.eq_iff]
  rw [parrySullivanDet, hsub, det_reindex_self, parrySullivanDet]

/-- The Bowen–Franks group $\mathrm{BF}(A) = \mathbb{Z}^I / (1 - A)\mathbb{Z}^I$ of a square
integer matrix $A$ indexed by a finite type $I$. -/
abbrev BowenFranks (A : Matrix I I ℤ) : Type _ :=
  (I → ℤ) ⧸ LinearMap.range (Matrix.mulVecLin (1 - A))

/-- The canonical additive quotient projection $(I \to \mathbb{Z}) \to+ \mathrm{BowenFranks}\,A$. -/
def bowenFranksMk (A : Matrix I I ℤ) : (I → ℤ) →+ BowenFranks A where
  toFun := Submodule.Quotient.mk
  map_zero' := Submodule.Quotient.mk_zero _
  map_add' _ _ := Submodule.Quotient.mk_add _

/-- Definitional unfolding of `Matrix.bowenFranksMk` as `Submodule.Quotient.mk`. -/
theorem bowenFranksMk_def (A : Matrix I I ℤ) (v : I → ℤ) :
    bowenFranksMk A v = Submodule.Quotient.mk v := by
  rfl

/-- The canonical projection `bowenFranksMk A` onto `BowenFranks A` is surjective. -/
theorem bowenFranksMk_surjective (A : Matrix I I ℤ) :
    Function.Surjective (bowenFranksMk A) :=
  Submodule.Quotient.mk_surjective _

/-- A vector `v : I → ℤ` vanishes in `Matrix.BowenFranks A` if and only if it lies in the column
space `(1 - A).mulVec`. -/
@[simp, grind =]
theorem bowenFranksMk_eq_zero_iff {A : Matrix I I ℤ} {v : I → ℤ} :
    bowenFranksMk A v = 0 ↔ ∃ u : I → ℤ, (1 - A).mulVec u = v := by
  change Submodule.Quotient.mk v = (0 : BowenFranks A) ↔ _
  rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
  simp only [mulVecLin_apply]

/-- Two vectors have the same class in `Matrix.BowenFranks A` if and only if their difference lies
in the column space `(1 - A).mulVec`. -/
theorem bowenFranksMk_eq_iff {A : Matrix I I ℤ} {v w : I → ℤ} :
    bowenFranksMk A v = bowenFranksMk A w ↔ ∃ u : I → ℤ, (1 - A).mulVec u = v - w := by
  rw [← sub_eq_zero, ← map_sub, bowenFranksMk_eq_zero_iff]

/-- Invariance of the Parry–Sullivan determinant under elementary strong shift equivalence:
for rectangular integer matrices $R \in M_{I \times J}(\mathbb{Z})$ and
$S \in M_{J \times I}(\mathbb{Z})$, $\mathrm{PS}(RS) = \mathrm{PS}(SR)$. -/
theorem parrySullivanDet_mul_comm (R : Matrix I J ℤ) (S : Matrix J I ℤ) :
    parrySullivanDet (R * S) = parrySullivanDet (S * R) := by
  have hblk :
      fromBlocks (1 : Matrix I I ℤ) R 0 (1 : Matrix J J ℤ) *
        fromBlocks (1 - R * S) 0 S (1 : Matrix J J ℤ) =
      fromBlocks (1 : Matrix I I ℤ) 0 S (1 : Matrix J J ℤ) *
        fromBlocks (1 : Matrix I I ℤ) R 0 (1 - S * R) := by
    simp [fromBlocks_multiply, mul_sub]
  have hdet := congrArg det hblk
  rw [det_mul, det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂,
    det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁] at hdet
  simpa [parrySullivanDet] using hdet

/-- Explicit additive group isomorphism $\mathrm{BF}(RS) \simeq+ \mathrm{BF}(SR)$ induced by left
multiplication $v \mapsto Sv$ with inverse induced by $w \mapsto Rw$. -/
def bowenFranksMulCommEquiv (R : Matrix I J ℤ) (S : Matrix J I ℤ) :
    BowenFranks (R * S) ≃+ BowenFranks (S * R) where
  toFun := Quotient.lift (fun v ↦ bowenFranksMk (S * R) (S.mulVec v)) (by
    intro v₁ v₂ h
    have hq : bowenFranksMk (R * S) v₁ = bowenFranksMk (R * S) v₂ := Quotient.sound h
    obtain ⟨u, hu⟩ := bowenFranksMk_eq_iff.mp hq
    rw [bowenFranksMk_eq_iff]
    refine ⟨S.mulVec u, ?_⟩
    rw [← mulVec_sub, ← hu, sub_mulVec, one_mulVec, sub_mulVec, one_mulVec,
      mulVec_sub, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc])
  invFun := Quotient.lift (fun w ↦ bowenFranksMk (R * S) (R.mulVec w)) (by
    intro w₁ w₂ h
    have hq : bowenFranksMk (S * R) w₁ = bowenFranksMk (S * R) w₂ := Quotient.sound h
    obtain ⟨u, hu⟩ := bowenFranksMk_eq_iff.mp hq
    rw [bowenFranksMk_eq_iff]
    refine ⟨R.mulVec u, ?_⟩
    rw [← mulVec_sub, ← hu, sub_mulVec, one_mulVec, sub_mulVec, one_mulVec,
      mulVec_sub, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc])
  left_inv z := by
    induction z using Quotient.inductionOn with | h v =>
    change bowenFranksMk (R * S) (R.mulVec (S.mulVec v)) = bowenFranksMk (R * S) v
    rw [bowenFranksMk_eq_iff]
    refine ⟨-v, ?_⟩
    rw [mulVec_neg, sub_mulVec, one_mulVec, mulVec_mulVec, neg_sub]
  right_inv z := by
    induction z using Quotient.inductionOn with | h w =>
    change bowenFranksMk (S * R) (S.mulVec (R.mulVec w)) = bowenFranksMk (S * R) w
    rw [bowenFranksMk_eq_iff]
    refine ⟨-w, ?_⟩
    rw [mulVec_neg, sub_mulVec, one_mulVec, mulVec_mulVec, neg_sub]
  map_add' z₁ z₂ := by
    induction z₁ using Quotient.inductionOn with | h v₁ =>
    induction z₂ using Quotient.inductionOn with | h v₂ =>
    change bowenFranksMk (S * R) (S.mulVec (v₁ + v₂)) =
      bowenFranksMk (S * R) (S.mulVec v₁) + bowenFranksMk (S * R) (S.mulVec v₂)
    rw [mulVec_add, map_add]

/-- Evaluation of `Matrix.bowenFranksMulCommEquiv R S` on quotient classes via left multiplication
by `S`. -/
@[simp, grind =]
theorem bowenFranksMulCommEquiv_apply (R : Matrix I J ℤ) (S : Matrix J I ℤ) (v : I → ℤ) :
    bowenFranksMulCommEquiv R S (bowenFranksMk (R * S) v) =
      bowenFranksMk (S * R) (S.mulVec v) := by
  rfl

/-- Evaluation of `(Matrix.bowenFranksMulCommEquiv R S).symm` on quotient classes via left
multiplication by `R`. -/
@[simp, grind =]
theorem bowenFranksMulCommEquiv_symm_apply (R : Matrix I J ℤ) (S : Matrix J I ℤ) (w : J → ℤ) :
    (bowenFranksMulCommEquiv R S).symm (bowenFranksMk (S * R) w) =
      bowenFranksMk (R * S) (R.mulVec w) := by
  rfl

/-- Non-vacuity witness on nontrivial `Fin 2`: the Parry–Sullivan determinant of a $2 \times 2$
integer matrix can be nontrivial ($\mathrm{PS}(2 I) = 1$, $\mathrm{PS}(3 I) = 4$). -/
theorem parrySullivanDet_two_smul_one_fin_two :
    parrySullivanDet ((2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)) = 1 ∧
      parrySullivanDet ((3 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)) = 4 := by
  constructor <;> decide

end General

section EdgeSubdivision

/-- The Parry–Sullivan edge subdivision $A' \in M_{n+1}(\mathbb{Z})$ of $A \in M_n(\mathbb{Z})$ at
$(i_0, j_0)$: $A'_{i_0, j_0} = A_{i_0, j_0} - 1$, $A'_{i_0, n} = 1$, $A'_{n, j_0} = 1$,
$A'_{i, j} = A_{i, j}$ for $(i, j) \ne (i_0, j_0)$ in $\mathrm{Fin}\,n$, and $0$ in all remaining
entries involving the new vertex $\mathrm{Fin.last}\,n$. -/
def edgeSubdivision {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (i₀ j₀ : Fin n) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  Matrix.of fun r c ↦
    Fin.lastCases
      (Fin.lastCases 0 (fun j ↦ if j = j₀ then 1 else 0) c)
      (fun i ↦ Fin.lastCases (if i = i₀ then 1 else 0)
        (fun j ↦ if i = i₀ ∧ j = j₀ then A i₀ j₀ - 1 else A i j) c)
      r

/-- Definitional unfolding of `Matrix.edgeSubdivision`. -/
theorem edgeSubdivision_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (i₀ j₀ : Fin n) :
    edgeSubdivision A i₀ j₀ =
      Matrix.of fun r c ↦
        Fin.lastCases
          (Fin.lastCases 0 (fun j ↦ if j = j₀ then 1 else 0) c)
          (fun i ↦ Fin.lastCases (if i = i₀ then 1 else 0)
            (fun j ↦ if i = i₀ ∧ j = j₀ then A i₀ j₀ - 1 else A i j) c)
          r := by
  rfl

/-- Top-left block entries of `Matrix.edgeSubdivision A i₀ j₀` on original indices `Fin n`. -/
@[simp, grind =]
theorem edgeSubdivision_castSucc_castSucc {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (i₀ j₀ i j : Fin n) :
    edgeSubdivision A i₀ j₀ i.castSucc j.castSucc =
      if i = i₀ ∧ j = j₀ then A i₀ j₀ - 1 else A i j := by
  simp [edgeSubdivision]

/-- Last-column entries of `Matrix.edgeSubdivision A i₀ j₀` on original rows `Fin n`. -/
@[simp, grind =]
theorem edgeSubdivision_castSucc_last {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (i₀ j₀ i : Fin n) :
    edgeSubdivision A i₀ j₀ i.castSucc (Fin.last n) = if i = i₀ then 1 else 0 := by
  simp [edgeSubdivision]

/-- Last-row entries of `Matrix.edgeSubdivision A i₀ j₀` on original columns `Fin n`. -/
@[simp, grind =]
theorem edgeSubdivision_last_castSucc {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (i₀ j₀ j : Fin n) :
    edgeSubdivision A i₀ j₀ (Fin.last n) j.castSucc = if j = j₀ then 1 else 0 := by
  simp [edgeSubdivision]

/-- The bottom-right corner entry `(Fin.last n, Fin.last n)` of `Matrix.edgeSubdivision A i₀ j₀`
is `0`. -/
@[simp, grind =]
theorem edgeSubdivision_last_last {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (i₀ j₀ : Fin n) :
    edgeSubdivision A i₀ j₀ (Fin.last n) (Fin.last n) = 0 := by
  simp [edgeSubdivision]

private def finSuccEquivSumUnit (n : ℕ) : Fin (n + 1) ≃ Fin n ⊕ Unit where
  toFun := Fin.lastCases (Sum.inr ()) Sum.inl
  invFun := Sum.elim Fin.castSucc (fun _ ↦ Fin.last n)
  left_inv i := by cases i using Fin.lastCases <;> simp
  right_inv x := by rcases x with i | ⟨⟩ <;> simp

private lemma reindex_one_sub_edgeSubdivision {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (i₀ j₀ : Fin n) :
    (1 - edgeSubdivision A i₀ j₀).reindex (finSuccEquivSumUnit n) (finSuccEquivSumUnit n) =
      fromBlocks (1 : Matrix (Fin n) (Fin n) ℤ) (-single i₀ () (1 : ℤ)) 0 (1 : Matrix Unit Unit ℤ) *
        fromBlocks (1 - A) 0 0 (1 : Matrix Unit Unit ℤ) *
        fromBlocks (1 : Matrix (Fin n) (Fin n) ℤ) 0 (-single () j₀ (1 : ℤ))
          (1 : Matrix Unit Unit ℤ) := by
  rw [fromBlocks_multiply, fromBlocks_multiply]
  ext r c
  rcases r with i | ⟨⟩ <;> rcases c with j | ⟨⟩
  · have hprod : (-single i₀ () (1 : ℤ) * (1 : Matrix Unit Unit ℤ) * -single () j₀ (1 : ℤ)) i j =
        if i = i₀ ∧ j = j₀ then 1 else 0 := by
      simp [single_apply, eq_comm]
    simp only [reindex_apply, submatrix_apply, finSuccEquivSumUnit, Equiv.coe_fn_symm_mk,
      Sum.elim_inl, fromBlocks_apply₁₁, one_mul, mul_one, Matrix.mul_zero, add_zero, zero_add]
    rw [Matrix.sub_apply, Matrix.one_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.one_apply, edgeSubdivision_castSucc_castSucc, hprod]
    simp only [Fin.castSucc_inj]
    by_cases h : i = i₀ ∧ j = j₀
    · simp [h]; ring
    · simp [h]
  · simp [finSuccEquivSumUnit, edgeSubdivision, single, Fin.castSucc_ne_last, eq_comm]
  · simp [finSuccEquivSumUnit, edgeSubdivision, single, Ne.symm (Fin.castSucc_ne_last _), eq_comm]
  · simp [finSuccEquivSumUnit, edgeSubdivision, single]

/-- Invariance of the Parry–Sullivan determinant under Parry–Sullivan edge subdivision:
$\mathrm{PS}(A') = \mathrm{PS}(A)$. -/
theorem parrySullivanDet_edgeSubdivision {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (i₀ j₀ : Fin n) :
    parrySullivanDet (edgeSubdivision A i₀ j₀) = parrySullivanDet A := by
  have h := congrArg det (reindex_one_sub_edgeSubdivision A i₀ j₀)
  rw [det_reindex_self, det_mul, det_mul, det_fromBlocks_zero₂₁,
    det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂] at h
  simpa [parrySullivanDet] using h

private lemma edgeSubdivision_fwd_rel {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (i₀ j₀ : Fin n) {u : Fin (n + 1) → ℤ} :
    ∃ x : Fin n → ℤ,
      (1 - A).mulVec x = fun i ↦
        (1 - edgeSubdivision A i₀ j₀).mulVec u i.castSucc +
          if i = i₀ then (1 - edgeSubdivision A i₀ j₀).mulVec u (Fin.last n) else 0 := by
  refine ⟨fun j ↦ u j.castSucc, ?_⟩
  ext i
  have h1 : (1 - A).mulVec (fun j ↦ u j.castSucc) i =
      u i.castSucc - ∑ x : Fin n, A i x * u x.castSucc := by
    rw [sub_mulVec, one_mulVec, Pi.sub_apply]
    rfl
  have h3 : (1 - edgeSubdivision A i₀ j₀).mulVec u i.castSucc =
      u i.castSucc - ∑ x : Fin n, A i x * u x.castSucc +
        (if i = i₀ then u j₀.castSucc else 0) -
        (if i = i₀ then u (Fin.last n) else 0) := by
    rw [sub_mulVec, one_mulVec, Pi.sub_apply, mulVec, dotProduct, Fin.sum_univ_castSucc]
    simp only [edgeSubdivision_castSucc_castSucc, edgeSubdivision_castSucc_last]
    have hterm : ∀ x : Fin n,
        (if i = i₀ ∧ x = j₀ then A i₀ j₀ - 1 else A i x) * u x.castSucc =
        A i x * u x.castSucc - if i = i₀ ∧ x = j₀ then u x.castSucc else 0 := by
      intro x
      by_cases h : i = i₀ ∧ x = j₀
      · rcases h with ⟨rfl, rfl⟩; simp; ring
      · simp [h]
    simp_rw [hterm, Finset.sum_sub_distrib]
    by_cases hi : i = i₀
    · subst hi; simp; ring
    · simp [hi]
  have h4 : (1 - edgeSubdivision A i₀ j₀).mulVec u (Fin.last n) =
      u (Fin.last n) - u j₀.castSucc := by
    rw [sub_mulVec, one_mulVec, Pi.sub_apply, mulVec, dotProduct, Fin.sum_univ_castSucc]
    simp
  rw [h1, h3, h4]
  by_cases hi : i = i₀ <;> simp [hi]

private lemma edgeSubdivision_bwd_rel {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (i₀ j₀ : Fin n) {u : Fin n → ℤ} :
    ∃ y : Fin (n + 1) → ℤ,
      (1 - edgeSubdivision A i₀ j₀).mulVec y = Fin.lastCases 0 (fun i ↦ (1 - A).mulVec u i) := by
  refine ⟨Fin.lastCases (u j₀) (fun j ↦ u j), ?_⟩
  ext r
  cases r using Fin.lastCases
  · rw [Fin.lastCases_last, sub_mulVec, one_mulVec, Pi.sub_apply, Fin.lastCases_last,
      mulVec, dotProduct, Fin.sum_univ_castSucc]
    simp
  · rename_i i
    rw [Fin.lastCases_castSucc, sub_mulVec, one_mulVec, Pi.sub_apply, Fin.lastCases_castSucc,
      sub_mulVec, one_mulVec, Pi.sub_apply, mulVec, dotProduct, Fin.sum_univ_castSucc,
      mulVec, dotProduct]
    simp only [edgeSubdivision_castSucc_castSucc, edgeSubdivision_castSucc_last,
      Fin.lastCases_castSucc, Fin.lastCases_last]
    have hterm : ∀ x : Fin n,
        (if i = i₀ ∧ x = j₀ then A i₀ j₀ - 1 else A i x) * u x =
        A i x * u x - if i = i₀ ∧ x = j₀ then u x else 0 := by
      intro x
      by_cases h : i = i₀ ∧ x = j₀
      · rcases h with ⟨rfl, rfl⟩; simp; ring
      · simp [h]
    simp_rw [hterm, Finset.sum_sub_distrib]
    by_cases hi : i = i₀
    · subst hi; simp
    · simp [hi]

/-- Explicit additive group isomorphism $\mathrm{BF}(A') \simeq+ \mathrm{BF}(A)$ under
Parry–Sullivan edge subdivision, induced on representatives by
$w \mapsto (i \mapsto w_i + \delta_{i, i_0} w_n)$ with inverse induced by extending $v \in
\mathbb{Z}^n$ by $0$ at the new coordinate $\mathrm{Fin.last}\,n$. -/
def bowenFranksEdgeSubdivisionEquiv {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (i₀ j₀ : Fin n) :
    BowenFranks (edgeSubdivision A i₀ j₀) ≃+ BowenFranks A where
  toFun := Quotient.lift
    (fun w ↦ bowenFranksMk A (fun i ↦ w i.castSucc + if i = i₀ then w (Fin.last n) else 0))
    (by
      intro w₁ w₂ h
      have hq : bowenFranksMk (edgeSubdivision A i₀ j₀) w₁ =
          bowenFranksMk (edgeSubdivision A i₀ j₀) w₂ := Quotient.sound h
      obtain ⟨u, hu⟩ := bowenFranksMk_eq_iff.mp hq
      rw [bowenFranksMk_eq_iff]
      obtain ⟨x, hx⟩ := edgeSubdivision_fwd_rel A i₀ j₀ (u := u)
      refine ⟨x, hx.trans ?_⟩
      ext i
      have hi := congrFun hu i.castSucc
      have hlast := congrFun hu (Fin.last n)
      simp only [Pi.sub_apply] at hi hlast ⊢
      rw [hi, hlast]
      split_ifs <;> ring)
  invFun := Quotient.lift
    (fun v ↦ bowenFranksMk (edgeSubdivision A i₀ j₀) (Fin.lastCases 0 v))
    (by
      intro v₁ v₂ h
      have hq : bowenFranksMk A v₁ = bowenFranksMk A v₂ := Quotient.sound h
      obtain ⟨u, hu⟩ := bowenFranksMk_eq_iff.mp hq
      rw [bowenFranksMk_eq_iff]
      obtain ⟨y, hy⟩ := edgeSubdivision_bwd_rel A i₀ j₀ (u := u)
      refine ⟨y, hy.trans ?_⟩
      ext r
      cases r using Fin.lastCases
      · simp
      · rename_i i
        simpa using congrFun hu i)
  left_inv z := by
    induction z using Quotient.inductionOn with | h w =>
    change bowenFranksMk (edgeSubdivision A i₀ j₀) _ = bowenFranksMk (edgeSubdivision A i₀ j₀) w
    rw [bowenFranksMk_eq_iff]
    refine ⟨Fin.lastCases (-w (Fin.last n)) (fun _ ↦ 0), ?_⟩
    ext r
    cases r using Fin.lastCases
    · simp [mulVec, dotProduct, Fin.sum_univ_castSucc]
    · rename_i i
      simp [mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.castSucc_ne_last]
  right_inv z := by
    induction z using Quotient.inductionOn with | h v =>
    change bowenFranksMk A _ = bowenFranksMk A v
    congr 1
    ext i
    simp
  map_add' z₁ z₂ := by
    induction z₁ using Quotient.inductionOn with | h w₁ =>
    induction z₂ using Quotient.inductionOn with | h w₂ =>
    change bowenFranksMk A _ = bowenFranksMk A _ + bowenFranksMk A _
    rw [← map_add]
    congr 1
    ext i
    simp only [Pi.add_apply]
    split_ifs <;> ring

/-- Evaluation of `Matrix.bowenFranksEdgeSubdivisionEquiv A i₀ j₀` on quotient classes. -/
@[simp, grind =]
theorem bowenFranksEdgeSubdivisionEquiv_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (i₀ j₀ : Fin n) (w : Fin (n + 1) → ℤ) :
    bowenFranksEdgeSubdivisionEquiv A i₀ j₀ (bowenFranksMk (edgeSubdivision A i₀ j₀) w) =
      bowenFranksMk A (fun i ↦ w i.castSucc + if i = i₀ then w (Fin.last n) else 0) := by
  rfl

/-- Evaluation of `(Matrix.bowenFranksEdgeSubdivisionEquiv A i₀ j₀).symm` on quotient classes. -/
@[simp, grind =]
theorem bowenFranksEdgeSubdivisionEquiv_symm_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (i₀ j₀ : Fin n) (v : Fin n → ℤ) :
    (bowenFranksEdgeSubdivisionEquiv A i₀ j₀).symm (bowenFranksMk A v) =
      bowenFranksMk (edgeSubdivision A i₀ j₀) (Fin.lastCases 0 v) := by
  rfl

end EdgeSubdivision

end Matrix
