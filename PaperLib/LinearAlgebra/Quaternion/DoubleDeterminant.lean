module

public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import PaperLib.LinearAlgebra.Quaternion.ChenDeterminant

import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import PaperLib.LinearAlgebra.Quaternion.HermitianChenDet
import PaperLib.LinearAlgebra.Quaternion.RealEmbedding

/-!
# Chen's Double Determinant, Cofactors, and Inverse Formula over $\mathbb{H}$

Following L. Chen (*Sci. China Ser. A* 34 (1991), 528–540), the *double determinant* of a square
quaternionic matrix $A \in M_\alpha(\mathbb{H})$ is defined by
$\mathrm{ddet}\,A \coloneqq \mathrm{det}_p(A^* A)$. Since $A^* A$ is Hermitian,
$\mathrm{ddet}\,A$ is self-adjoint, real, central in $\mathbb{H}$, and invariant under arbitrary
bijective simultaneous reindexing and right column permutations.

By a Schur-complement induction on positive-definite Hermitian matrices, every invertible matrix
satisfies $\mathrm{Re}(\mathrm{ddet}\,A) > 0$. Defining Chen's row-replaced cofactors $w_{kj}$ and
adjugate $\mathrm{adj}_c(A)_{jk} = \overline{w_{kj}}$ on `Fin n`, column orthogonality yields
$\mathrm{adj}_c(A)\,A = (\mathrm{ddet}\,A)\,I_n$. Consequently, for any finite linearly ordered
index type $\alpha$, $A$ is invertible if and only if $\mathrm{ddet}\,A \neq 0$ (equivalently
$\mathrm{Re}(\mathrm{ddet}\,A) > 0$, or right $\mathbb{H}$-linear independence of the columns of
$A$), always $\mathrm{Re}(\mathrm{ddet}\,A) \ge 0$, and on `Fin n` the two-sided inverse satisfies
$A^{-1} = (\mathrm{Re}(\mathrm{ddet}\,A))^{-1}\mathrm{adj}_c(A)$, i.e.,
$\overline{(A^{-1})_{jk}} = (\mathrm{ddet}\,A)^{-1} w_{kj}$, all proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Matrix.quatDdet`: Chen's double determinant `(Aᴴ * A).chenDet`.
* `PaperLib.Matrix.chenCofactor`: Chen's row-replaced cofactor on `Fin n`.
* `PaperLib.Matrix.chenAdj`: Chen's quaternionic adjugate matrix on `Fin n`.

## Main results

* `PaperLib.Matrix.star_quatDdet`, `PaperLib.Matrix.quatDdet_eq_re`,
  `PaperLib.Matrix.commute_quatDdet`, `PaperLib.Matrix.quatDdet_ne_zero_iff_re_ne_zero`,
  `PaperLib.Matrix.quatDdet_submatrix_equiv`, `PaperLib.Matrix.quatDdet_submatrix_id_equiv`,
  `PaperLib.Matrix.quatDdet_isEmpty`, `PaperLib.Matrix.quatDdet_fin_zero`,
  `PaperLib.Matrix.quatDdet_unique`, `PaperLib.Matrix.quatDdet_fin_one`,
  `PaperLib.Matrix.quatDdet_one`, `PaperLib.Matrix.quatDdet_fin_two`:
  reality, centrality, reindexing/column-permutation invariance, and small-dimension formulas.
* `PaperLib.Matrix.IsHermitian.re_chenDet_pos`, `PaperLib.Matrix.re_quatDdet_pos_of_isUnit`:
  Schur-complement positivity on positive-definite Hermitian matrices and invertible matrices.
* `PaperLib.Matrix.chenCofactor_succ_eq_updateRow`, `PaperLib.Matrix.sum_star_mul_chenCofactor`,
  `PaperLib.Matrix.chenAdj_mul_self`: column-cofactor orthogonality and Chen's adjugate identity.
* `PaperLib.Matrix.isUnit_iff_quatDdet_ne_zero`, `PaperLib.Matrix.isUnit_iff_re_quatDdet_pos`,
  `PaperLib.Matrix.re_quatDdet_nonneg`,
  `PaperLib.Matrix.linearIndependent_col_iff_quatDdet_ne_zero`,
  `PaperLib.Matrix.ringInverse_eq_chenAdj`, `PaperLib.Matrix.ringInverse_apply_eq_chenCofactor`,
  `PaperLib.Matrix.star_ringInverse_apply_eq_chenCofactor`:
  invertibility criteria, right column linear independence, and Chen's inverse formula.

## References

* L. Chen, *Definition of determinant and Cramer solutions over the quaternion field*, Acta Math.
  Sin. (N.S.) **7** (1991), no. 2, 171–180, doi:10.1007/bf02633946.
* L. Chen, *Inverse matrix and properties of double determinant over quaternion field*, Sci. China
  Ser. A **34** (1991), no. 5, 528–540.
* H. Aslaksen, *Quaternionic determinants*, Math. Intelligencer **18** (1996), no. 3, 57–65,
  doi:10.1007/bf03024312.
* F. Zhang, *Quaternions and matrices of quaternions*, Linear Algebra Appl. **251** (1997),
  21–57, doi:10.1016/0024-3795(95)00543-9.
* L. Rodman, *Topics in Quaternion Linear Algebra*, Princeton University Press, Princeton, NJ,
  2014, doi:10.23943/princeton/9780691161853.001.0001, ISBN 978-0-691-16185-3.

## Tags

quaternion, double determinant, Chen determinant, adjugate, matrix inverse
-/

public section

open scoped Matrix Quaternion

namespace PaperLib.Matrix

/-! ### Double determinant and basic properties -/

section DoubleDeterminant

/-- Chen's double determinant of a square quaternionic matrix `A`, defined by
$\mathrm{ddet}\,A = \mathrm{det}_p(A^* A)$. -/
noncomputable def quatDdet {α : Type*} [Fintype α] [LinearOrder α]
    (A : Matrix α α ℍ[ℝ]) : ℍ[ℝ] :=
  (Aᴴ * A).chenDet

/-- Defining formula for `PaperLib.Matrix.quatDdet`. -/
theorem quatDdet_def {α : Type*} [Fintype α] [LinearOrder α] (A : Matrix α α ℍ[ℝ]) :
    quatDdet A = (Aᴴ * A).chenDet := by
  rfl

/-- `quatDdet A` is self-adjoint. -/
theorem star_quatDdet {α : Type*} [Fintype α] [LinearOrder α] (A : Matrix α α ℍ[ℝ]) :
    star (quatDdet A) = quatDdet A :=
  (Matrix.isHermitian_conjTranspose_mul_self A).star_chenDet

/-- `quatDdet A` equals its real part coerced to `ℍ[ℝ]`. -/
theorem quatDdet_eq_re {α : Type*} [Fintype α] [LinearOrder α] (A : Matrix α α ℍ[ℝ]) :
    quatDdet A = ((quatDdet A).re : ℍ[ℝ]) :=
  (Matrix.isHermitian_conjTranspose_mul_self A).chenDet_eq_re

/-- `quatDdet A` is central in `ℍ[ℝ]`. -/
theorem commute_quatDdet {α : Type*} [Fintype α] [LinearOrder α]
    (A : Matrix α α ℍ[ℝ]) (q : ℍ[ℝ]) :
    Commute (quatDdet A) q :=
  (Matrix.isHermitian_conjTranspose_mul_self A).commute_chenDet q

/-- `quatDdet A` is nonzero if and only if its real part is nonzero. -/
theorem quatDdet_ne_zero_iff_re_ne_zero {α : Type*} [Fintype α] [LinearOrder α]
    (A : Matrix α α ℍ[ℝ]) :
    quatDdet A ≠ 0 ↔ (quatDdet A).re ≠ 0 := by
  refine ⟨fun h hre ↦ h ?_, fun h h0 ↦ h ?_⟩
  · rw [quatDdet_eq_re, hre]; rfl
  · rw [h0]; rfl

/-- Simultaneous bijective reindexing preserves `PaperLib.Matrix.quatDdet`. -/
theorem quatDdet_submatrix_equiv {α β : Type*} [Fintype α] [LinearOrder α]
    [Fintype β] [LinearOrder β] (A : Matrix α α ℍ[ℝ]) (e : β ≃ α) :
    quatDdet (A.submatrix e e) = quatDdet A := by
  rw [quatDdet_def, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv Aᴴ A e e e,
    (Matrix.isHermitian_conjTranspose_mul_self A).chenDet_submatrix_equiv e, ← quatDdet_def]

/-- Permuting columns preserves `PaperLib.Matrix.quatDdet`. -/
theorem quatDdet_submatrix_id_equiv {α : Type*} [Fintype α] [LinearOrder α]
    (A : Matrix α α ℍ[ℝ]) (e : α ≃ α) :
    quatDdet (A.submatrix id e) = quatDdet A := by
  have hmul : Aᴴ.submatrix e id * A.submatrix id e = (Aᴴ * A).submatrix e e :=
    Matrix.submatrix_mul_equiv Aᴴ A e (Equiv.refl α) e
  rw [quatDdet_def, Matrix.conjTranspose_submatrix, hmul,
    (Matrix.isHermitian_conjTranspose_mul_self A).chenDet_submatrix_equiv e, ← quatDdet_def]

/-- On an empty index type, `PaperLib.Matrix.quatDdet` equals `1`. -/
theorem quatDdet_isEmpty {α : Type*} [Fintype α] [LinearOrder α] [IsEmpty α]
    (A : Matrix α α ℍ[ℝ]) : quatDdet A = 1 :=
  Matrix.chenDet_isEmpty (Aᴴ * A)

/-- On `Fin 0`, `PaperLib.Matrix.quatDdet` equals `1`. -/
@[simp]
theorem quatDdet_fin_zero (A : Matrix (Fin 0) (Fin 0) ℍ[ℝ]) : quatDdet A = 1 :=
  Matrix.chenDet_fin_zero (Aᴴ * A)

/-- On a `Unique` index type, `quatDdet A` equals `Quaternion.normSq (A default default)`. -/
theorem quatDdet_unique {α : Type*} [Fintype α] [LinearOrder α] [Unique α]
    (A : Matrix α α ℍ[ℝ]) :
    quatDdet A = ((Quaternion.normSq (A default default) : ℝ) : ℍ[ℝ]) := by
  rw [quatDdet_def, Matrix.chenDet_unique]
  simp [Matrix.mul_apply, Quaternion.star_mul_self]

/-- On a `1 × 1` matrix over `Fin 1`, `quatDdet (Matrix.of fun _ _ ↦ q)` equals
`Quaternion.normSq q`. -/
theorem quatDdet_fin_one (q : ℍ[ℝ]) :
    quatDdet (Matrix.of fun _ _ : Fin 1 ↦ q) = ((Quaternion.normSq q : ℝ) : ℍ[ℝ]) :=
  quatDdet_unique (Matrix.of fun _ _ : Fin 1 ↦ q)

/-- The identity matrix has double determinant `1`. -/
@[simp]
theorem quatDdet_one {α : Type*} [Fintype α] [LinearOrder α] [DecidableEq α] :
    quatDdet (1 : Matrix α α ℍ[ℝ]) = 1 := by
  rw [quatDdet_def, Matrix.conjTranspose_one, Matrix.mul_one]
  have h1 : (1 : Matrix α α ℍ[ℝ]) = (1 : Matrix α α ℝ).map (algebraMap ℝ ℍ[ℝ]) := by
    refine Matrix.ext fun i j ↦ ?_; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [h1, Matrix.map_chenDet, Matrix.chenDet_eq_det_of_commRing, Matrix.det_one, map_one]

/-- Explicit formula for `PaperLib.Matrix.quatDdet` on `2 × 2` matrices (`Fin 2`). -/
theorem quatDdet_fin_two (A : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    quatDdet A =
      (((Quaternion.normSq (A 0 0) + Quaternion.normSq (A 1 0)) *
          (Quaternion.normSq (A 0 1) + Quaternion.normSq (A 1 1)) -
        Quaternion.normSq (star (A 0 1) * A 0 0 + star (A 1 1) * A 1 0) : ℝ) : ℍ[ℝ]) := by
  rw [quatDdet_def, Matrix.chenDet_fin_two]
  have h00 : (Aᴴ * A) 0 0 =
      ((Quaternion.normSq (A 0 0) + Quaternion.normSq (A 1 0) : ℝ) : ℍ[ℝ]) := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, Quaternion.star_mul_self]
  have h11 : (Aᴴ * A) 1 1 =
      ((Quaternion.normSq (A 0 1) + Quaternion.normSq (A 1 1) : ℝ) : ℍ[ℝ]) := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, Quaternion.star_mul_self]
  have h01 : (Aᴴ * A) 0 1 = star ((Aᴴ * A) 1 0) := by
    simpa using ((Matrix.isHermitian_conjTranspose_mul_self A).apply 0 1).symm
  have h10 : (Aᴴ * A) 1 0 = star (A 0 1) * A 0 0 + star (A 1 1) * A 1 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [h00, h11, h01, h10, Quaternion.self_mul_star, ← Quaternion.coe_mul, ← Quaternion.coe_sub]
  congr 1; ring

end DoubleDeterminant

/-! ### Schur-complement positivity on positive-definite Hermitian matrices -/

section Positivity

private lemma re_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℍ[ℝ]) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re :=
  map_sum
    ({ toFun := QuaternionAlgebra.re, map_zero' := Quaternion.re_zero,
       map_add' := Quaternion.re_add } : ℍ[ℝ] →+ ℝ)
    f s

private lemma sum_star_mul_mul_eq_sum_star_mul_mulVec {α : Type*} [Fintype α]
    (M : Matrix α α ℍ[ℝ]) (x : α → ℍ[ℝ]) :
    ∑ i : α, ∑ j : α, star (x i) * M i j * x j = ∑ i : α, star (x i) * (M *ᵥ x) i :=
  Finset.sum_congr rfl fun i _ ↦ by
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

private lemma mul_eq_one_comm_quat {α : Type*} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℍ[ℝ]} (hAB : A * B = 1) : B * A = 1 := by
  apply Matrix.quatToReal_eq_one_iff.mp
  rw [Matrix.quatToReal_mul]
  refine (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp ?_
  rw [← Matrix.quatToReal_mul, hAB, Matrix.quatToReal_one]

private lemma isUnit_of_injective_mulVec {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℍ[ℝ]} (hinj : Function.Injective A.mulVec) : IsUnit A := by
  let L : (α → ℍ[ℝ]) →ₗ[ℝ] (α → ℍ[ℝ]) :=
    { toFun := A.mulVec, map_add' := A.mulVec_add
      map_smul' := fun r x ↦ by funext i; simp [Matrix.mulVec, dotProduct, Finset.smul_sum] }
  have hsurj : Function.Surjective L := LinearMap.injective_iff_surjective.mp hinj
  choose rcol hrcol using fun j : α ↦ hsurj (Pi.single j 1)
  let R : Matrix α α ℍ[ℝ] := Matrix.of fun i j ↦ rcol j i
  have hAR : A * R = 1 := Matrix.ext fun i j ↦ by
    simpa [L, Matrix.mul_apply, Matrix.mulVec, dotProduct, R, Matrix.one_apply,
      Pi.single_apply, eq_comm] using congrFun (hrcol j) i
  exact ⟨⟨A, R, hAR, mul_eq_one_comm_quat hAR⟩, rfl⟩

private lemma chenDet_updateRow_last_sub_sum {m : ℕ}
    (H : Matrix (Fin (m + 1)) (Fin (m + 1)) ℍ[ℝ])
    (hH₀ : (H.submatrix Fin.castSucc Fin.castSucc).IsHermitian)
    (v : Fin (m + 1) → ℍ[ℝ]) (c : Fin m → ℍ[ℝ]) :
    ∀ s : Finset (Fin m),
      (H.updateRow (Fin.last m) (v - ∑ r ∈ s, c r • H r.castSucc)).chenDet =
        (H.updateRow (Fin.last m) v).chenDet := by
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert r s hrs ih =>
    rw [Finset.sum_insert hrs]
    have hsplit : v - (c r • H r.castSucc + ∑ x ∈ s, c x • H x.castSucc) =
        (v - ∑ x ∈ s, c x • H x.castSucc) + (-c r) • H r.castSucc := by
      funext j; simp [sub_eq_add_neg, add_left_comm, add_comm]
    rw [hsplit, Matrix.chenDet_updateRow_last_add, Matrix.chenDet_updateRow_last_smul]
    let X : Matrix (Fin (m + 1)) (Fin (m + 1)) ℍ[ℝ] := H.updateRow (Fin.last m) (H r.castSucc)
    have hX_sub : X.submatrix Fin.castSucc Fin.castSucc =
        H.submatrix Fin.castSucc Fin.castSucc := Matrix.ext fun i j ↦ by simp [X]
    have hX0 : X.chenDet = 0 :=
      Matrix.chenDet_eq_zero_of_row_last_eq_of_isHermitian (hX_sub.symm ▸ hH₀) r (by simp [X])
    rw [hX0, mul_zero, add_zero, ih]

private lemma re_chenDet_pos_fin : ∀ (n : ℕ) (H : Matrix (Fin n) (Fin n) ℍ[ℝ]),
    H.IsHermitian →
    (∀ x : Fin n → ℍ[ℝ], x ≠ 0 → 0 < (∑ i, ∑ j, star (x i) * H i j * x j).re) →
    0 < (H.chenDet).re
  | 0, H, _, _ => by simp [Matrix.chenDet_fin_zero]
  | m + 1, H, hH, hpos => by
    -- Step 1: Restrict positive-definiteness to the leading `m × m` submatrix `H₀` and invert `H₀`.
    let H₀ : Matrix (Fin m) (Fin m) ℍ[ℝ] := H.submatrix Fin.castSucc Fin.castSucc
    have hH₀ : H₀.IsHermitian := hH.submatrix Fin.castSucc
    have hpos₀ : ∀ y : Fin m → ℍ[ℝ], y ≠ 0 →
        0 < (∑ i, ∑ j, star (y i) * H₀ i j * y j).re := fun y hy ↦ by
      let x : Fin (m + 1) → ℍ[ℝ] := Fin.snoc y 0
      have hx : x ≠ 0 := fun h0 ↦ hy (funext fun i ↦ by simpa [x] using congrFun h0 i.castSucc)
      have hquad : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), star (x i) * H i j * x j =
          ∑ i : Fin m, ∑ j : Fin m, star (y i) * H₀ i j * y j := by
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.sum_univ_castSucc, x, Fin.snoc_castSucc, Fin.snoc_last, star_zero,
          zero_mul, mul_zero, add_zero, Finset.sum_const_zero, H₀, Matrix.submatrix_apply]
      rw [← hquad]; exact hpos x hx
    have hdet₀_pos : 0 < (H₀.chenDet).re := re_chenDet_pos_fin m H₀ hH₀ hpos₀
    have hH₀_inj : Function.Injective H₀.mulVec := fun y₁ y₂ heq ↦ by
      by_contra hne
      have hsub_ne : y₁ - y₂ ≠ 0 := sub_ne_zero.mpr hne
      have hzero : ∑ i : Fin m, ∑ j : Fin m, star ((y₁ - y₂) i) * H₀ i j * (y₁ - y₂) j = 0 := by
        rw [sum_star_mul_mul_eq_sum_star_mul_mulVec]; simp [Matrix.mulVec_sub, heq]
      have hlt := hpos₀ _ hsub_ne; rw [hzero] at hlt; simp at hlt
    obtain ⟨U, hU⟩ := isUnit_of_injective_mulVec hH₀_inj
    -- Step 2: Schur-reduce the last row of `H` to isolate `u (Fin.last m) * H₀.chenDet`.
    let b : Fin m → ℍ[ℝ] := fun i ↦ H i.castSucc (Fin.last m)
    let w : Fin m → ℍ[ℝ] := (↑U⁻¹ : Matrix (Fin m) (Fin m) ℍ[ℝ]) *ᵥ b
    have hw : H₀ *ᵥ w = b := by simp [w, Matrix.mulVec_mulVec, ← hU]
    let u : Fin (m + 1) → ℍ[ℝ] := H (Fin.last m) - ∑ r : Fin m, star (w r) • H r.castSucc
    have hchen_eq : H.chenDet = (H.updateRow (Fin.last m) u).chenDet := by
      simpa [u, Matrix.updateRow_eq_self] using (chenDet_updateRow_last_sub_sum H hH₀
        (H (Fin.last m)) (fun r ↦ star (w r)) Finset.univ).symm
    have hu_zero : ∀ j : Fin m, u j.castSucc = 0 := fun j ↦ by
      have hb : star (b j) = ∑ r : Fin m, star (w r) * H r.castSucc j.castSucc := by
        rw [← congrFun hw j]
        simp only [Matrix.mulVec, dotProduct, star_sum, star_mul]
        exact Finset.sum_congr rfl fun r _ ↦ by rw [hH₀.apply r j]; rfl
      have hlast : H (Fin.last m) j.castSucc = star (b j) := by
        simpa [b] using (hH.apply (Fin.last m) j.castSucc).symm
      simp [u, hlast, hb]
    have hchen_factor : H.chenDet = u (Fin.last m) * H₀.chenDet := by
      rw [hchen_eq, Matrix.chenDet_of_row_last_eq_zero_of_ne _ (fun j ↦ by simp [hu_zero j])]
      have hsub : (H.updateRow (Fin.last m) u).submatrix Fin.castSucc Fin.castSucc = H₀ :=
        Matrix.ext fun i j ↦ by simp [H₀]
      simp [hsub]
    -- Step 3: Evaluate the quadratic form at `x = (-w, 1)` to prove `0 < (u (Fin.last m)).re`.
    let x : Fin (m + 1) → ℍ[ℝ] := Fin.snoc (-w) 1
    have hx_ne : x ≠ 0 := fun h0 ↦ by have hlast := congrFun h0 (Fin.last m); simp [x] at hlast
    have hHx_cast : ∀ i : Fin m, (H *ᵥ x) i.castSucc = 0 := fun i ↦ by
      have hsum : (H *ᵥ x) i.castSucc = -(H₀ *ᵥ w) i + b i := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, x, H₀, b, Finset.sum_neg_distrib]
      rw [hsum, hw, neg_add_cancel]
    have hstar_wb : star (∑ r : Fin m, star (w r) * b r) = ∑ r : Fin m, star (w r) * b r := by
      have hbw : ∑ r : Fin m, star (w r) * b r =
          ∑ r : Fin m, ∑ s : Fin m, star (w r) * H₀ r s * w s :=
        Finset.sum_congr rfl fun r _ ↦ by
          rw [← congrFun hw r]; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
      rw [hbw, star_sum]
      conv_lhs =>
        arg 2; ext r; rw [star_sum]; arg 2; ext s
        rw [star_mul, star_mul, star_star, ← mul_assoc, hH₀.apply s r]
      exact Finset.sum_comm
    have hwb_eq : ∑ r : Fin m, star (b r) * w r = ∑ r : Fin m, star (w r) * b r := by
      simpa [star_sum, star_mul] using hstar_wb
    have hquad_u : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), star (x i) * H i j * x j =
        u (Fin.last m) := by
      rw [sum_star_mul_mul_eq_sum_star_mul_mulVec, Fin.sum_univ_castSucc]
      simp only [hHx_cast, mul_zero, Finset.sum_const_zero, zero_add]
      simp only [x, Fin.snoc_last, star_one, one_mul, Matrix.mulVec, dotProduct,
        Fin.sum_univ_castSucc, Fin.snoc_castSucc, mul_one, Pi.neg_apply, mul_neg,
        Finset.sum_neg_distrib]
      have hrow : ∑ j : Fin m, H (Fin.last m) j.castSucc * w j =
          ∑ r : Fin m, star (b r) * w r :=
        Finset.sum_congr rfl fun r _ ↦ by
          simpa [b] using congrArg (· * w r) (hH.apply (Fin.last m) r.castSucc).symm
      rw [hrow, hwb_eq, neg_add_eq_sub]; simp [u, b]
    have hu_pos : 0 < (u (Fin.last m)).re := by rw [← hquad_u]; exact hpos x hx_ne
    have hu_star : star (u (Fin.last m)) = u (Fin.last m) := by
      have hsub :
          u (Fin.last m) = H (Fin.last m) (Fin.last m) - ∑ r : Fin m, star (w r) * b r := by
        simp [u, b]
      rw [hsub, star_sub, hH.apply (Fin.last m) (Fin.last m), hstar_wb]
    rw [hchen_factor, Quaternion.star_eq_self.mp hu_star, hH₀.chenDet_eq_re]
    simpa using mul_pos hu_pos hdet₀_pos

/-- For any positive-definite Hermitian quaternionic matrix `H`, `(H.chenDet).re > 0`. -/
theorem IsHermitian.re_chenDet_pos {α : Type*} [Fintype α] [LinearOrder α]
    {H : Matrix α α ℍ[ℝ]} (hH : H.IsHermitian)
    (hpos : ∀ x : α → ℍ[ℝ], x ≠ 0 → 0 < (∑ i, ∑ j, star (x i) * H i j * x j).re) :
    0 < (H.chenDet).re := by
  let e : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  rw [← hH.chenDet_submatrix_equiv e]
  refine re_chenDet_pos_fin (Fintype.card α) (H.submatrix e e) (hH.submatrix e) fun y hy ↦ ?_
  let x : α → ℍ[ℝ] := fun a ↦ y (e.symm a)
  have hx : x ≠ 0 := fun h0 ↦ hy (funext fun i ↦ by simpa [x] using congrFun h0 (e i))
  have hsum : ∑ i : Fin (Fintype.card α), ∑ j : Fin (Fintype.card α),
      star (y i) * (H.submatrix e e) i j * y j =
      ∑ a : α, ∑ b : α, star (x a) * H a b * x b :=
    Fintype.sum_equiv e _ _ fun i ↦ Fintype.sum_equiv e _ _ fun j ↦ by simp [x]
  rw [hsum]; exact hpos x hx

/-- Every invertible quaternionic matrix `A` satisfies `0 < (quatDdet A).re`. -/
theorem re_quatDdet_pos_of_isUnit {α : Type*} [Fintype α] [LinearOrder α] [DecidableEq α]
    {A : Matrix α α ℍ[ℝ]} (hA : IsUnit A) :
    0 < (quatDdet A).re := by
  rw [quatDdet_def]
  refine IsHermitian.re_chenDet_pos (Matrix.isHermitian_conjTranspose_mul_self A) fun x hx ↦ ?_
  obtain ⟨u, rfl⟩ := hA
  let M : Matrix α α ℍ[ℝ] := u
  have hAx_ne : M *ᵥ x ≠ 0 := fun h0 ↦ hx <| by
    calc
      x = ((↑u⁻¹ * M) *ᵥ x) := by simp [M]
      _ = (↑u⁻¹ : Matrix α α ℍ[ℝ]) *ᵥ (M *ᵥ x) := (Matrix.mulVec_mulVec x _ _).symm
      _ = 0 := by simp [h0]
  have hquad : ∑ i : α, ∑ j : α, star (x i) * (Mᴴ * M) i j * x j =
      ∑ k : α, ((Quaternion.normSq ((M *ᵥ x) k) : ℝ) : ℍ[ℝ]) := by
    calc
      ∑ i : α, ∑ j : α, star (x i) * (Mᴴ * M) i j * x j
          = ∑ i : α, ∑ j : α, ∑ k : α, (star (x i) * star (M k i)) * (M k j * x j) :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
              simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul,
                mul_assoc]
      _ = ∑ k : α, ∑ i : α, ∑ j : α, (star (x i) * star (M k i)) * (M k j * x j) :=
          (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
      _ = ∑ k : α, star ((M *ᵥ x) k) * (M *ᵥ x) k :=
          Finset.sum_congr rfl fun k _ ↦ by
            simp only [Matrix.mulVec, dotProduct, star_sum, star_mul]
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ k : α, ((Quaternion.normSq ((M *ᵥ x) k) : ℝ) : ℍ[ℝ]) :=
          Finset.sum_congr rfl fun k _ ↦ Quaternion.star_mul_self _
  rw [hquad, re_finset_sum]
  simp only [Quaternion.re_coe]
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hAx_ne
  have hk₀_pos : 0 < Quaternion.normSq ((M *ᵥ x) k₀) := by
    rw [Quaternion.normSq_eq_norm_mul_self]; exact mul_self_pos.mpr (norm_ne_zero_iff.mpr hk₀)
  have hnn : ∀ k : α, 0 ≤ Quaternion.normSq ((M *ᵥ x) k) := fun k ↦ by
    rw [Quaternion.normSq_eq_norm_mul_self]; exact mul_self_nonneg _
  exact lt_of_lt_of_le hk₀_pos (Finset.single_le_sum (fun k _ ↦ hnn k) (Finset.mem_univ k₀))

end Positivity

/-! ### Chen's row-replaced cofactors, adjugate, and orthogonality -/

section CofactorsAndAdjugate

/-- Chen's row-replaced cofactor `chenCofactor A k j` on `Fin n` (for `n = m + 1`, replacing row
`Fin.last m` of `(A.submatrix id (Equiv.swap j (Fin.last m)))ᴴ` with `Pi.single k 1` before
multiplying on the right by `A.submatrix id (Equiv.swap j (Fin.last m))` and taking `chenDet`). -/
noncomputable def chenCofactor :
    {n : ℕ} → Matrix (Fin n) (Fin n) ℍ[ℝ] → Fin n → Fin n → ℍ[ℝ]
  | 0, _, k, _ => Fin.elim0 k
  | m + 1, A, k, j =>
    let last := Fin.last m
    let C := A.submatrix id (Equiv.swap j last)
    ((Cᴴ.updateRow last (Pi.single k 1)) * C).chenDet

/-- Defining formula for `PaperLib.Matrix.chenCofactor` on `Fin (m + 1)`. -/
theorem chenCofactor_succ_def {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℍ[ℝ])
    (k j : Fin (m + 1)) :
    chenCofactor A k j =
      (((A.submatrix id (Equiv.swap j (Fin.last m)))ᴴ.updateRow (Fin.last m)
          (Pi.single k 1)) *
        A.submatrix id (Equiv.swap j (Fin.last m))).chenDet := by
  rfl

/-- Row-update expression for `PaperLib.Matrix.chenCofactor` on `Fin (m + 1)`:
`chenCofactor A k j = ((Cᴴ * C).updateRow (Fin.last m) (C k)).chenDet` where
`C = A.submatrix id (Equiv.swap j (Fin.last m))`. -/
theorem chenCofactor_succ_eq_updateRow {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℍ[ℝ])
    (k j : Fin (m + 1)) :
    chenCofactor A k j =
      let C := A.submatrix id (Equiv.swap j (Fin.last m))
      ((Cᴴ * C).updateRow (Fin.last m) (C k)).chenDet := by
  rw [chenCofactor_succ_def]
  congr 1
  refine Matrix.ext fun p q ↦ ?_
  by_cases hp : p = Fin.last m
  · subst hp; simp [Matrix.mul_apply, Matrix.updateRow_self, Pi.single_apply]
  · simp [Matrix.mul_apply, Matrix.updateRow_ne hp]

/-- Chen's quaternionic adjugate matrix `chenAdj A` on `Fin n`, with `(j, k)` entry
`star (chenCofactor A k j)`. -/
noncomputable def chenAdj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    Matrix (Fin n) (Fin n) ℍ[ℝ] :=
  Matrix.of fun j k ↦ star (chenCofactor A k j)

/-- Defining formula for `PaperLib.Matrix.chenAdj`. -/
theorem chenAdj_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    chenAdj A = Matrix.of fun j k ↦ star (chenCofactor A k j) := by
  rfl

/-- Entrywise formula for `PaperLib.Matrix.chenAdj`. -/
@[simp, grind =]
theorem chenAdj_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℍ[ℝ]) (j k : Fin n) :
    chenAdj A j k = star (chenCofactor A k j) := by
  rfl

private lemma sum_mul_chenDet_updateRow_last {m : ℕ}
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℍ[ℝ])
    (c : Fin (m + 1) → ℍ[ℝ]) (v : Fin (m + 1) → Fin (m + 1) → ℍ[ℝ]) :
    ∀ s : Finset (Fin (m + 1)),
      ∑ k ∈ s, c k * (M.updateRow (Fin.last m) (v k)).chenDet =
        (M.updateRow (Fin.last m) (∑ k ∈ s, c k • v k)).chenDet := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]; symm; exact Matrix.chenDet_of_row_last_zero _ (by simp)
  | insert k s hks ih =>
    rw [Finset.sum_insert hks, ih, Finset.sum_insert hks, Matrix.chenDet_updateRow_last_add,
      Matrix.chenDet_updateRow_last_smul]

/-- Column-cofactor orthogonality relation:
`∑ k, star (A k l) * chenCofactor A k j = if j = l then quatDdet A else 0`. -/
theorem sum_star_mul_chenCofactor {n : ℕ} (A : Matrix (Fin n) (Fin n) ℍ[ℝ]) (j l : Fin n) :
    ∑ k : Fin n, star (A k l) * chenCofactor A k j = if j = l then quatDdet A else 0 := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ m =>
    let τ := Equiv.swap j (Fin.last m)
    let C := A.submatrix id τ
    have hsum : ∑ k : Fin (m + 1), star (A k l) * chenCofactor A k j =
        ((Cᴴ * C).updateRow (Fin.last m) (∑ k : Fin (m + 1), star (A k l) • C k)).chenDet := by
      simp_rw [chenCofactor_succ_eq_updateRow]
      exact sum_mul_chenDet_updateRow_last (Cᴴ * C) (fun k ↦ star (A k l)) C Finset.univ
    rw [hsum]
    by_cases hjl : j = l
    · subst hjl
      have hrow : (∑ k : Fin (m + 1), star (A k j) • C k) = (Cᴴ * C) (Fin.last m) := by
        funext q
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply,
          Matrix.conjTranspose_apply, C, Matrix.submatrix_apply, id_eq]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [show τ (Fin.last m) = j from Equiv.swap_apply_right j (Fin.last m)]
      simp only [↓reduceIte, hrow, Matrix.updateRow_eq_self]
      exact quatDdet_submatrix_id_equiv A τ
    · simp only [hjl, ↓reduceIte]
      let r := τ l
      have hr_ne : r ≠ Fin.last m := fun hEq ↦ hjl <| by
        have h1 : τ r = τ (Fin.last m) := congrArg τ hEq
        simpa [r, τ, Equiv.swap_apply_self] using h1.symm
      let r₀ : Fin m := r.castPred hr_ne
      have hrow : (∑ k : Fin (m + 1), star (A k l) • C k) = (Cᴴ * C) r₀.castSucc := by
        funext q
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply,
          Matrix.conjTranspose_apply, C, Matrix.submatrix_apply, id_eq]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [show τ r₀.castSucc = l by simp [r₀, r, Fin.castSucc_castPred, τ]]
      rw [hrow]
      let X := (Cᴴ * C).updateRow (Fin.last m) ((Cᴴ * C) r₀.castSucc)
      have hX_herm : (X.submatrix Fin.castSucc Fin.castSucc).IsHermitian := by
        have hsub : X.submatrix Fin.castSucc Fin.castSucc =
            (Cᴴ * C).submatrix Fin.castSucc Fin.castSucc := Matrix.ext fun a b ↦ by simp [X]
        rw [hsub]; exact (Matrix.isHermitian_conjTranspose_mul_self C).submatrix Fin.castSucc
      exact Matrix.chenDet_eq_zero_of_row_last_eq_of_isHermitian hX_herm r₀ (by simp)

/-- Chen's adjugate identity: `chenAdj A * A = quatDdet A • 1`. -/
theorem chenAdj_mul_self {n : ℕ} (A : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    chenAdj A * A = quatDdet A • 1 := by
  refine Matrix.ext fun j l ↦ ?_
  have hstar : star (∑ k : Fin n, star (A k l) * chenCofactor A k j) =
      star (if j = l then quatDdet A else 0) :=
    congrArg star (sum_star_mul_chenCofactor A j l)
  calc
    (chenAdj A * A) j l = ∑ k : Fin n, star (chenCofactor A k j) * A k l := by
      simp [Matrix.mul_apply]
    _ = star (∑ k : Fin n, star (A k l) * chenCofactor A k j) := by simp [star_sum, star_mul]
    _ = star (if j = l then quatDdet A else 0) := hstar
    _ = if j = l then quatDdet A else 0 := by split_ifs <;> simp [star_quatDdet]
    _ = (quatDdet A • (1 : Matrix (Fin n) (Fin n) ℍ[ℝ])) j l := by
      by_cases h : j = l <;> simp [h]

end CofactorsAndAdjugate

/-! ### Invertibility criterion, column independence, and inverse formula -/

section InvertibilityAndInverse

private lemma chenAdj_left_right_inv {n : ℕ} {A : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    (hA : quatDdet A ≠ 0) :
    let B := ((quatDdet A).re)⁻¹ • chenAdj A
    A * B = 1 ∧ B * A = 1 := by
  intro B
  have hd_ne : (quatDdet A).re ≠ 0 := (quatDdet_ne_zero_iff_re_ne_zero A).mp hA
  have hBA : B * A = 1 := by
    calc
      B * A = ((quatDdet A).re)⁻¹ • (chenAdj A * A) := Matrix.smul_mul _ (chenAdj A) A
      _ = ((quatDdet A).re)⁻¹ • (quatDdet A • (1 : Matrix (Fin n) (Fin n) ℍ[ℝ])) := by
        rw [chenAdj_mul_self]
      _ = ((quatDdet A).re)⁻¹ • ((quatDdet A).re • (1 : Matrix (Fin n) (Fin n) ℍ[ℝ])) := by
        congr 1; refine Matrix.ext fun i j ↦ ?_
        by_cases hij : i = j <;> simp [hij, ← Quaternion.coe_mul_eq_smul, ← quatDdet_eq_re]
      _ = (((quatDdet A).re)⁻¹ * (quatDdet A).re) • (1 : Matrix (Fin n) (Fin n) ℍ[ℝ]) :=
        smul_smul _ _ 1
      _ = 1 := by rw [inv_mul_cancel₀ hd_ne, one_smul]
  exact ⟨mul_eq_one_comm_quat hBA, hBA⟩

private lemma mul_submatrix_symm_eq_one {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {M N : Matrix β β ℍ[ℝ]} (e : β ≃ α)
    (hMN : M * N = 1) :
    M.submatrix e.symm e.symm * N.submatrix e.symm e.symm = 1 := by
  have h := congrArg (fun X : Matrix β β ℍ[ℝ] ↦ X.submatrix e.symm e.symm) hMN
  rwa [← Matrix.submatrix_mul_equiv M N e.symm e.symm e.symm, Matrix.submatrix_one_equiv] at h

/-- A square quaternionic matrix `A` is invertible if and only if `quatDdet A ≠ 0`. -/
theorem isUnit_iff_quatDdet_ne_zero {α : Type*} [Fintype α] [LinearOrder α] [DecidableEq α]
    (A : Matrix α α ℍ[ℝ]) :
    IsUnit A ↔ quatDdet A ≠ 0 := by
  refine ⟨fun hA ↦ (quatDdet_ne_zero_iff_re_ne_zero A).mpr (re_quatDdet_pos_of_isUnit hA).ne',
    fun hA ↦ ?_⟩
  let e : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  have hAe : quatDdet (A.submatrix e e) ≠ 0 := by rwa [quatDdet_submatrix_equiv A e]
  obtain ⟨hAB', hBA'⟩ := chenAdj_left_right_inv hAe
  let B : Matrix α α ℍ[ℝ] := (((quatDdet (A.submatrix e e)).re)⁻¹ •
    chenAdj (A.submatrix e e)).submatrix e.symm e.symm
  have hAe_sym : (A.submatrix e e).submatrix e.symm e.symm = A := by
    rw [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id]
  exact ⟨⟨A, B, hAe_sym ▸ mul_submatrix_symm_eq_one e hAB',
    hAe_sym ▸ mul_submatrix_symm_eq_one e hBA'⟩, rfl⟩

/-- A square quaternionic matrix `A` is invertible if and only if `0 < (quatDdet A).re`. -/
theorem isUnit_iff_re_quatDdet_pos {α : Type*} [Fintype α] [LinearOrder α] [DecidableEq α]
    (A : Matrix α α ℍ[ℝ]) :
    IsUnit A ↔ 0 < (quatDdet A).re :=
  ⟨re_quatDdet_pos_of_isUnit, fun hpos ↦
    (isUnit_iff_quatDdet_ne_zero A).mpr ((quatDdet_ne_zero_iff_re_ne_zero A).mpr hpos.ne')⟩

/-- Every square quaternionic matrix `A` satisfies `0 ≤ (quatDdet A).re`. -/
theorem re_quatDdet_nonneg {α : Type*} [Fintype α] [LinearOrder α]
    (A : Matrix α α ℍ[ℝ]) :
    0 ≤ (quatDdet A).re := by
  classical
  by_cases hA : IsUnit A
  · exact (re_quatDdet_pos_of_isUnit hA).le
  · have hd0 : quatDdet A = 0 := not_not.mp (mt (isUnit_iff_quatDdet_ne_zero A).mpr hA)
    rw [hd0]; simp

/-- The columns of `A` are right `ℍ[ℝ]`-linearly independent (i.e., `ℍ[ℝ]ᵐᵒᵖ`-linearly
independent) if and only if `quatDdet A ≠ 0`. -/
theorem linearIndependent_col_iff_quatDdet_ne_zero {α : Type*} [Fintype α] [LinearOrder α]
    (A : Matrix α α ℍ[ℝ]) :
    LinearIndependent ℍ[ℝ]ᵐᵒᵖ A.col ↔ quatDdet A ≠ 0 := by
  classical
  rw [← isUnit_iff_quatDdet_ne_zero A, Fintype.linearIndependent_iff]
  have hcol : (∀ g : α → ℍ[ℝ]ᵐᵒᵖ, ∑ j, g j • A.col j = 0 → ∀ j, g j = 0) ↔
      Function.Injective A.mulVec := by
    refine ⟨fun h x y heq ↦ sub_eq_zero.mp (funext fun j ↦ ?_), fun hinj g hg j ↦ ?_⟩
    · have hsum : ∑ k : α, MulOpposite.op (x k - y k) • A.col k = 0 := by
        funext i
        have hi := congrFun (Matrix.mulVec_sub A x y ▸ sub_eq_zero.mpr heq) i
        simpa [Matrix.mulVec, dotProduct, Matrix.col_apply, MulOpposite.smul_eq_mul_unop] using hi
      exact MulOpposite.op_injective (h (fun k ↦ MulOpposite.op (x k - y k)) hsum j)
    · have hmul : A *ᵥ (fun k ↦ (g k).unop) = 0 := by
        funext i
        simpa [Matrix.mulVec, dotProduct, Matrix.col_apply, MulOpposite.smul_eq_mul_unop]
          using congrFun hg i
      exact MulOpposite.unop_injective
        (congrFun (hinj (hmul.trans (Matrix.mulVec_zero A).symm)) j)
  rw [hcol]
  refine ⟨isUnit_of_injective_mulVec, fun ⟨u, hu⟩ x y heq ↦ ?_⟩
  subst hu
  calc
    x = ((↑u⁻¹ : Matrix α α ℍ[ℝ]) *ᵥ ((u : Matrix α α ℍ[ℝ]) *ᵥ x)) := by
      simp [Matrix.mulVec_mulVec]
    _ = ((↑u⁻¹ : Matrix α α ℍ[ℝ]) *ᵥ ((u : Matrix α α ℍ[ℝ]) *ᵥ y)) := by rw [heq]
    _ = y := by simp [Matrix.mulVec_mulVec]

/-- Chen's inverse matrix formula: when `quatDdet A ≠ 0`,
`Ring.inverse A = ((quatDdet A).re)⁻¹ • chenAdj A`. -/
theorem ringInverse_eq_chenAdj {n : ℕ} {A : Matrix (Fin n) (Fin n) ℍ[ℝ]} (hA : quatDdet A ≠ 0) :
    Ring.inverse A = ((quatDdet A).re)⁻¹ • chenAdj A := by
  have hunit : IsUnit A := (isUnit_iff_quatDdet_ne_zero A).mpr hA
  obtain ⟨hAB, _⟩ := chenAdj_left_right_inv hA
  calc
    Ring.inverse A = (Ring.inverse A * A) * (((quatDdet A).re)⁻¹ • chenAdj A) := by
      rw [Matrix.mul_assoc, hAB, Matrix.mul_one]
    _ = ((quatDdet A).re)⁻¹ • chenAdj A := by
      rw [Ring.inverse_mul_cancel A hunit, Matrix.one_mul]

/-- Entrywise Chen inverse formula:
`Ring.inverse A j k = star ((quatDdet A)⁻¹ * chenCofactor A k j)`. -/
theorem ringInverse_apply_eq_chenCofactor {n : ℕ} {A : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    (hA : quatDdet A ≠ 0) (j k : Fin n) :
    Ring.inverse A j k = star ((quatDdet A)⁻¹ * chenCofactor A k j) := by
  rw [ringInverse_eq_chenAdj hA, Matrix.smul_apply, chenAdj_apply]
  have hinv : (quatDdet A)⁻¹ = ((((quatDdet A).re)⁻¹ : ℝ) : ℍ[ℝ]) := by
    conv_lhs => rw [quatDdet_eq_re]
    exact (map_inv₀ (algebraMap ℝ ℍ[ℝ]) (quatDdet A).re).symm
  rw [hinv, star_mul, Quaternion.star_coe, (Quaternion.coe_commute _ _).symm.eq,
    Quaternion.coe_mul_eq_smul]

/-- Conjugated entrywise Chen inverse formula matching Chen's identity
$\overline{(A^{-1})_{jk}} = (\mathrm{ddet}\,A)^{-1} w_{kj}$:
`star (Ring.inverse A j k) = (quatDdet A)⁻¹ * chenCofactor A k j`. -/
theorem star_ringInverse_apply_eq_chenCofactor {n : ℕ} {A : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    (hA : quatDdet A ≠ 0) (j k : Fin n) :
    star (Ring.inverse A j k) = (quatDdet A)⁻¹ * chenCofactor A k j := by
  rw [ringInverse_apply_eq_chenCofactor hA j k, star_star]

end InvertibilityAndInverse

/-! ### Non-degenerate `Fin 2` witnesses -/

section Witnesses

private theorem quatDdet_fin_two_witnesses :
    ∃ A₁ A₂ : Matrix (Fin 2) (Fin 2) ℍ[ℝ],
      ¬ Commute (A₁ 0 1) (A₁ 1 0) ∧
      quatDdet A₁ = (2 : ℍ[ℝ]) ∧
      IsUnit A₁ ∧
      (∀ j l : Fin 2, star (Ring.inverse A₁ j l) = (quatDdet A₁)⁻¹ * chenCofactor A₁ l j) ∧
      Ring.inverse A₁ =
        (2⁻¹ : ℝ) • Matrix.of
          ![![⟨1, 0, 0, 1⟩, ⟨0, -1, -1, 0⟩], ![⟨0, -1, -1, 0⟩, ⟨1, 0, 0, -1⟩]] ∧
      A₂ ≠ 0 ∧
      ¬ Commute (A₂ 0 1) (A₂ 1 0) ∧
      quatDdet A₂ = 0 ∧
      ¬ IsUnit A₂ ∧
      ¬ LinearIndependent ℍ[ℝ]ᵐᵒᵖ A₂.col := by
  let qi : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
  let qj : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
  let qk : ℍ[ℝ] := ⟨0, 0, 0, 1⟩
  let A₁ : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := Matrix.of ![![1, qi], ![qj, 1]]
  let B₁ : Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
    (2⁻¹ : ℝ) • Matrix.of ![![⟨1, 0, 0, 1⟩, ⟨0, -1, -1, 0⟩], ![⟨0, -1, -1, 0⟩, ⟨1, 0, 0, -1⟩]]
  let A₂ : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := Matrix.of ![![1, qi], ![qj, -qk]]
  have hcomm₁ : ¬ Commute (A₁ 0 1) (A₁ 1 0) := fun h ↦ by
    have hk := congrArg QuaternionAlgebra.imK h.eq; norm_num [A₁, qi, qj] at hk
  have hd₁ : quatDdet A₁ = (2 : ℍ[ℝ]) := by
    rw [quatDdet_fin_two, show (2 : ℍ[ℝ]) = ((2 : ℝ) : ℍ[ℝ]) by norm_cast]
    congr 1; norm_num [A₁, qi, qj, Quaternion.normSq_def']
  have hA₁_ne : quatDdet A₁ ≠ 0 := by
    rw [hd₁]; intro h; have hr := congrArg QuaternionAlgebra.re h
    change (2 : ℝ) = 0 at hr; norm_num at hr
  have hunit₁ : IsUnit A₁ := (isUnit_iff_quatDdet_ne_zero A₁).mpr hA₁_ne
  have hAB₁ : A₁ * B₁ = 1 := by
    dsimp only [B₁]; rw [Matrix.mul_smul]; refine Matrix.ext fun a b ↦ ?_
    rw [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases a <;> fin_cases b <;> ext <;> simp [A₁, qi, qj] <;> norm_num
  have hinv₁ : Ring.inverse A₁ = B₁ := by
    rw [← Matrix.one_mul B₁, ← Ring.inverse_mul_cancel A₁ hunit₁, Matrix.mul_assoc, hAB₁,
      Matrix.mul_one]
  have hA₂_ne0 : A₂ ≠ 0 := fun h ↦ by
    have h0 := congrArg QuaternionAlgebra.re (congr_fun₂ h 0 0); norm_num [A₂] at h0
  have hcomm₂ : ¬ Commute (A₂ 0 1) (A₂ 1 0) := fun h ↦ by
    have hk := congrArg QuaternionAlgebra.imK h.eq; norm_num [A₂, qi, qj] at hk
  have hd₂ : quatDdet A₂ = 0 := by
    rw [quatDdet_fin_two, show (0 : ℍ[ℝ]) = ((0 : ℝ) : ℍ[ℝ]) by norm_cast]
    congr 1; norm_num [A₂, qi, qj, qk, Quaternion.normSq_def']
  refine ⟨A₁, A₂, hcomm₁, hd₁, hunit₁,
    fun j l ↦ star_ringInverse_apply_eq_chenCofactor hA₁_ne j l, hinv₁,
    hA₂_ne0, hcomm₂, hd₂,
    mt (isUnit_iff_quatDdet_ne_zero A₂).mp (not_not.mpr hd₂),
    mt (linearIndependent_col_iff_quatDdet_ne_zero A₂).mp (not_not.mpr hd₂)⟩

end Witnesses

end PaperLib.Matrix

end
