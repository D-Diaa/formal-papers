module

public import PaperLib.LinearAlgebra.Matrix.BandExtension.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Gohberg–Goldberg–Kaashoek One-Step Corner Completion and Schur-Complement Inheritance

Explicit one-step positive-definite corner completion (`m = T - 2`, `2 ≤ T`), inverse-bandwidth
preservation, Schur-complement submatrix inheritance of inverse bandwidth, and unboundedness below
of `Real.log S.det` on nontrivial band fibers, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **One-step corner formula and matrix extension**: `PaperLib.Matrix.oneStepCorner` (`x*(C)`)
   and `PaperLib.Matrix.oneStepExtension` (`E₁(C)`), modifying only the `(0, T - 1)` and
   `(T - 1, 0)` corners while preserving symmetry, `(T - 2)`-band entries, and the leading and
   trailing `(T - 1) × (T - 1)` contiguous principal submatrices.
2. **Gohberg–Goldberg–Kaashoek one-step theorem**: when `C` is symmetric and its leading and
   trailing `(T - 1) × (T - 1)` blocks `L` and `R` are positive definite, `oneStepExtension hT C`
   is positive definite, satisfies the three-term padded inverse identity in terms of `L⁻¹`, `R⁻¹`,
   and `M⁻¹`, has vanishing `(0, T - 1)` and `(T - 1, 0)` inverse corners (hence `(T - 2, T - 2)`
   inverse bandwidth), and is the unique strict log-determinant maximizer and unique
   vanishing-inverse-corner completion on
   `{S | S.PosDef ∧ PaperLib.Matrix.AgreesOnBand S C (T - 2)}`.
3. **Schur-complement submatrix inverse bandwidth inheritance**: if `S.PosDef` and
   `(S⁻¹).IsBanded m m`, then `((PaperLib.Matrix.contigSubmatrix S s len h)⁻¹).IsBanded m m` for
   every contiguous principal submatrix; consequently `oneStepExtension hT C` preserves any smaller
   inverse bandwidth `m` shared by `L⁻¹` and `R⁻¹`.
4. **Unboundedness below of `log det` on nontrivial band fibers**: when `m + 2 ≤ T` and a
   positive-definite `m`-band completion exists, `Real.log S.det` takes arbitrarily negative values
   on `{S | S.PosDef ∧ PaperLib.Matrix.AgreesOnBand S C m}`.

## Main definitions

- `PaperLib.Matrix.oneStepCorner`
- `PaperLib.Matrix.oneStepExtension`

## Main results

- `PaperLib.Matrix.oneStepCorner_def`, `PaperLib.Matrix.oneStepExtension_def`,
  `PaperLib.Matrix.oneStepExtension_apply`, `PaperLib.Matrix.oneStepExtension_apply_zero_last`,
  `PaperLib.Matrix.oneStepExtension_apply_last_zero`,
  `PaperLib.Matrix.agreesOnBand_oneStepExtension`,
  `PaperLib.Matrix.contigSubmatrix_oneStepExtension_left`,
  `PaperLib.Matrix.contigSubmatrix_oneStepExtension_right`,
  `PaperLib.Matrix.isSymm_oneStepExtension`,
  `PaperLib.Matrix.oneStepCorner_congr_of_agreesOnBand`,
  `PaperLib.Matrix.oneStepExtension_congr_of_agreesOnBand`,
  `PaperLib.Matrix.oneStepExtension_idem`.
- `PaperLib.Matrix.posDef_oneStepExtension`, `PaperLib.Matrix.oneStepExtension_inv_three_term`,
  `PaperLib.Matrix.oneStepExtension_inv_corner_zero`,
  `PaperLib.Matrix.oneStepExtension_inv_corner_zero_symm`,
  `PaperLib.Matrix.isBanded_inv_oneStepExtension`.
- `PaperLib.Matrix.PosDef.isBanded_inv_contigSubmatrix`,
  `PaperLib.Matrix.isBanded_inv_oneStepExtension_of_isBanded`.
- `PaperLib.Matrix.log_det_le_oneStepExtension`, `PaperLib.Matrix.log_det_eq_oneStepExtension_iff`,
  `PaperLib.Matrix.log_det_lt_oneStepExtension_of_ne`,
  `PaperLib.Matrix.eq_oneStepExtension_of_inv_corner_zero`,
  `PaperLib.Matrix.eq_oneStepExtension_iff_inv_corner_zero`,
  `PaperLib.Matrix.corner_eq_oneStepCorner_of_inv_corner_zero`.
- `PaperLib.Matrix.exists_posDef_agreesOnBand_log_det_lt`.

## References

* I. Gohberg, S. Goldberg, and M. A. Kaashoek, *Classes of Linear Operators. Vol. II*, Operator
  Theory: Advances and Applications 63, Birkhäuser, Basel, 1993,
  doi:10.1007/978-3-0348-8558-4.
* R. Grone, C. R. Johnson, E. M. Sá, and H. Wolkowicz, *Positive definite completions of partial
  Hermitian matrices*, Linear Algebra and its Applications 58 (1984), 109–124,
  doi:10.1016/0024-3795(84)90207-6.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  ISBN 978-0-521-54823-6, doi:10.1017/cbo9781139020411.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. One-step corner value and matrix extension -/

section Defs

/-- The Gohberg–Goldberg–Kaashoek one-step corner value
`x*(C) = -(1 / y₀) * ∑_{j ≠ 0} C_{T - 1, j} * y_j` for `2 ≤ T`, where `L` is the leading
`(T - 1) × (T - 1)` principal submatrix of `C` and `y = L⁻¹ *ᵥ e₀`. -/
@[expose]
noncomputable def oneStepCorner {T : ℕ} (hT : 2 ≤ T) (C : Matrix (Fin T) (Fin T) ℝ) : ℝ :=
  let L := contigSubmatrix C 0 (T - 1) (by omega);
  let y := L⁻¹ *ᵥ Pi.single ⟨0, by omega⟩ 1;
  (-1 / y ⟨0, by omega⟩) *
    ∑ j ∈ Finset.univ.erase ⟨0, by omega⟩, C ⟨T - 1, by omega⟩ ⟨j.1, by omega⟩ * y j

theorem oneStepCorner_def {T : ℕ} (hT : 2 ≤ T) (C : Matrix (Fin T) (Fin T) ℝ) :
    oneStepCorner hT C =
      (-1 / ((contigSubmatrix C 0 (T - 1) (by omega))⁻¹ *ᵥ
        Pi.single ⟨0, by omega⟩ 1) ⟨0, by omega⟩) *
        ∑ j ∈ Finset.univ.erase ⟨0, by omega⟩,
          C ⟨T - 1, by omega⟩ ⟨j.1, by omega⟩ *
            ((contigSubmatrix C 0 (T - 1) (by omega))⁻¹ *ᵥ Pi.single ⟨0, by omega⟩ 1) j :=
  rfl

/-- The Gohberg–Goldberg–Kaashoek one-step matrix extension of `C : Matrix (Fin T) (Fin T) ℝ`
(`2 ≤ T`), replacing the `(0, T - 1)` and `(T - 1, 0)` corners by `oneStepCorner hT C`. -/
@[expose]
noncomputable def oneStepExtension {T : ℕ} (hT : 2 ≤ T) (C : Matrix (Fin T) (Fin T) ℝ) :
    Matrix (Fin T) (Fin T) ℝ :=
  fun i j ↦
    if (i.1 = 0 ∧ j.1 = T - 1) ∨ (i.1 = T - 1 ∧ j.1 = 0) then oneStepCorner hT C else C i j

theorem oneStepExtension_def {T : ℕ} (hT : 2 ≤ T) (C : Matrix (Fin T) (Fin T) ℝ) :
    oneStepExtension hT C =
      fun i j ↦
        if (i.1 = 0 ∧ j.1 = T - 1) ∨ (i.1 = T - 1 ∧ j.1 = 0) then oneStepCorner hT C else C i j :=
  rfl

@[simp, grind =]
theorem oneStepExtension_apply {T : ℕ} (hT : 2 ≤ T) (C : Matrix (Fin T) (Fin T) ℝ) (i j : Fin T) :
    oneStepExtension hT C i j =
      if (i.1 = 0 ∧ j.1 = T - 1) ∨ (i.1 = T - 1 ∧ j.1 = 0) then oneStepCorner hT C else C i j :=
  rfl

/-- Top-right corner `(0, T - 1)` of `oneStepExtension hT C` equals `oneStepCorner hT C`. -/
theorem oneStepExtension_apply_zero_last {T : ℕ} (hT : 2 ≤ T) (C : Matrix (Fin T) (Fin T) ℝ) :
    oneStepExtension hT C ⟨0, by omega⟩ ⟨T - 1, by omega⟩ = oneStepCorner hT C := by
  simp

/-- Bottom-left corner `(T - 1, 0)` of `oneStepExtension hT C` equals `oneStepCorner hT C`. -/
theorem oneStepExtension_apply_last_zero {T : ℕ} (hT : 2 ≤ T) (C : Matrix (Fin T) (Fin T) ℝ) :
    oneStepExtension hT C ⟨T - 1, by omega⟩ ⟨0, by omega⟩ = oneStepCorner hT C := by
  simp

/-- `oneStepExtension hT C` agrees with `C` on the `(T - 2)`-band. -/
theorem agreesOnBand_oneStepExtension {T : ℕ} (hT : 2 ≤ T) (C : Matrix (Fin T) (Fin T) ℝ) :
    AgreesOnBand (oneStepExtension hT C) C (T - 2) := by
  intro i j hij
  rw [abs_le] at hij
  rw [oneStepExtension_apply, ite_eq_right (by omega)]

@[simp]
theorem contigSubmatrix_oneStepExtension_left {T : ℕ} (hT : 2 ≤ T) (C : Matrix (Fin T) (Fin T) ℝ)
    (h : 0 + (T - 1) ≤ T) :
    contigSubmatrix (oneStepExtension hT C) 0 (T - 1) h = contigSubmatrix C 0 (T - 1) h := by
  ext i j
  simp only [contigSubmatrix_apply, oneStepExtension_apply]
  rw [ite_eq_right (by omega)]

@[simp]
theorem contigSubmatrix_oneStepExtension_right {T : ℕ} (hT : 2 ≤ T) (C : Matrix (Fin T) (Fin T) ℝ)
    (h : 1 + (T - 1) ≤ T) :
    contigSubmatrix (oneStepExtension hT C) 1 (T - 1) h = contigSubmatrix C 1 (T - 1) h := by
  ext i j
  simp only [contigSubmatrix_apply, oneStepExtension_apply]
  rw [ite_eq_right (by omega)]

/-- If `C` is symmetric, then `oneStepExtension hT C` is symmetric. -/
theorem isSymm_oneStepExtension {T : ℕ} (hT : 2 ≤ T) {C : Matrix (Fin T) (Fin T) ℝ}
    (hSymm : C.IsSymm) : (oneStepExtension hT C).IsSymm := by
  rw [_root_.Matrix.IsSymm.ext_iff]
  intro i j
  simp only [oneStepExtension_apply]
  split_ifs <;> first | rfl | omega | exact hSymm.apply i j

/-- `oneStepCorner` depends only on the `(T - 2)`-band of `C`. -/
theorem oneStepCorner_congr_of_agreesOnBand {T : ℕ} (hT : 2 ≤ T) {C D : Matrix (Fin T) (Fin T) ℝ}
    (hCD : AgreesOnBand C D (T - 2)) :
    oneStepCorner hT C = oneStepCorner hT D := by
  have hL : contigSubmatrix C 0 (T - 1) (by omega) = contigSubmatrix D 0 (T - 1) (by omega) :=
    (agreesOnBand_iff_eq_of_le (by omega)).mp (hCD.contigSubmatrix 0 (T - 1) (by omega))
  rw [oneStepCorner_def, oneStepCorner_def, hL]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj0 : j.1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h0)
  rw [hCD ⟨T - 1, by omega⟩ ⟨j.1, by omega⟩ (by rw [abs_le]; dsimp; omega)]

/-- `oneStepExtension` depends only on the `(T - 2)`-band of `C`. -/
theorem oneStepExtension_congr_of_agreesOnBand {T : ℕ} (hT : 2 ≤ T)
    {C D : Matrix (Fin T) (Fin T) ℝ} (hCD : AgreesOnBand C D (T - 2)) :
    oneStepExtension hT C = oneStepExtension hT D := by
  ext i j
  simp only [oneStepExtension_apply, oneStepCorner_congr_of_agreesOnBand hT hCD]
  split_ifs with hcorner
  · rfl
  · exact hCD i j (by rw [abs_le]; omega)

/-- `oneStepExtension` is idempotent. -/
@[simp]
theorem oneStepExtension_idem {T : ℕ} (hT : 2 ≤ T) (C : Matrix (Fin T) (Fin T) ℝ) :
    oneStepExtension hT (oneStepExtension hT C) = oneStepExtension hT C :=
  oneStepExtension_congr_of_agreesOnBand hT (agreesOnBand_oneStepExtension hT C)

end Defs

/-! ### 2. Bordered `Fin (k + 1)` Schur helpers -/

section BorderHelpers

private def finSumUnitEquiv (m : ℕ) : Fin m ⊕ Unit ≃ Fin (m + 1) where
  toFun := Sum.elim Fin.castSucc fun _ ↦ Fin.last m
  invFun := Fin.lastCases (Sum.inr ()) Sum.inl
  left_inv x := by rcases x with i | ⟨⟩ <;> simp
  right_inv i := by induction i using Fin.lastCases <;> simp

@[simp]
private theorem finSumUnitEquiv_inl {m : ℕ} (i : Fin m) :
    finSumUnitEquiv m (Sum.inl i) = i.castSucc := rfl

@[simp]
private theorem finSumUnitEquiv_inr {m : ℕ} (u : Unit) :
    finSumUnitEquiv m (Sum.inr u) = Fin.last m := rfl

private def blockBorder {m : Type*} (A₁₁ : Matrix m m ℝ) (u : m → ℝ) (s : ℝ) :
    Matrix (m ⊕ Unit) (m ⊕ Unit) ℝ :=
  fromBlocks A₁₁ (replicateCol Unit u) (replicateRow Unit u) (of fun _ _ ↦ s)

@[simp]
private theorem blockBorder_apply_inl_inl {m : Type*} (A₁₁ : Matrix m m ℝ) (u : m → ℝ) (s : ℝ)
    (i j : m) : blockBorder A₁₁ u s (Sum.inl i) (Sum.inl j) = A₁₁ i j := rfl

@[simp]
private theorem blockBorder_apply_inl_inr {m : Type*} (A₁₁ : Matrix m m ℝ) (u : m → ℝ) (s : ℝ)
    (i : m) (j : Unit) : blockBorder A₁₁ u s (Sum.inl i) (Sum.inr j) = u i := rfl

@[simp]
private theorem blockBorder_apply_inr_inl {m : Type*} (A₁₁ : Matrix m m ℝ) (u : m → ℝ) (s : ℝ)
    (i : Unit) (j : m) : blockBorder A₁₁ u s (Sum.inr i) (Sum.inl j) = u j := rfl

@[simp]
private theorem blockBorder_apply_inr_inr {m : Type*} (A₁₁ : Matrix m m ℝ) (u : m → ℝ) (s : ℝ)
    (i j : Unit) : blockBorder A₁₁ u s (Sum.inr i) (Sum.inr j) = s := rfl

private noncomputable def schurComplementScalar {m : Type*} [Fintype m] [DecidableEq m]
    (A₁₁ : Matrix m m ℝ) (u : m → ℝ) (s : ℝ) : ℝ :=
  s - u ⬝ᵥ (A₁₁⁻¹ *ᵥ u)

private theorem schurComplementScalar_def {m : Type*} [Fintype m] [DecidableEq m]
    (A₁₁ : Matrix m m ℝ) (u : m → ℝ) (s : ℝ) :
    schurComplementScalar A₁₁ u s = s - u ⬝ᵥ (A₁₁⁻¹ *ᵥ u) := rfl

private theorem dotProduct_blockBorder_mulVec_eq_add_sq {m : Type*} [Fintype m] [DecidableEq m]
    {A₁₁ : Matrix m m ℝ} (hA : A₁₁.IsSymm) (hdet : IsUnit A₁₁.det) (u : m → ℝ) (s : ℝ)
    (x : m → ℝ) (c : ℝ) :
    Sum.elim x (fun _ ↦ c) ⬝ᵥ blockBorder A₁₁ u s *ᵥ Sum.elim x (fun _ ↦ c) =
      (x + c • (A₁₁⁻¹ *ᵥ u)) ⬝ᵥ (A₁₁ *ᵥ (x + c • (A₁₁⁻¹ *ᵥ u))) +
        c ^ 2 * schurComplementScalar A₁₁ u s := by
  have hbmv : blockBorder A₁₁ u s *ᵥ Sum.elim x (fun _ ↦ c) =
      Sum.elim (A₁₁ *ᵥ x + c • u) (fun _ ↦ u ⬝ᵥ x + c * s) := by
    ext (i | _) <;> simp [blockBorder, mulVec, dotProduct, mul_comm]
  have hquad0 : Sum.elim x (fun _ ↦ c) ⬝ᵥ blockBorder A₁₁ u s *ᵥ Sum.elim x (fun _ ↦ c) =
      x ⬝ᵥ (A₁₁ *ᵥ x) + 2 * c * (u ⬝ᵥ x) + c ^ 2 * s := by
    rw [hbmv, dotProduct_block]
    have h1 : ((Sum.elim x fun _ : Unit ↦ c) ∘ Sum.inl) ⬝ᵥ (A₁₁ *ᵥ x + c • u) =
        x ⬝ᵥ (A₁₁ *ᵥ x) + c * (u ⬝ᵥ x) := by
      change x ⬝ᵥ (A₁₁ *ᵥ x + c • u) = _
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_comm x u]
    have h2 : ((Sum.elim x fun _ : Unit ↦ c) ∘ Sum.inr) ⬝ᵥ (fun _ : Unit ↦ u ⬝ᵥ x + c * s) =
        c * (u ⬝ᵥ x + c * s) := by simp [dotProduct]
    change ((Sum.elim x fun _ : Unit ↦ c) ∘ Sum.inl) ⬝ᵥ (A₁₁ *ᵥ x + c • u) +
      ((Sum.elim x fun _ : Unit ↦ c) ∘ Sum.inr) ⬝ᵥ (fun _ : Unit ↦ u ⬝ᵥ x + c * s) = _
    rw [h1, h2]; ring
  have hcancel : A₁₁ *ᵥ (A₁₁⁻¹ *ᵥ u) = u := by
    rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have hcross : (A₁₁⁻¹ *ᵥ u) ⬝ᵥ (A₁₁ *ᵥ x) = u ⬝ᵥ x := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hA.eq, hcancel]
  rw [hquad0, schurComplementScalar_def, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
    dotProduct_add, smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct, hcancel,
    hcross, dotProduct_comm (A₁₁⁻¹ *ᵥ u) u, dotProduct_comm x u]
  simp only [smul_eq_mul]; ring

private theorem det_blockBorder {m : Type*} [Fintype m] [DecidableEq m] {A₁₁ : Matrix m m ℝ}
    (hdet : IsUnit A₁₁.det) (u : m → ℝ) (s : ℝ) :
    (blockBorder A₁₁ u s).det = A₁₁.det * schurComplementScalar A₁₁ u s := by
  let _ : Invertible A₁₁ := invertibleOfIsUnitDet A₁₁ hdet
  have hschur : (of fun _ _ : Unit ↦ s) - replicateRow Unit u * A₁₁⁻¹ * replicateCol Unit u =
      of fun _ _ : Unit ↦ schurComplementScalar A₁₁ u s := by
    ext _ _
    rw [_root_.Matrix.sub_apply, of_apply, of_apply, _root_.Matrix.mul_assoc,
      ← replicateCol_mulVec, replicateRow_mul_replicateCol_apply, schurComplementScalar_def]
  rw [blockBorder, det_fromBlocks₁₁, invOf_eq_nonsing_inv, hschur,
    det_unique (of fun _ _ : Unit ↦ schurComplementScalar A₁₁ u s)]
  rfl

private theorem posDef_blockBorder_iff {m : Type*} [Fintype m] [DecidableEq m]
    {A₁₁ : Matrix m m ℝ} {u : m → ℝ} {s : ℝ} :
    (blockBorder A₁₁ u s).PosDef ↔ A₁₁.PosDef ∧ 0 < schurComplementScalar A₁₁ u s := by
  constructor
  · intro h
    have hA₁₁ : A₁₁.PosDef := h.submatrix Sum.inl_injective
    have hsymm : A₁₁.IsSymm := isHermitian_iff_isSymm.mp hA₁₁.isHermitian
    have hdet : IsUnit A₁₁.det := (isUnit_iff_isUnit_det A₁₁).mp hA₁₁.isUnit
    let w : m ⊕ Unit → ℝ := Sum.elim (-(A₁₁⁻¹ *ᵥ u)) (fun _ ↦ 1)
    have hw : w ≠ 0 := fun h0 ↦ by simpa [w] using congrFun h0 (Sum.inr ())
    have hpos := h.dotProduct_mulVec_pos hw
    rw [star_trivial] at hpos
    have hsq := dotProduct_blockBorder_mulVec_eq_add_sq hsymm hdet u s (-(A₁₁⁻¹ *ᵥ u)) 1
    simp only [one_smul, neg_add_cancel, mulVec_zero, dotProduct_zero, one_pow, one_mul,
      zero_add] at hsq
    exact ⟨hA₁₁, hsq ▸ hpos⟩
  · rintro ⟨hA₁₁, hv⟩
    have hsymm : A₁₁.IsSymm := isHermitian_iff_isSymm.mp hA₁₁.isHermitian
    have hdet : IsUnit A₁₁.det := (isUnit_iff_isUnit_det A₁₁).mp hA₁₁.isUnit
    have hHerm : (blockBorder A₁₁ u s).IsHermitian := by
      rw [isHermitian_iff_isSymm, _root_.Matrix.IsSymm.ext_iff]
      rintro (i | _) (j | _)
      · exact hsymm.apply i j
      all_goals rfl
    refine _root_.Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun w hw ↦ ?_
    rw [star_trivial]
    have hdecomp : w = Sum.elim (w ∘ Sum.inl) (fun _ ↦ w (Sum.inr ())) := by ext (i | _) <;> rfl
    rw [hdecomp, dotProduct_blockBorder_mulVec_eq_add_sq hsymm hdet]
    by_cases hc : w (Sum.inr ()) = 0
    · have hx : w ∘ Sum.inl ≠ 0 := fun hx0 ↦ hw (by ext (i | _); exacts [congrFun hx0 i, hc])
      simpa [hc, star_trivial] using hA₁₁.dotProduct_mulVec_pos hx
    · have h1 : 0 ≤ (w ∘ Sum.inl + w (Sum.inr ()) • (A₁₁⁻¹ *ᵥ u)) ⬝ᵥ
          (A₁₁ *ᵥ (w ∘ Sum.inl + w (Sum.inr ()) • (A₁₁⁻¹ *ᵥ u))) := by
        simpa [star_trivial] using
          hA₁₁.posSemidef.dotProduct_mulVec_nonneg (w ∘ Sum.inl + w (Sum.inr ()) • (A₁₁⁻¹ *ᵥ u))
      exact add_pos_of_nonneg_of_pos h1 (mul_pos (sq_pos_of_ne_zero hc) hv)

private theorem inv_blockBorder_of_isSymm {m : Type*} [Fintype m] [DecidableEq m]
    {A₁₁ : Matrix m m ℝ} (hA : A₁₁.IsSymm) (hdet : IsUnit A₁₁.det) (u : m → ℝ) {s : ℝ}
    (hs : schurComplementScalar A₁₁ u s ≠ 0) :
    (blockBorder A₁₁ u s)⁻¹ =
      blockBorder
        (A₁₁⁻¹ + (schurComplementScalar A₁₁ u s)⁻¹ • vecMulVec (A₁₁⁻¹ *ᵥ u) (A₁₁⁻¹ *ᵥ u))
        (-((schurComplementScalar A₁₁ u s)⁻¹ • (A₁₁⁻¹ *ᵥ u)))
        (schurComplementScalar A₁₁ u s)⁻¹ := by
  set v := schurComplementScalar A₁₁ u s
  have hs_eq : s = v + u ⬝ᵥ (A₁₁⁻¹ *ᵥ u) := by simp [v, schurComplementScalar_def]
  apply inv_eq_right_inv
  rw [hs_eq, blockBorder, blockBorder, fromBlocks_multiply]
  have hmul : A₁₁ * A₁₁⁻¹ = 1 := mul_nonsing_inv _ hdet
  have hAu : A₁₁ *ᵥ (A₁₁⁻¹ *ᵥ u) = u := by rw [mulVec_mulVec, hmul, one_mulVec]
  have huA : u ᵥ* A₁₁⁻¹ = A₁₁⁻¹ *ᵥ u := by rw [← mulVec_transpose, transpose_nonsing_inv, hA.eq]
  have h11 : A₁₁ * (A₁₁⁻¹ + v⁻¹ • vecMulVec (A₁₁⁻¹ *ᵥ u) (A₁₁⁻¹ *ᵥ u)) +
      replicateCol Unit u * replicateRow Unit (-(v⁻¹ • (A₁₁⁻¹ *ᵥ u))) = 1 := by
    rw [_root_.Matrix.mul_add, hmul, _root_.Matrix.mul_smul, mul_vecMulVec, hAu,
      show -(v⁻¹ • (A₁₁⁻¹ *ᵥ u)) = (-v⁻¹) • (A₁₁⁻¹ *ᵥ u) by simp, replicateRow_smul,
      _root_.Matrix.mul_smul, ← vecMulVec_eq Unit, add_assoc, ← add_smul, add_neg_cancel, zero_smul,
      add_zero]
  have h12 : A₁₁ * replicateCol Unit (-(v⁻¹ • (A₁₁⁻¹ *ᵥ u))) +
      replicateCol Unit u * (of fun _ _ ↦ v⁻¹) = 0 := by
    ext i _
    rw [_root_.Matrix.add_apply, ← replicateCol_mulVec, mulVec_neg, mulVec_smul, hAu,
      replicateCol_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, _root_.Matrix.mul_apply,
      Fintype.sum_unique, replicateCol_apply, of_apply, _root_.Matrix.zero_apply,
      mul_comm (u i) v⁻¹, neg_add_cancel]
  have h21 : replicateRow Unit u * (A₁₁⁻¹ + v⁻¹ • vecMulVec (A₁₁⁻¹ *ᵥ u) (A₁₁⁻¹ *ᵥ u)) +
      (of fun _ _ ↦ v + u ⬝ᵥ (A₁₁⁻¹ *ᵥ u)) * replicateRow Unit (-(v⁻¹ • (A₁₁⁻¹ *ᵥ u))) = 0 := by
    ext _ j
    have hrow : (replicateRow Unit u * A₁₁⁻¹) () j = (A₁₁⁻¹ *ᵥ u) j := by
      rw [← replicateRow_vecMul, replicateRow_apply, huA]
    have hrow2 : (replicateRow Unit u * vecMulVec (A₁₁⁻¹ *ᵥ u) (A₁₁⁻¹ *ᵥ u)) () j =
        (u ⬝ᵥ (A₁₁⁻¹ *ᵥ u)) * (A₁₁⁻¹ *ᵥ u) j := by
      rw [_root_.Matrix.mul_apply]
      simp only [replicateRow_apply, vecMulVec_apply, ← mul_assoc, ← Finset.sum_mul, dotProduct]
    rw [_root_.Matrix.add_apply, _root_.Matrix.mul_add, _root_.Matrix.add_apply,
      _root_.Matrix.mul_smul, _root_.Matrix.smul_apply, smul_eq_mul, hrow, hrow2,
      _root_.Matrix.mul_apply, Fintype.sum_unique, of_apply, replicateRow_apply, Pi.neg_apply,
      Pi.smul_apply, smul_eq_mul, _root_.Matrix.zero_apply,
      show (v + u ⬝ᵥ (A₁₁⁻¹ *ᵥ u)) * -(v⁻¹ * (A₁₁⁻¹ *ᵥ u) j) =
        -(v * v⁻¹) * (A₁₁⁻¹ *ᵥ u) j - v⁻¹ * ((u ⬝ᵥ (A₁₁⁻¹ *ᵥ u)) * (A₁₁⁻¹ *ᵥ u) j) by ring,
      mul_inv_cancel₀ hs]
    ring
  have h22 : replicateRow Unit u * replicateCol Unit (-(v⁻¹ • (A₁₁⁻¹ *ᵥ u))) +
      (of fun _ _ ↦ v + u ⬝ᵥ (A₁₁⁻¹ *ᵥ u)) * (of fun _ _ ↦ v⁻¹) = 1 := by
    ext _ _
    rw [_root_.Matrix.add_apply, replicateRow_mul_replicateCol_apply, dotProduct_neg,
      dotProduct_smul,
      smul_eq_mul, _root_.Matrix.mul_apply, Fintype.sum_unique, of_apply, of_apply,
      _root_.Matrix.one_apply_eq, add_mul, mul_inv_cancel₀ hs]
    ring
  rw [h11, h12, h21, h22, fromBlocks_one]

private theorem submatrix_equiv_posDef_iff {m n : Type*}
    {M : Matrix n n ℝ} (e : m ≃ n) :
    (M.submatrix e e).PosDef ↔ M.PosDef :=
  ⟨fun h ↦ by simpa using h.submatrix e.symm.injective, fun h ↦ h.submatrix e.injective⟩

private theorem submatrix_equiv_inv {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] {M : Matrix n n ℝ} (hdet : IsUnit M.det) (e : m ≃ n) :
    (M.submatrix e e)⁻¹ = M⁻¹.submatrix e e := by
  apply inv_eq_right_inv
  ext i j
  rw [_root_.Matrix.mul_apply]
  simp only [submatrix_apply]
  rw [e.sum_comp (fun x ↦ M (e i) x * M⁻¹ x (e j)), ← _root_.Matrix.mul_apply,
    mul_nonsing_inv M hdet, _root_.Matrix.one_apply, _root_.Matrix.one_apply]
  simp only [e.apply_eq_iff_eq]

private theorem submatrix_finSumUnitEquiv_eq_blockBorder {k : ℕ}
    {M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} (hM : M.IsSymm) :
    M.submatrix (finSumUnitEquiv k) (finSumUnitEquiv k) =
      blockBorder (contigSubmatrix M 0 k (by omega))
        (fun i : Fin k ↦ M i.castSucc (Fin.last k)) (M (Fin.last k) (Fin.last k)) := by
  ext (i | ⟨⟩) (j | ⟨⟩)
  · simp only [submatrix_apply, finSumUnitEquiv_inl, blockBorder_apply_inl_inl,
      contigSubmatrix_apply]
    congr 1 <;> exact Fin.ext (by simp)
  · simp
  · simp [hM.apply j.castSucc (Fin.last k)]
  · simp

private theorem posDef_fin_succ_iff {k : ℕ} {M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    (hM : M.IsSymm) :
    M.PosDef ↔
      (contigSubmatrix M 0 k (by omega)).PosDef ∧
        0 < schurComplementScalar (contigSubmatrix M 0 k (by omega))
          (fun i : Fin k ↦ M i.castSucc (Fin.last k)) (M (Fin.last k) (Fin.last k)) := by
  rw [← submatrix_equiv_posDef_iff (finSumUnitEquiv k),
    submatrix_finSumUnitEquiv_eq_blockBorder hM, posDef_blockBorder_iff]

private theorem det_fin_succ_eq_mul_schur {k : ℕ} {M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    (hM : M.IsSymm) (hdet : IsUnit (contigSubmatrix M 0 k (by omega)).det) :
    M.det =
      (contigSubmatrix M 0 k (by omega)).det *
        schurComplementScalar (contigSubmatrix M 0 k (by omega))
          (fun i : Fin k ↦ M i.castSucc (Fin.last k)) (M (Fin.last k) (Fin.last k)) := by
  rw [← det_submatrix_equiv_self (finSumUnitEquiv k) M,
    submatrix_finSumUnitEquiv_eq_blockBorder hM, det_blockBorder hdet]

private theorem inv_fin_succ_eq_blockBorder {k : ℕ} {M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    (hM : M.PosDef) :
    M⁻¹.submatrix (finSumUnitEquiv k) (finSumUnitEquiv k) =
      blockBorder
        ((contigSubmatrix M 0 k (by omega))⁻¹ +
          (schurComplementScalar (contigSubmatrix M 0 k (by omega))
            (fun i ↦ M i.castSucc (Fin.last k)) (M (Fin.last k) (Fin.last k)))⁻¹ •
            vecMulVec ((contigSubmatrix M 0 k (by omega))⁻¹ *ᵥ
              fun i ↦ M i.castSucc (Fin.last k))
              ((contigSubmatrix M 0 k (by omega))⁻¹ *ᵥ
              fun i ↦ M i.castSucc (Fin.last k)))
        (-((schurComplementScalar (contigSubmatrix M 0 k (by omega))
            (fun i ↦ M i.castSucc (Fin.last k)) (M (Fin.last k) (Fin.last k)))⁻¹ •
            ((contigSubmatrix M 0 k (by omega))⁻¹ *ᵥ fun i ↦ M i.castSucc (Fin.last k))))
        (schurComplementScalar (contigSubmatrix M 0 k (by omega))
          (fun i ↦ M i.castSucc (Fin.last k)) (M (Fin.last k) (Fin.last k)))⁻¹ := by
  have hMsymm : M.IsSymm := isHermitian_iff_isSymm.mp hM.isHermitian
  obtain ⟨hA, hδ⟩ := (posDef_fin_succ_iff hMsymm).mp hM
  have hAsymm : (contigSubmatrix M 0 k (by omega)).IsSymm :=
    isHermitian_iff_isSymm.mp hA.isHermitian
  have hAdet : IsUnit (contigSubmatrix M 0 k (by omega)).det :=
    (isUnit_iff_isUnit_det _).mp hA.isUnit
  have hMdet : IsUnit M.det := (isUnit_iff_isUnit_det M).mp hM.isUnit
  rw [← submatrix_equiv_inv hMdet (finSumUnitEquiv k),
    submatrix_finSumUnitEquiv_eq_blockBorder hMsymm,
    inv_blockBorder_of_isSymm hAsymm hAdet _ hδ.ne']

end BorderHelpers

/-! ### 3. One-step positive definiteness and explicit inverse structure -/

section OneStepTheorem

private theorem oneStep_schur_vector_identities {k : ℕ}
    {C : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ} (hSymm : C.IsSymm)
    (hL : (contigSubmatrix C 0 (k + 1) (by omega)).PosDef)
    (hR : (contigSubmatrix C 1 (k + 1) (by omega)).PosDef) :
    let hT : 2 ≤ k + 2 := by omega
    let S := oneStepExtension hT C
    let L := contigSubmatrix C 0 (k + 1) (by omega)
    let M := contigSubmatrix C 1 k (by omega)
    let w : Fin (k + 1) → ℝ := fun i ↦ S i.castSucc (Fin.last (k + 1))
    let v : Fin k → ℝ := fun r ↦ C r.succ.castSucc (Fin.last (k + 1))
    (L⁻¹ *ᵥ w) 0 = 0 ∧
      (fun r : Fin k ↦ (L⁻¹ *ᵥ w) r.succ) = M⁻¹ *ᵥ v ∧
      schurComplementScalar L w (C (Fin.last (k + 1)) (Fin.last (k + 1))) =
        schurComplementScalar M v (C (Fin.last (k + 1)) (Fin.last (k + 1))) := by
  intro hT S L M w v
  let y : Fin (k + 1) → ℝ := L⁻¹ *ᵥ Pi.single 0 1
  have hy0_pos : 0 < y 0 := by
    simpa [y, mulVec_single_one] using (hL.inv.diag_pos (i := 0))
  have hLinv_symm : (L⁻¹).IsSymm := isHermitian_iff_isSymm.mp hL.inv.isHermitian
  have hw_succ : ∀ r : Fin k, w r.succ = v r := fun r ↦ by
    dsimp only [w, v, S]
    rw [oneStepExtension_apply, ite_eq_right (by simp [Fin.last, Fin.castSucc, Fin.succ])]
  have hz0 : (L⁻¹ *ᵥ w) 0 = 0 := by
    have h1 : (L⁻¹ *ᵥ w) 0 = y ⬝ᵥ w := by
      calc
        (L⁻¹ *ᵥ w) 0 = Pi.single 0 1 ⬝ᵥ (L⁻¹ *ᵥ w) := by simp
        _ = (L⁻¹ *ᵥ Pi.single 0 1) ⬝ᵥ w := by
            rw [dotProduct_mulVec, ← mulVec_transpose, hLinv_symm.eq]
        _ = y ⬝ᵥ w := rfl
    rw [h1, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (k + 1)))]
    have hw0 : w 0 = oneStepCorner hT C := by simp [w, S, Fin.last]
    have hsum :
        ∑ j ∈ Finset.univ.erase (0 : Fin (k + 1)), y j * w j =
          ∑ j ∈ Finset.univ.erase (0 : Fin (k + 1)),
            C ⟨k + 1, by omega⟩ ⟨j.1, by omega⟩ * y j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj0 : j.1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h0)
      have hwj : w j = C ⟨k + 1, by omega⟩ ⟨j.1, by omega⟩ := by
        have hval : S j.castSucc (Fin.last (k + 1)) = C j.castSucc (Fin.last (k + 1)) := by
          dsimp only [S]
          rw [oneStepExtension_apply, ite_eq_right (by simp [Fin.last, Fin.castSucc, hj0])]
        rw [show w j = S j.castSucc (Fin.last (k + 1)) from rfl, hval,
          hSymm.apply (Fin.last (k + 1)) j.castSucc]
        rfl
      rw [hwj, mul_comm]
    rw [hw0, hsum]
    have hcorner :
        oneStepCorner hT C =
          (-1 / y 0) *
            ∑ j ∈ Finset.univ.erase (0 : Fin (k + 1)),
              C ⟨k + 1, by omega⟩ ⟨j.1, by omega⟩ * y j := rfl
    rw [hcorner]
    have hy0_ne : y 0 ≠ 0 := hy0_pos.ne'
    field_simp
    ring
  have hLdet : IsUnit L.det := (isUnit_iff_isUnit_det L).mp hL.isUnit
  have hLz : L *ᵥ (L⁻¹ *ᵥ w) = w := by rw [mulVec_mulVec, mul_nonsing_inv L hLdet, one_mulVec]
  have hMz : M *ᵥ (fun r : Fin k ↦ (L⁻¹ *ᵥ w) r.succ) = v := by
    ext r
    have hrow := congrFun hLz r.succ
    rw [mulVec, dotProduct, Fin.sum_univ_succ, hz0, mul_zero, zero_add, hw_succ r] at hrow
    simpa [M, L, mulVec, dotProduct, contigSubmatrix_apply, Nat.add_comm 1] using hrow
  have hMpos : M.PosDef := by
    have hMR : M = contigSubmatrix (contigSubmatrix C 1 (k + 1) (by omega)) 0 k (by omega) := by
      rw [contigSubmatrix_contigSubmatrix]
    rw [hMR]
    exact PosDef.contigSubmatrix hR 0 k (by omega)
  have hMdet : IsUnit M.det := (isUnit_iff_isUnit_det M).mp hMpos.isUnit
  have hz_succ : (fun r : Fin k ↦ (L⁻¹ *ᵥ w) r.succ) = M⁻¹ *ᵥ v := by
    simpa only [mulVec_mulVec, nonsing_inv_mul M hMdet, one_mulVec] using congrArg (M⁻¹ *ᵥ ·) hMz
  have hdot : w ⬝ᵥ (L⁻¹ *ᵥ w) = v ⬝ᵥ (M⁻¹ *ᵥ v) := by
    rw [dotProduct, Fin.sum_univ_succ, hz0, mul_zero, zero_add]
    simp only [hw_succ, congrFun hz_succ]
    rfl
  exact ⟨hz0, hz_succ, by rw [schurComplementScalar_def, schurComplementScalar_def, hdot]⟩

/-- **Gohberg–Goldberg–Kaashoek positive definiteness**: if `C` is symmetric and both contiguous
`(T - 1) × (T - 1)` principal submatrices `contigSubmatrix C 0 (T - 1) _` and
`contigSubmatrix C 1 (T - 1) _` are positive definite, then `oneStepExtension hT C` is positive
definite. -/
theorem posDef_oneStepExtension {T : ℕ} (hT : 2 ≤ T) {C : Matrix (Fin T) (Fin T) ℝ}
    (hSymm : C.IsSymm) (hL : (contigSubmatrix C 0 (T - 1) (by omega)).PosDef)
    (hR : (contigSubmatrix C 1 (T - 1) (by omega)).PosDef) :
    (oneStepExtension hT C).PosDef := by
  obtain ⟨k, rfl⟩ : ∃ k, T = k + 2 := ⟨T - 2, by omega⟩
  have hSL : contigSubmatrix (oneStepExtension hT C) 0 (k + 1) (by omega) =
      contigSubmatrix C 0 (k + 1) (by omega) :=
    contigSubmatrix_oneStepExtension_left hT C (by omega)
  have hSlast : oneStepExtension hT C (Fin.last (k + 1)) (Fin.last (k + 1)) =
      C (Fin.last (k + 1)) (Fin.last (k + 1)) := by simp [Fin.last]
  rw [posDef_fin_succ_iff (isSymm_oneStepExtension hT hSymm), hSL, hSlast]
  refine ⟨hL, ?_⟩
  obtain ⟨-, -, hschur⟩ := oneStep_schur_vector_identities hSymm hL hR
  rw [hschur]
  have hRpos := (posDef_fin_succ_iff (IsSymm.contigSubmatrix hSymm 1 (k + 1) _)).mp hR
  have hRM : contigSubmatrix (contigSubmatrix C 1 (k + 1) (by omega)) 0 k (by omega) =
      contigSubmatrix C 1 k (by omega) := by rw [contigSubmatrix_contigSubmatrix]
  have hRv : (fun r : Fin k ↦ contigSubmatrix C 1 (k + 1) (by omega) r.castSucc (Fin.last k)) =
      fun r : Fin k ↦ C r.succ.castSucc (Fin.last (k + 1)) := by
    ext r
    simp only [contigSubmatrix_apply]
    congr 1 <;> exact Fin.ext (by simp [Fin.castSucc, Fin.succ, Fin.last]; omega)
  have hRd : contigSubmatrix C 1 (k + 1) (by omega) (Fin.last k) (Fin.last k) =
      C (Fin.last (k + 1)) (Fin.last (k + 1)) := by
    simp only [contigSubmatrix_apply]
    congr 1 <;> exact Fin.ext (by simp [Fin.last]; omega)
  rw [hRM, hRv, hRd] at hRpos
  exact hRpos.2

/-- **Gohberg–Goldberg–Kaashoek three-term inverse identity**: for symmetric `C` with positive
definite `L = contigSubmatrix C 0 (T - 1) _` and `R = contigSubmatrix C 1 (T - 1) _`, and central
block `M = contigSubmatrix C 1 (T - 2) _`, `(oneStepExtension hT C)⁻¹` equals the zero-padded
combination `diag(L⁻¹, 0) + diag(0, R⁻¹) - diag(0, M⁻¹, 0)`. -/
theorem oneStepExtension_inv_three_term {T : ℕ} (hT : 2 ≤ T) {C : Matrix (Fin T) (Fin T) ℝ}
    (hSymm : C.IsSymm) (hL : (contigSubmatrix C 0 (T - 1) (by omega)).PosDef)
    (hR : (contigSubmatrix C 1 (T - 1) (by omega)).PosDef) (i j : Fin T) :
    (oneStepExtension hT C)⁻¹ i j =
      (if hi : i.1 < T - 1 ∧ j.1 < T - 1 then
        (contigSubmatrix C 0 (T - 1) (by omega))⁻¹ ⟨i.1, hi.1⟩ ⟨j.1, hi.2⟩ else 0) +
      (if hr : 1 ≤ i.1 ∧ 1 ≤ j.1 then
        (contigSubmatrix C 1 (T - 1) (by omega))⁻¹ ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩
      else 0) -
      (if hm : 1 ≤ i.1 ∧ i.1 < T - 1 ∧ 1 ≤ j.1 ∧ j.1 < T - 1 then
        (contigSubmatrix C 1 (T - 2) (by omega))⁻¹ ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩
      else 0) := by
  obtain ⟨k, rfl⟩ : ∃ k, T = k + 2 := ⟨T - 2, by omega⟩
  have hL' : (contigSubmatrix C 0 (k + 1) (by omega)).PosDef := hL
  have hR' : (contigSubmatrix C 1 (k + 1) (by omega)).PosDef := hR
  have hSpos : (oneStepExtension hT C).PosDef := posDef_oneStepExtension hT hSymm hL' hR'
  have hSinv := inv_fin_succ_eq_blockBorder hSpos
  have hRinv := inv_fin_succ_eq_blockBorder hR'
  obtain ⟨hz0, hz_succ, hschur⟩ := oneStep_schur_vector_identities hSymm hL' hR'
  have hSL : contigSubmatrix (oneStepExtension hT C) 0 (k + 1) (by omega) =
      contigSubmatrix C 0 (k + 1) (by omega) :=
    contigSubmatrix_oneStepExtension_left hT C (by omega)
  have hSlast : oneStepExtension hT C (Fin.last (k + 1)) (Fin.last (k + 1)) =
      C (Fin.last (k + 1)) (Fin.last (k + 1)) := by simp [Fin.last]
  have hRM : contigSubmatrix (contigSubmatrix C 1 (k + 1) (by omega)) 0 k (by omega) =
      contigSubmatrix C 1 k (by omega) := by rw [contigSubmatrix_contigSubmatrix]
  have hRv : (fun r : Fin k ↦ contigSubmatrix C 1 (k + 1) (by omega) r.castSucc (Fin.last k)) =
      fun r : Fin k ↦ C r.succ.castSucc (Fin.last (k + 1)) := by
    ext r; simp only [contigSubmatrix_apply]
    congr 1 <;> exact Fin.ext (by simp [Fin.castSucc, Fin.succ, Fin.last]; omega)
  have hRd : contigSubmatrix C 1 (k + 1) (by omega) (Fin.last k) (Fin.last k) =
      C (Fin.last (k + 1)) (Fin.last (k + 1)) := by
    simp only [contigSubmatrix_apply]; congr 1 <;> exact Fin.ext (by simp [Fin.last]; omega)
  rw [hSL, hSlast, hschur] at hSinv
  rw [hRM, hRv, hRd] at hRinv
  set L := contigSubmatrix C 0 (k + 1) (by omega)
  set R := contigSubmatrix C 1 (k + 1) (by omega)
  set M := contigSubmatrix C 1 k (by omega)
  let w : Fin (k + 1) → ℝ := fun a ↦ oneStepExtension hT C a.castSucc (Fin.last (k + 1))
  let v : Fin k → ℝ := fun r ↦ C r.succ.castSucc (Fin.last (k + 1))
  let δ := schurComplementScalar M v (C (Fin.last (k + 1)) (Fin.last (k + 1)))
  have hS_blk : (oneStepExtension hT C)⁻¹.submatrix (finSumUnitEquiv (k + 1))
      (finSumUnitEquiv (k + 1)) = blockBorder (L⁻¹ + δ⁻¹ • vecMulVec (L⁻¹ *ᵥ w) (L⁻¹ *ᵥ w))
        (-(δ⁻¹ • (L⁻¹ *ᵥ w))) δ⁻¹ := hSinv
  have hR_blk : R⁻¹.submatrix (finSumUnitEquiv k) (finSumUnitEquiv k) =
      blockBorder (M⁻¹ + δ⁻¹ • vecMulVec (M⁻¹ *ᵥ v) (M⁻¹ *ᵥ v))
        (-(δ⁻¹ • (M⁻¹ *ᵥ v))) δ⁻¹ := hRinv
  have hlast_col : ∀ a : Fin (k + 1),
      (oneStepExtension hT C)⁻¹ a.castSucc (Fin.last (k + 1)) =
        if hr : 1 ≤ (a.castSucc).1 then R⁻¹ ⟨(a.castSucc).1 - 1, by omega⟩ (Fin.last k) else 0 := by
    intro a
    have h1 := congrArg (fun X ↦ X (Sum.inl a) (Sum.inr ())) hS_blk
    simp only [submatrix_apply, finSumUnitEquiv_inl, finSumUnitEquiv_inr, blockBorder_apply_inl_inr,
      Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at h1
    cases a using Fin.cases with
    | zero =>
      rw [hz0, mul_zero, neg_zero] at h1
      simpa [Fin.castSucc] using h1
    | succ r =>
      have h2 := congrArg (fun X ↦ X (Sum.inl r) (Sum.inr ())) hR_blk
      simp only [submatrix_apply, finSumUnitEquiv_inl, finSumUnitEquiv_inr,
        blockBorder_apply_inl_inr, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at h2
      rw [congrFun hz_succ r] at h1
      have hr1 : 1 ≤ (r.succ.castSucc).1 := by simp [Fin.castSucc, Fin.succ]
      have hfin : (⟨(r.succ.castSucc).1 - 1, by omega⟩ : Fin (k + 1)) = r.castSucc :=
        Fin.ext (by simp [Fin.castSucc, Fin.succ])
      rw [dite_eq_left hr1, hfin]
      exact h1.trans h2.symm
  change (oneStepExtension hT C)⁻¹ i j =
    (if hi : i.1 < k + 1 ∧ j.1 < k + 1 then L⁻¹ ⟨i.1, hi.1⟩ ⟨j.1, hi.2⟩ else 0) +
    (if hr : 1 ≤ i.1 ∧ 1 ≤ j.1 then R⁻¹ ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩ else 0) -
    (if hm : 1 ≤ i.1 ∧ i.1 < k + 1 ∧ 1 ≤ j.1 ∧ j.1 < k + 1 then
      M⁻¹ ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩ else 0)
  induction i using Fin.lastCases with
  | last =>
    have hfin : (⟨(Fin.last (k + 1) : Fin (k + 2)).1 - 1, by omega⟩ : Fin (k + 1)) = Fin.last k :=
      Fin.ext (by simp [Fin.last])
    induction j using Fin.lastCases with
    | last =>
      have h1 := congrArg (fun X ↦ X (Sum.inr ()) (Sum.inr ())) hS_blk
      have h2 := congrArg (fun X ↦ X (Sum.inr ()) (Sum.inr ())) hR_blk
      simp only [submatrix_apply, finSumUnitEquiv_inr, blockBorder_apply_inr_inr] at h1 h2
      rw [dite_eq_right (by simp [Fin.last]), dite_eq_left (by simp [Fin.last]),
        dite_eq_right (by simp [Fin.last]), zero_add, sub_zero, hfin]
      exact h1.trans h2.symm
    | cast j' =>
      have hSinv_symm := isHermitian_iff_isSymm.mp hSpos.inv.isHermitian
      have hRinv_symm : R⁻¹.IsSymm := isHermitian_iff_isSymm.mp hR'.inv.isHermitian
      rw [hSinv_symm.apply j'.castSucc (Fin.last (k + 1)), hlast_col j']
      by_cases hj1 : 1 ≤ (j'.castSucc).1
      · rw [dite_eq_left hj1, dite_eq_right (by simp [Fin.last]),
          dite_eq_left ⟨by simp [Fin.last], hj1⟩, dite_eq_right (by simp [Fin.last]),
          zero_add, sub_zero, hfin, hRinv_symm.apply (Fin.last k)]
      · rw [dite_eq_right hj1, dite_eq_right (by simp [Fin.last]),
          dite_eq_right (fun h ↦ hj1 h.2), dite_eq_right (by simp [Fin.last]), zero_add, sub_zero]
  | cast i' =>
    induction j using Fin.lastCases with
    | last =>
      have hfin : (⟨(Fin.last (k + 1) : Fin (k + 2)).1 - 1, by omega⟩ : Fin (k + 1)) = Fin.last k :=
        Fin.ext (by simp [Fin.last])
      rw [hlast_col i']
      by_cases hi1 : 1 ≤ (i'.castSucc).1
      · rw [dite_eq_left hi1, dite_eq_right (by simp [Fin.last]),
          dite_eq_left ⟨hi1, by simp [Fin.last]⟩, dite_eq_right (by simp [Fin.last]),
          zero_add, sub_zero, hfin]
      · rw [dite_eq_right hi1, dite_eq_right (by simp [Fin.last]),
          dite_eq_right (fun h ↦ hi1 h.1), dite_eq_right (by simp [Fin.last]), zero_add, sub_zero]
    | cast j' =>
      have h1 := congrArg (fun X ↦ X (Sum.inl i') (Sum.inl j')) hS_blk
      simp only [submatrix_apply, finSumUnitEquiv_inl, blockBorder_apply_inl_inl,
        _root_.Matrix.add_apply, _root_.Matrix.smul_apply, vecMulVec_apply, smul_eq_mul] at h1
      have hc1 : (i'.castSucc).1 < k + 1 ∧ (j'.castSucc).1 < k + 1 := by simp [Fin.castSucc]; omega
      cases i' using Fin.cases with
      | zero =>
        rw [hz0, zero_mul, mul_zero, add_zero] at h1
        rw [dite_eq_left hc1, dite_eq_right (by simp [Fin.castSucc]),
          dite_eq_right (by simp [Fin.castSucc]), add_zero, sub_zero,
          show (⟨((0 : Fin (k + 1)).castSucc).1, hc1.1⟩ : Fin (k + 1)) = 0 from
            Fin.ext (by simp [Fin.castSucc]),
          show (⟨(j'.castSucc).1, hc1.2⟩ : Fin (k + 1)) = j' from
            Fin.ext (by simp [Fin.castSucc])]
        exact h1
      | succ r =>
        cases j' using Fin.cases with
        | zero =>
          rw [hz0, mul_zero, mul_zero, add_zero] at h1
          rw [dite_eq_left hc1, dite_eq_right (by simp [Fin.castSucc]),
            dite_eq_right (by simp [Fin.castSucc]), add_zero, sub_zero,
            show (⟨(r.succ.castSucc).1, hc1.1⟩ : Fin (k + 1)) = r.succ from
              Fin.ext (by simp [Fin.castSucc]),
            show (⟨((0 : Fin (k + 1)).castSucc).1, hc1.2⟩ : Fin (k + 1)) = 0 from
              Fin.ext (by simp [Fin.castSucc])]
          exact h1
        | succ s =>
          have h2 := congrArg (fun X ↦ X (Sum.inl r) (Sum.inl s)) hR_blk
          simp only [submatrix_apply, finSumUnitEquiv_inl, blockBorder_apply_inl_inl,
            _root_.Matrix.add_apply, _root_.Matrix.smul_apply, vecMulVec_apply, smul_eq_mul] at h2
          rw [congrFun hz_succ r, congrFun hz_succ s] at h1
          rw [dite_eq_left hc1, dite_eq_left (by simp [Fin.castSucc, Fin.succ]),
            dite_eq_left (by simp [Fin.castSucc, Fin.succ]),
            show (⟨(r.succ.castSucc).1, hc1.1⟩ : Fin (k + 1)) = r.succ from
              Fin.ext (by simp [Fin.castSucc]),
            show (⟨(s.succ.castSucc).1, hc1.2⟩ : Fin (k + 1)) = s.succ from
              Fin.ext (by simp [Fin.castSucc]),
            show (⟨(r.succ.castSucc).1 - 1, by omega⟩ : Fin (k + 1)) = r.castSucc from
              Fin.ext (by simp [Fin.castSucc, Fin.succ]),
            show (⟨(s.succ.castSucc).1 - 1, by omega⟩ : Fin (k + 1)) = s.castSucc from
              Fin.ext (by simp [Fin.castSucc, Fin.succ]),
            show (⟨(r.succ.castSucc).1 - 1, by simp [Fin.castSucc, Fin.succ]⟩ : Fin k) = r from
              Fin.ext (by simp [Fin.castSucc, Fin.succ]),
            show (⟨(s.succ.castSucc).1 - 1, by simp [Fin.castSucc, Fin.succ]⟩ : Fin k) = s from
              Fin.ext (by simp [Fin.castSucc, Fin.succ]),
            h1, h2]
          ring

/-- The `(0, T - 1)` entry of `(oneStepExtension hT C)⁻¹` vanishes. -/
theorem oneStepExtension_inv_corner_zero {T : ℕ} (hT : 2 ≤ T) {C : Matrix (Fin T) (Fin T) ℝ}
    (hSymm : C.IsSymm) (hL : (contigSubmatrix C 0 (T - 1) (by omega)).PosDef)
    (hR : (contigSubmatrix C 1 (T - 1) (by omega)).PosDef) :
    (oneStepExtension hT C)⁻¹ ⟨0, by omega⟩ ⟨T - 1, by omega⟩ = 0 := by
  rw [oneStepExtension_inv_three_term hT hSymm hL hR]
  simp

/-- The `(T - 1, 0)` entry of `(oneStepExtension hT C)⁻¹` vanishes. -/
theorem oneStepExtension_inv_corner_zero_symm {T : ℕ} (hT : 2 ≤ T) {C : Matrix (Fin T) (Fin T) ℝ}
    (hSymm : C.IsSymm) (hL : (contigSubmatrix C 0 (T - 1) (by omega)).PosDef)
    (hR : (contigSubmatrix C 1 (T - 1) (by omega)).PosDef) :
    (oneStepExtension hT C)⁻¹ ⟨T - 1, by omega⟩ ⟨0, by omega⟩ = 0 := by
  rw [oneStepExtension_inv_three_term hT hSymm hL hR]
  simp

/-- `(oneStepExtension hT C)⁻¹` has symmetric bandwidth `T - 2`. -/
theorem isBanded_inv_oneStepExtension {T : ℕ} (hT : 2 ≤ T) {C : Matrix (Fin T) (Fin T) ℝ}
    (hSymm : C.IsSymm) (hL : (contigSubmatrix C 0 (T - 1) (by omega)).PosDef)
    (hR : (contigSubmatrix C 1 (T - 1) (by omega)).PosDef) :
    ((oneStepExtension hT C)⁻¹).IsBanded (T - 2) (T - 2) := by
  rw [isBanded_self_iff]
  intro i j hij
  rw [gt_iff_lt, lt_abs] at hij
  have hcases : (i = ⟨0, by omega⟩ ∧ j = ⟨T - 1, by omega⟩) ∨
      (i = ⟨T - 1, by omega⟩ ∧ j = ⟨0, by omega⟩) := by
    rcases hij with h1 | h2
    · right; exact ⟨Fin.ext (by dsimp; omega), Fin.ext (by dsimp; omega)⟩
    · left; exact ⟨Fin.ext (by dsimp; omega), Fin.ext (by dsimp; omega)⟩
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact oneStepExtension_inv_corner_zero hT hSymm hL hR
  · exact oneStepExtension_inv_corner_zero_symm hT hSymm hL hR

end OneStepTheorem

/-! ### 4. Schur-complement inheritance of inverse bandwidth on contiguous submatrices -/

section SubmatrixInvBandwidth

private def revFinEquiv (n : ℕ) : Fin n ≃ Fin n where
  toFun i := ⟨n - 1 - i.1, by omega⟩
  invFun i := ⟨n - 1 - i.1, by omega⟩
  left_inv i := Fin.ext (by dsimp; omega)
  right_inv i := Fin.ext (by dsimp; omega)

private theorem isBanded_submatrix_revFinEquiv_iff {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} :
    (A.submatrix (revFinEquiv n) (revFinEquiv n)).IsBanded m m ↔ A.IsBanded m m := by
  have aux : ∀ B : Matrix (Fin n) (Fin n) ℝ, B.IsBanded m m →
      (B.submatrix (revFinEquiv n) (revFinEquiv n)).IsBanded m m := by
    intro B hB
    rw [isBanded_self_iff] at hB ⊢
    intro i j hij
    simp only [submatrix_apply]
    refine hB (revFinEquiv n i) (revFinEquiv n j) ?_
    rw [gt_iff_lt, lt_abs] at hij ⊢
    dsimp [revFinEquiv]
    omega
  refine ⟨fun h ↦ ?_, aux A⟩
  have h2 := aux _ h
  have hcomp : (revFinEquiv n ∘ revFinEquiv n : Fin n → Fin n) = id :=
    funext (revFinEquiv n).left_inv
  simpa only [submatrix_submatrix, hcomp, submatrix_id_id] using h2

private theorem isBanded_inv_contigSubmatrix_drop_last {k m : ℕ}
    {S : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} (hS : S.PosDef) (hB : (S⁻¹).IsBanded m m) :
    ((contigSubmatrix S 0 k (by omega))⁻¹).IsBanded m m := by
  let A := contigSubmatrix S 0 k (by omega)
  let u : Fin k → ℝ := fun i ↦ S i.castSucc (Fin.last k)
  let δ := schurComplementScalar A u (S (Fin.last k) (Fin.last k))
  have hSsymm : S.IsSymm := isHermitian_iff_isSymm.mp hS.isHermitian
  have hδ_pos : 0 < δ := ((posDef_fin_succ_iff hSsymm).mp hS).2
  have hSinv := inv_fin_succ_eq_blockBorder hS
  rw [isBanded_self_iff] at hB ⊢
  intro i j hij
  have h11 := congrArg (fun X ↦ X (Sum.inl i) (Sum.inl j)) hSinv
  have h12 := congrArg (fun X ↦ X (Sum.inl i) (Sum.inr ())) hSinv
  have h21 := congrArg (fun X ↦ X (Sum.inr ()) (Sum.inl j)) hSinv
  simp only [submatrix_apply, finSumUnitEquiv_inl, finSumUnitEquiv_inr,
    blockBorder_apply_inl_inl, blockBorder_apply_inl_inr, blockBorder_apply_inr_inl,
    _root_.Matrix.add_apply, _root_.Matrix.smul_apply, vecMulVec_apply, Pi.neg_apply,
    Pi.smul_apply, smul_eq_mul] at h11 h12 h21
  have hAij : A⁻¹ i j = S⁻¹ i.castSucc j.castSucc -
      δ * (S⁻¹ i.castSucc (Fin.last k) * S⁻¹ (Fin.last k) j.castSucc) := by
    change (contigSubmatrix S 0 k (by omega))⁻¹ i j = _
    rw [h11, h12, h21]
    have hδ_ne : schurComplementScalar (contigSubmatrix S 0 k (by omega))
        (fun a ↦ S a.castSucc (Fin.last k)) (S (Fin.last k) (Fin.last k)) ≠ 0 := hδ_pos.ne'
    change _ = _ - schurComplementScalar (contigSubmatrix S 0 k (by omega))
      (fun a ↦ S a.castSucc (Fin.last k)) (S (Fin.last k) (Fin.last k)) * _
    field_simp
    ring
  rw [hAij]
  have hKij : S⁻¹ i.castSucc j.castSucc = 0 :=
    hB i.castSucc j.castSucc (by simpa [Fin.castSucc] using hij)
  have hKprod : S⁻¹ i.castSucc (Fin.last k) * S⁻¹ (Fin.last k) j.castSucc = 0 := by
    rw [gt_iff_lt, lt_abs] at hij
    have hcases : (k : ℤ) - (i : ℤ) > (m : ℤ) ∨ (k : ℤ) - (j : ℤ) > (m : ℤ) := by omega
    rcases hcases with hi | hj
    · rw [hB i.castSucc (Fin.last k)
        (by rw [gt_iff_lt, lt_abs]; simp [Fin.castSucc, Fin.last]; omega), zero_mul]
    · rw [hB (Fin.last k) j.castSucc
        (by rw [gt_iff_lt, lt_abs]; simp [Fin.castSucc, Fin.last]; omega), mul_zero]
  rw [hKij, hKprod, mul_zero, sub_zero]

private theorem isBanded_inv_contigSubmatrix_drop_first {k m : ℕ}
    {S : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} (hS : S.PosDef) (hB : (S⁻¹).IsBanded m m) :
    ((contigSubmatrix S 1 k (by omega))⁻¹).IsBanded m m := by
  let e := revFinEquiv (k + 1)
  let e' := revFinEquiv k
  have hSe : (S.submatrix e e).PosDef := (submatrix_equiv_posDef_iff e).mpr hS
  have hSdet : IsUnit S.det := (isUnit_iff_isUnit_det S).mp hS.isUnit
  have hSe_inv : ((S.submatrix e e)⁻¹).IsBanded m m := by
    rw [submatrix_equiv_inv hSdet e]
    exact isBanded_submatrix_revFinEquiv_iff.mpr hB
  have hdrop := isBanded_inv_contigSubmatrix_drop_last hSe hSe_inv
  have heq : (contigSubmatrix S 1 k (by omega)).submatrix e' e' =
      contigSubmatrix (S.submatrix e e) 0 k (by omega) := by
    ext a b
    simp only [submatrix_apply, contigSubmatrix_apply, e, e', revFinEquiv]
    congr 1 <;> exact Fin.ext (by dsimp; omega)
  have h1pos : (contigSubmatrix S 1 k (by omega)).PosDef := PosDef.contigSubmatrix hS 1 k (by omega)
  have h1det : IsUnit (contigSubmatrix S 1 k (by omega)).det :=
    (isUnit_iff_isUnit_det _).mp h1pos.isUnit
  rw [← heq, submatrix_equiv_inv h1det e', isBanded_submatrix_revFinEquiv_iff] at hdrop
  exact hdrop

/-- **Schur-complement submatrix inverse bandwidth inheritance**: if `S : Matrix (Fin T) (Fin T) ℝ`
is positive definite and `S⁻¹` is `(m, m)`-banded, then for every contiguous principal submatrix
`contigSubmatrix S s len h`, its inverse `(contigSubmatrix S s len h)⁻¹` is also `(m, m)`-banded.
-/
theorem PosDef.isBanded_inv_contigSubmatrix {T m : ℕ} {S : Matrix (Fin T) (Fin T) ℝ}
    (hS : S.PosDef) (hB : (S⁻¹).IsBanded m m) (s len : ℕ) (h : s + len ≤ T) :
    ((PaperLib.Matrix.contigSubmatrix S s len h)⁻¹).IsBanded m m := by
  induction T generalizing s len with
  | zero =>
    have hlen : len = 0 := by omega
    subst hlen
    exact isBanded_of_le _ (by omega)
  | succ k ih =>
    by_cases hfull : len = k + 1
    · subst hfull
      have hs0 : s = 0 := by omega
      subst hs0
      simpa using hB
    · by_cases hleft : s + len ≤ k
      · have heq : PaperLib.Matrix.contigSubmatrix S s len h =
            PaperLib.Matrix.contigSubmatrix
              (PaperLib.Matrix.contigSubmatrix S 0 k (by omega)) s len hleft := by
          rw [contigSubmatrix_contigSubmatrix]; congr 2; exact (Nat.zero_add s).symm
        rw [heq]
        exact ih (PosDef.contigSubmatrix hS 0 k (by omega))
          (isBanded_inv_contigSubmatrix_drop_last hS hB) s len hleft
      · have hright : (s - 1) + len ≤ k := by omega
        have heq : PaperLib.Matrix.contigSubmatrix S s len h =
            PaperLib.Matrix.contigSubmatrix
              (PaperLib.Matrix.contigSubmatrix S 1 k (by omega)) (s - 1) len hright := by
          rw [contigSubmatrix_contigSubmatrix]; congr 2; omega
        rw [heq]
        exact ih (PosDef.contigSubmatrix hS 1 k (by omega))
          (isBanded_inv_contigSubmatrix_drop_first hS hB) (s - 1) len hright

/-- **Inverse-bandwidth preservation under one-step completion**: if `C` is symmetric, both
`L = contigSubmatrix C 0 (T - 1) _` and `R = contigSubmatrix C 1 (T - 1) _` are positive definite,
and both `L⁻¹` and `R⁻¹` are `(m, m)`-banded, then `(oneStepExtension hT C)⁻¹` is `(m, m)`-banded.
-/
theorem isBanded_inv_oneStepExtension_of_isBanded {T m : ℕ} (hT : 2 ≤ T)
    {C : Matrix (Fin T) (Fin T) ℝ} (hSymm : C.IsSymm)
    (hL : (contigSubmatrix C 0 (T - 1) (by omega)).PosDef)
    (hR : (contigSubmatrix C 1 (T - 1) (by omega)).PosDef)
    (hBL : ((contigSubmatrix C 0 (T - 1) (by omega))⁻¹).IsBanded m m)
    (hBR : ((contigSubmatrix C 1 (T - 1) (by omega))⁻¹).IsBanded m m) :
    ((oneStepExtension hT C)⁻¹).IsBanded m m := by
  have hBM : ((contigSubmatrix C 1 (T - 2) (by omega))⁻¹).IsBanded m m := by
    have hML : contigSubmatrix C 1 (T - 2) (by omega) =
        contigSubmatrix (contigSubmatrix C 0 (T - 1) (by omega)) 1 (T - 2) (by omega) := by
      rw [contigSubmatrix_contigSubmatrix]
    rw [hML]
    exact PosDef.isBanded_inv_contigSubmatrix hL hBL 1 (T - 2) (by omega)
  rw [isBanded_self_iff] at hBL hBR hBM ⊢
  intro i j hij
  rw [oneStepExtension_inv_three_term hT hSymm hL hR]
  have h1 : (if hi : i.1 < T - 1 ∧ j.1 < T - 1 then
      (contigSubmatrix C 0 (T - 1) (by omega))⁻¹ ⟨i.1, hi.1⟩ ⟨j.1, hi.2⟩ else 0) = 0 := by
    split_ifs with hi; exacts [hBL ⟨i.1, hi.1⟩ ⟨j.1, hi.2⟩ hij, rfl]
  have h2 : (if hr : 1 ≤ i.1 ∧ 1 ≤ j.1 then
      (contigSubmatrix C 1 (T - 1) (by omega))⁻¹ ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩
        else 0) = 0 := by
    split_ifs with hr
    · exact hBR ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩
        (by rw [gt_iff_lt, lt_abs] at hij ⊢; dsimp; omega)
    · rfl
  have h3 : (if hm : 1 ≤ i.1 ∧ i.1 < T - 1 ∧ 1 ≤ j.1 ∧ j.1 < T - 1 then
      (contigSubmatrix C 1 (T - 2) (by omega))⁻¹ ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩
        else 0) = 0 := by
    split_ifs with hm
    · exact hBM ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩
        (by rw [gt_iff_lt, lt_abs] at hij ⊢; dsimp; omega)
    · rfl
  rw [h1, h2, h3]; ring

end SubmatrixInvBandwidth

/-! ### 5. Strict log-determinant optimality and corner uniqueness -/

section OptimalityAndUniqueness

/-- `oneStepExtension hT C` maximizes `Real.log S.det` over all positive-definite matrices `S`
agreeing with `C` on the `(T - 2)`-band. -/
theorem log_det_le_oneStepExtension {T : ℕ} (hT : 2 ≤ T) {C S : Matrix (Fin T) (Fin T) ℝ}
    (hSymm : C.IsSymm) (hL : (contigSubmatrix C 0 (T - 1) (by omega)).PosDef)
    (hR : (contigSubmatrix C 1 (T - 1) (by omega)).PosDef)
    (hS : S.PosDef) (hAg : AgreesOnBand S C (T - 2)) :
    Real.log S.det ≤ Real.log (oneStepExtension hT C).det :=
  PosDef.log_det_le_of_isBanded_inv (posDef_oneStepExtension hT hSymm hL hR) hS
    (isBanded_inv_oneStepExtension hT hSymm hL hR)
    (hAg.trans (agreesOnBand_oneStepExtension hT C).symm)

/-- Equality `Real.log S.det = Real.log (oneStepExtension hT C).det` on the `(T - 2)`-band fiber
holds if and only if `S = oneStepExtension hT C`. -/
theorem log_det_eq_oneStepExtension_iff {T : ℕ} (hT : 2 ≤ T) {C S : Matrix (Fin T) (Fin T) ℝ}
    (hSymm : C.IsSymm) (hL : (contigSubmatrix C 0 (T - 1) (by omega)).PosDef)
    (hR : (contigSubmatrix C 1 (T - 1) (by omega)).PosDef)
    (hS : S.PosDef) (hAg : AgreesOnBand S C (T - 2)) :
    Real.log S.det = Real.log (oneStepExtension hT C).det ↔ S = oneStepExtension hT C :=
  PosDef.log_det_eq_iff_of_isBanded_inv (posDef_oneStepExtension hT hSymm hL hR) hS
    (isBanded_inv_oneStepExtension hT hSymm hL hR)
    (hAg.trans (agreesOnBand_oneStepExtension hT C).symm)

/-- Strict log-determinant inequality for any positive-definite `(T - 2)`-band completion
`S ≠ oneStepExtension hT C`. -/
theorem log_det_lt_oneStepExtension_of_ne {T : ℕ} (hT : 2 ≤ T) {C S : Matrix (Fin T) (Fin T) ℝ}
    (hSymm : C.IsSymm) (hL : (contigSubmatrix C 0 (T - 1) (by omega)).PosDef)
    (hR : (contigSubmatrix C 1 (T - 1) (by omega)).PosDef)
    (hS : S.PosDef) (hAg : AgreesOnBand S C (T - 2)) (hne : S ≠ oneStepExtension hT C) :
    Real.log S.det < Real.log (oneStepExtension hT C).det :=
  PosDef.log_det_lt_of_isBanded_inv_of_ne (posDef_oneStepExtension hT hSymm hL hR) hS
    (isBanded_inv_oneStepExtension hT hSymm hL hR)
    (hAg.trans (agreesOnBand_oneStepExtension hT C).symm) hne

/-- **Uniqueness of the one-step extension by vanishing inverse corner**: if `S` is positive
definite, agrees with `C` on the `(T - 2)`-band, and satisfies `(S⁻¹)_{0, T - 1} = 0`, then
`S = oneStepExtension hT C`. -/
theorem eq_oneStepExtension_of_inv_corner_zero {T : ℕ} (hT : 2 ≤ T)
    {C S : Matrix (Fin T) (Fin T) ℝ} (hS : S.PosDef) (hAg : AgreesOnBand S C (T - 2))
    (hCorner : S⁻¹ ⟨0, by omega⟩ ⟨T - 1, by omega⟩ = 0) :
    S = oneStepExtension hT C := by
  have hSsymm : S.IsSymm := isHermitian_iff_isSymm.mp hS.isHermitian
  have hSinv_symm : (S⁻¹).IsSymm := isHermitian_iff_isSymm.mp hS.inv.isHermitian
  have hSB : (S⁻¹).IsBanded (T - 2) (T - 2) := by
    rw [isBanded_self_iff]
    intro i j hij
    rw [gt_iff_lt, lt_abs] at hij
    rcases hij with h1 | h2
    · have hi : i = ⟨T - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hj : j = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hi, hj, hSinv_symm.apply ⟨0, by omega⟩ ⟨T - 1, by omega⟩, hCorner]
    · have hi : i = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
      have hj : j = ⟨T - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hi, hj, hCorner]
  have hSL := PosDef.contigSubmatrix hS 0 (T - 1) (by omega)
  have hSR := PosDef.contigSubmatrix hS 1 (T - 1) (by omega)
  have hEqS : S = oneStepExtension hT S :=
    PosDef.eq_of_isBanded_inv_of_agreesOnBand hS (posDef_oneStepExtension hT hSsymm hSL hSR) hSB
      (isBanded_inv_oneStepExtension hT hSsymm hSL hSR)
      (agreesOnBand_oneStepExtension hT S).symm
  rwa [oneStepExtension_congr_of_agreesOnBand hT hAg] at hEqS

/-- If `S` is positive definite, agrees with `C` on the `(T - 2)`-band, and satisfies
`(S⁻¹)_{0, T - 1} = 0`, then its `(0, T - 1)` corner equals `oneStepCorner hT C`. -/
theorem corner_eq_oneStepCorner_of_inv_corner_zero {T : ℕ} (hT : 2 ≤ T)
    {C S : Matrix (Fin T) (Fin T) ℝ} (hS : S.PosDef) (hAg : AgreesOnBand S C (T - 2))
    (hCorner : S⁻¹ ⟨0, by omega⟩ ⟨T - 1, by omega⟩ = 0) :
    S ⟨0, by omega⟩ ⟨T - 1, by omega⟩ = oneStepCorner hT C := by
  have hEq := eq_oneStepExtension_of_inv_corner_zero hT hS hAg hCorner
  conv_lhs => rw [hEq]
  exact oneStepExtension_apply_zero_last hT C

/-- Characterization of `oneStepExtension hT C` on the positive-definite `(T - 2)`-band fiber by
vanishing of the `(0, T - 1)` inverse entry. -/
theorem eq_oneStepExtension_iff_inv_corner_zero {T : ℕ} (hT : 2 ≤ T)
    {C S : Matrix (Fin T) (Fin T) ℝ} (hSymm : C.IsSymm)
    (hL : (contigSubmatrix C 0 (T - 1) (by omega)).PosDef)
    (hR : (contigSubmatrix C 1 (T - 1) (by omega)).PosDef)
    (hS : S.PosDef) (hAg : AgreesOnBand S C (T - 2)) :
    S⁻¹ ⟨0, by omega⟩ ⟨T - 1, by omega⟩ = 0 ↔ S = oneStepExtension hT C :=
  ⟨eq_oneStepExtension_of_inv_corner_zero hT hS hAg,
    fun h ↦ h ▸ oneStepExtension_inv_corner_zero hT hSymm hL hR⟩

end OptimalityAndUniqueness

/-! ### 6. Unboundedness below of `log det` on nontrivial band fibers -/

section LogDetUnboundedBelow

/-- **Unboundedness below of `Real.log S.det` on nontrivial positive-definite band fibers**: when
`m + 2 ≤ T` and there exists a positive-definite `S₀` agreeing with `C` on the `m`-band, for every
real bound `B : ℝ` there exists a positive-definite `S` agreeing with `C` on the `m`-band with
`Real.log S.det < B`. -/
theorem exists_posDef_agreesOnBand_log_det_lt {T m : ℕ} (hm : m + 2 ≤ T)
    {C S₀ : Matrix (Fin T) (Fin T) ℝ} (hS₀ : S₀.PosDef) (hAg : AgreesOnBand S₀ C m) (B : ℝ) :
    ∃ S : Matrix (Fin T) (Fin T) ℝ, S.PosDef ∧ AgreesOnBand S C m ∧ Real.log S.det < B := by
  obtain ⟨k, rfl⟩ : ∃ k, T = k + 2 := ⟨T - 2, by omega⟩
  have hS₀symm : S₀.IsSymm := isHermitian_iff_isSymm.mp hS₀.isHermitian
  let L₀ := contigSubmatrix S₀ 0 (k + 1) (by omega)
  let w₀ : Fin (k + 1) → ℝ := fun i ↦ S₀ i.castSucc (Fin.last (k + 1))
  let d₀ : ℝ := S₀ (Fin.last (k + 1)) (Fin.last (k + 1))
  obtain ⟨hL₀, hs₀_pos⟩ := (posDef_fin_succ_iff hS₀symm).mp hS₀
  let s₀ : ℝ := schurComplementScalar L₀ w₀ d₀
  change 0 < s₀ at hs₀_pos
  let e₀ : Fin (k + 1) → ℝ := Pi.single 0 1
  let α : ℝ := e₀ ⬝ᵥ (L₀⁻¹ *ᵥ e₀)
  let β : ℝ := e₀ ⬝ᵥ (L₀⁻¹ *ᵥ w₀)
  have hα_pos : 0 < α := by simpa [α, e₀, mulVec_single_one] using (hL₀.inv.diag_pos (i := 0))
  have hL₀inv_symm : (L₀⁻¹).IsSymm := isHermitian_iff_isSymm.mp hL₀.inv.isHermitian
  have hw_e : w₀ ⬝ᵥ (L₀⁻¹ *ᵥ e₀) = β := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hL₀inv_symm.eq, dotProduct_comm]
  let M₀ : ℝ := s₀ + β ^ 2 / α
  have hM₀_ge : s₀ ≤ M₀ := le_add_of_nonneg_right (div_nonneg (sq_nonneg β) hα_pos.le)
  have hdetL₀_pos : 0 < L₀.det := hL₀.det_pos
  let ε : ℝ := min (s₀ / 2) (Real.exp B / (2 * L₀.det))
  have hε_pos : 0 < ε :=
    lt_min (half_pos hs₀_pos) (div_pos (Real.exp_pos B) (mul_pos zero_lt_two hdetL₀_pos))
  have hε_lt_M₀ : ε < M₀ :=
    lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le (half_lt_self hs₀_pos) hM₀_ge)
  have hrad_nonneg : 0 ≤ (M₀ - ε) / α := div_nonneg (sub_nonneg.mpr hε_lt_M₀.le) hα_pos.le
  let t : ℝ := -(β / α) + Real.sqrt ((M₀ - ε) / α)
  let St : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ :=
    fun i j ↦
      if (i.1 = 0 ∧ j.1 = k + 1) ∨ (i.1 = k + 1 ∧ j.1 = 0) then S₀ i j + t else S₀ i j
  have hSt_symm : St.IsSymm := by
    rw [_root_.Matrix.IsSymm.ext_iff]
    intro i j
    simp only [St]
    split_ifs <;> first | omega | simp [hS₀symm.apply i j]
  have hSt_ag : AgreesOnBand St C m := by
    refine AgreesOnBand.trans (fun i j hij ↦ ?_) hAg
    rw [abs_le] at hij
    dsimp only [St]
    rw [ite_eq_right (by omega)]
  have hSt_L : contigSubmatrix St 0 (k + 1) (by omega) = L₀ := by
    ext i j
    simp only [contigSubmatrix_apply, L₀]
    dsimp only [St]
    rw [ite_eq_right (by omega)]
  have hSt_w : (fun i : Fin (k + 1) ↦ St i.castSucc (Fin.last (k + 1))) = w₀ + t • e₀ := by
    ext i
    cases i using Fin.cases with
    | zero =>
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e₀, Pi.single_eq_same, mul_one, w₀]
      dsimp only [St]
      rw [ite_eq_left (by simp [Fin.last, Fin.castSucc])]
    | succ r =>
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e₀,
        Pi.single_eq_of_ne (Fin.succ_ne_zero r), mul_zero, add_zero, w₀]
      dsimp only [St]
      rw [ite_eq_right (by simp [Fin.last, Fin.castSucc, Fin.succ])]
  have hSt_d : St (Fin.last (k + 1)) (Fin.last (k + 1)) = d₀ := by
    dsimp only [St, d₀]
    rw [ite_eq_right (by simp [Fin.last])]
  have hschur_eq : schurComplementScalar L₀ (w₀ + t • e₀) d₀ = ε := by
    rw [schurComplementScalar_def, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
      dotProduct_add, smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hw_e]
    change d₀ - ((w₀ ⬝ᵥ (L₀⁻¹ *ᵥ w₀) + t * β) + (t * β + t * (t * α))) = ε
    have hs0_def : s₀ = d₀ - w₀ ⬝ᵥ (L₀⁻¹ *ᵥ w₀) := rfl
    have hsq : (t + β / α) ^ 2 = (M₀ - ε) / α := by
      have htsub : t + β / α = Real.sqrt ((M₀ - ε) / α) := by simp [t]
      rw [htsub, Real.sq_sqrt hrad_nonneg]
    have hquad : s₀ - 2 * β * t - α * t ^ 2 = M₀ - α * (t + β / α) ^ 2 := by
      have hα_ne : α ≠ 0 := hα_pos.ne'
      dsimp [M₀]; field_simp; ring
    have hval : M₀ - α * ((M₀ - ε) / α) = ε := by
      have hα_ne : α ≠ 0 := hα_pos.ne'
      field_simp; ring
    linarith [hs0_def, hquad, hsq ▸ hval]
  have hSt_pos : St.PosDef := by
    rw [posDef_fin_succ_iff hSt_symm, hSt_L, hSt_w, hSt_d, hschur_eq]
    exact ⟨hL₀, hε_pos⟩
  have hL₀det_unit : IsUnit L₀.det := (isUnit_iff_isUnit_det L₀).mp hL₀.isUnit
  have hSt_det : St.det = L₀.det * ε := by
    rw [det_fin_succ_eq_mul_schur hSt_symm (hSt_L ▸ hL₀det_unit), hSt_L, hSt_w, hSt_d, hschur_eq]
  have hdet_lt : St.det < Real.exp B := by
    rw [hSt_det]
    have hle : L₀.det * ε ≤ L₀.det * (Real.exp B / (2 * L₀.det)) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hdetL₀_pos.le
    have hhalf : L₀.det * (Real.exp B / (2 * L₀.det)) = Real.exp B / 2 := by
      have hne : L₀.det ≠ 0 := hdetL₀_pos.ne'
      field_simp
    linarith [Real.exp_pos B]
  exact ⟨St, hSt_pos, hSt_ag,
    (Real.log_lt_log hSt_pos.det_pos hdet_lt).trans_eq (Real.log_exp B)⟩

end LogDetUnboundedBelow

end PaperLib.Matrix
