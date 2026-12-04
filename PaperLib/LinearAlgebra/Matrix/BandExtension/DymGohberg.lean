module

public import PaperLib.LinearAlgebra.Matrix.BandExtension.OneStep

/-!
# The Dym–Gohberg Band Completion Theorem and Recursive Submatrix Characterization

Recursive construction, existence criterion, maximum-entropy characterization, recursive submatrix
characterization, and concrete `3 × 3` benchmarks for positive-definite band completions on
`Matrix (Fin T) (Fin T) ℝ`, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Gluing operator and recursive band extension**: `PaperLib.Matrix.bandGlue` and
   `PaperLib.Matrix.bandExtension` (`Σ_ME(C, m)`), returning `C` when `T ≤ m + 1` and recursively
   gluing the `m`-band extensions of the leading and trailing `(T - 1) × (T - 1)` submatrices via
   `PaperLib.Matrix.oneStepExtension` when `m + 2 ≤ T`.
2. **Dym–Gohberg band completion theorem**: for `m < T` and symmetric
   `C : Matrix (Fin T) (Fin T) ℝ`, a positive-definite `m`-band completion exists if and only if
   every contiguous `(m + 1) × (m + 1)` principal submatrix
   `PaperLib.Matrix.contigSubmatrix C t (m + 1) ht` is positive definite. Under this condition,
   `bandExtension C m` is positive definite, agrees with `C` on the `m`-band, has `(m, m)`-banded
   inverse, and is both the unique positive-definite `m`-band completion with `(m, m)`-banded
   inverse and the unique global maximizer of `Real.log S.det` on the positive-definite `m`-band
   fiber.
3. **Gohberg–Goldberg–Kaashoek recursive submatrix characterization**: every contiguous principal
   submatrix of `bandExtension C m` of order `len ≥ m + 2` is fixed by `oneStepExtension`;
   conversely, for any positive-definite `K : Matrix (Fin T) (Fin T) ℝ` (`m < T`),
   `(K⁻¹).IsBanded m m` is equivalent both to
   `contigSubmatrix K s len hs = oneStepExtension _ (contigSubmatrix K s len hs)` for all
   `m + 2 ≤ len` and `s + len ≤ T`, and to `K = bandExtension K m`.
4. **Concrete `3 × 3` (`m = 1`) positive and sharpness witnesses**: explicit indefinite symmetric
   `3 × 3` input `PaperLib.Matrix.bandPosWitnessInput` repaired by `bandExtension · 1` to
   `PaperLib.Matrix.bandPosWitnessCompletion` with tridiagonal inverse
   `PaperLib.Matrix.bandPosWitnessInv`, and explicit symmetric `3 × 3` witness
   `PaperLib.Matrix.bandSharpnessWitness` with positive diagonal and positive-definite leading
   `2 × 2` block admitting no positive-definite `1`-band completion.

## Main definitions

- `PaperLib.Matrix.bandGlue`
- `PaperLib.Matrix.bandExtension`
- `PaperLib.Matrix.bandPosWitnessInput`
- `PaperLib.Matrix.bandPosWitnessCompletion`
- `PaperLib.Matrix.bandPosWitnessInv`
- `PaperLib.Matrix.bandSharpnessWitness`

## Main results

- `PaperLib.Matrix.bandGlue_def`, `PaperLib.Matrix.bandGlue_apply`,
  `PaperLib.Matrix.contigSubmatrix_bandGlue_left`,
  `PaperLib.Matrix.contigSubmatrix_bandGlue_right`, `PaperLib.Matrix.isSymm_bandGlue`,
  `PaperLib.Matrix.agreesOnBand_bandGlue`, `PaperLib.Matrix.bandExtension_def`,
  `PaperLib.Matrix.bandExtension_of_le`, `PaperLib.Matrix.bandExtension_of_ge`.
- `PaperLib.Matrix.exists_posDef_agreesOnBand_iff`, `PaperLib.Matrix.posDef_bandExtension`,
  `PaperLib.Matrix.agreesOnBand_bandExtension`, `PaperLib.Matrix.isBanded_inv_bandExtension`,
  `PaperLib.Matrix.eq_bandExtension_of_isBanded_inv`, `PaperLib.Matrix.log_det_le_bandExtension`,
  `PaperLib.Matrix.eq_bandExtension_iff_log_det_eq`,
  `PaperLib.Matrix.eq_bandExtension_iff_log_det_max`,
  `PaperLib.Matrix.log_det_lt_bandExtension_of_ne`.
- `PaperLib.Matrix.contigSubmatrix_bandExtension_eq_oneStepExtension`,
  `PaperLib.Matrix.PosDef.isBanded_inv_iff_contigSubmatrix_eq_oneStepExtension`,
  `PaperLib.Matrix.PosDef.isBanded_inv_iff_eq_bandExtension`,
  `PaperLib.Matrix.PosDef.eq_bandExtension_iff_contigSubmatrix_eq_oneStepExtension`.
- `PaperLib.Matrix.not_posDef_bandPosWitnessInput`,
  `PaperLib.Matrix.posDef_contigSubmatrix_bandPosWitnessInput`,
  `PaperLib.Matrix.bandExtension_bandPosWitnessInput`,
  `PaperLib.Matrix.inv_bandExtension_bandPosWitnessInput`,
  `PaperLib.Matrix.oneStepCorner_bandPosWitnessInput`,
  `PaperLib.Matrix.posDef_diag_and_leading_bandSharpnessWitness`,
  `PaperLib.Matrix.not_exists_posDef_agreesOnBand_bandSharpnessWitness`.

## References

* H. Dym and I. Gohberg, *Extensions of band matrices with band inverses*, Linear Algebra and its
  Applications 36 (1981), 1–24, doi:10.1016/0024-3795(81)90215-9.
* R. Grone, C. R. Johnson, E. M. Sá, and H. Wolkowicz, *Positive definite completions of partial
  Hermitian matrices*, Linear Algebra and its Applications 58 (1984), 109–124,
  doi:10.1016/0024-3795(84)90207-6.
* I. Gohberg, S. Goldberg, and M. A. Kaashoek, *Classes of Linear Operators. Vol. I*, Operator
  Theory: Advances and Applications 49, Birkhäuser, Basel, 1990,
  doi:10.1007/978-3-0348-7509-7.
* I. Gohberg, S. Goldberg, and M. A. Kaashoek, *Classes of Linear Operators. Vol. II*, Operator
  Theory: Advances and Applications 63, Birkhäuser, Basel, 1993,
  doi:10.1007/978-3-0348-8558-4.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Overlapping block gluing and recursive `bandExtension` -/

section Construction

/-- Glues a leading `(T - 1) × (T - 1)` matrix `L'` and a trailing `(T - 1) × (T - 1)` matrix `R'`
(`2 ≤ T`) into a `T × T` matrix, placing `0` at the `(0, T - 1)` and `(T - 1, 0)` corners. -/
@[expose]
def bandGlue {T : ℕ} (hT : 2 ≤ T) (L' R' : Matrix (Fin (T - 1)) (Fin (T - 1)) ℝ) :
    Matrix (Fin T) (Fin T) ℝ :=
  fun i j ↦
    if hi : i.1 < T - 1 ∧ j.1 < T - 1 then
      L' ⟨i.1, hi.1⟩ ⟨j.1, hi.2⟩
    else if hr : 1 ≤ i.1 ∧ 1 ≤ j.1 then
      R' ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩
    else
      0

theorem bandGlue_def {T : ℕ} (hT : 2 ≤ T) (L' R' : Matrix (Fin (T - 1)) (Fin (T - 1)) ℝ) :
    bandGlue hT L' R' =
      fun i j ↦
        if hi : i.1 < T - 1 ∧ j.1 < T - 1 then
          L' ⟨i.1, hi.1⟩ ⟨j.1, hi.2⟩
        else if hr : 1 ≤ i.1 ∧ 1 ≤ j.1 then
          R' ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩
        else
          0 :=
  rfl

@[simp, grind =]
theorem bandGlue_apply {T : ℕ} (hT : 2 ≤ T) (L' R' : Matrix (Fin (T - 1)) (Fin (T - 1)) ℝ)
    (i j : Fin T) :
    bandGlue hT L' R' i j =
      if hi : i.1 < T - 1 ∧ j.1 < T - 1 then
        L' ⟨i.1, hi.1⟩ ⟨j.1, hi.2⟩
      else if hr : 1 ≤ i.1 ∧ 1 ≤ j.1 then
        R' ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩
      else
        0 :=
  rfl

@[simp]
theorem contigSubmatrix_bandGlue_left {T : ℕ} (hT : 2 ≤ T)
    (L' R' : Matrix (Fin (T - 1)) (Fin (T - 1)) ℝ) (h : 0 + (T - 1) ≤ T) :
    contigSubmatrix (bandGlue hT L' R') 0 (T - 1) h = L' := by
  ext i j
  simp only [contigSubmatrix_apply, bandGlue_apply]
  rw [dite_eq_left (by omega)]
  congr 1 <;> exact Fin.ext (by simp)

/-- When `L'` and `R'` agree on their central `(T - 2) × (T - 2)` overlap, the trailing
`(T - 1) × (T - 1)` submatrix of `bandGlue hT L' R'` equals `R'`. -/
theorem contigSubmatrix_bandGlue_right {T : ℕ} (hT : 2 ≤ T)
    {L' R' : Matrix (Fin (T - 1)) (Fin (T - 1)) ℝ}
    (hOverlap : contigSubmatrix L' 1 (T - 2) (by omega) =
      contigSubmatrix R' 0 (T - 2) (by omega))
    (h : 1 + (T - 1) ≤ T) :
    contigSubmatrix (bandGlue hT L' R') 1 (T - 1) h = R' := by
  ext i j
  simp only [contigSubmatrix_apply, bandGlue_apply]
  by_cases hi : (⟨1 + i.1, by omega⟩ : Fin T).1 < T - 1 ∧
      (⟨1 + j.1, by omega⟩ : Fin T).1 < T - 1
  · rw [dite_eq_left hi]
    have heq := congrFun (congrFun hOverlap ⟨i.1, by dsimp at hi; omega⟩)
      ⟨j.1, by dsimp at hi; omega⟩
    simp only [contigSubmatrix_apply] at heq
    refine (?_ : L' _ _ = L' ⟨1 + i.1, _⟩ ⟨1 + j.1, _⟩).trans
      (heq.trans (?_ : R' ⟨0 + i.1, _⟩ ⟨0 + j.1, _⟩ = R' i j))
    · rfl
    · congr 1 <;> exact Fin.ext (by simp)
  · rw [dite_eq_right hi, dite_eq_left (by omega)]
    congr 1 <;> exact Fin.ext (by dsimp; omega)

/-- Gluing symmetric `(T - 1) × (T - 1)` matrices yields a symmetric `T × T` matrix. -/
theorem isSymm_bandGlue {T : ℕ} (hT : 2 ≤ T) {L' R' : Matrix (Fin (T - 1)) (Fin (T - 1)) ℝ}
    (hL : L'.IsSymm) (hR : R'.IsSymm) :
    (bandGlue hT L' R').IsSymm := by
  rw [IsSymm.ext_iff]
  intro i j
  simp only [bandGlue_apply]
  by_cases h1 : j.1 < T - 1 ∧ i.1 < T - 1
  · have h1' : i.1 < T - 1 ∧ j.1 < T - 1 := ⟨h1.2, h1.1⟩
    rw [dite_eq_left h1, dite_eq_left h1', hL.apply]
  · have h1' : ¬(i.1 < T - 1 ∧ j.1 < T - 1) := fun h ↦ h1 ⟨h.2, h.1⟩
    rw [dite_eq_right h1, dite_eq_right h1']
    by_cases h2 : 1 ≤ j.1 ∧ 1 ≤ i.1
    · have h2' : 1 ≤ i.1 ∧ 1 ≤ j.1 := ⟨h2.2, h2.1⟩
      rw [dite_eq_left h2, dite_eq_left h2', hR.apply]
    · have h2' : ¬(1 ≤ i.1 ∧ 1 ≤ j.1) := fun h ↦ h2 ⟨h.2, h.1⟩
      rw [dite_eq_right h2, dite_eq_right h2']

/-- If `m + 2 ≤ T` and `L'`, `R'` agree on the `m`-band with the leading and trailing
`(T - 1) × (T - 1)` submatrices of `C`, then `bandGlue` agrees with `C` on the `m`-band. -/
theorem agreesOnBand_bandGlue {T m : ℕ} (hm : m + 2 ≤ T) {C : Matrix (Fin T) (Fin T) ℝ}
    {L' R' : Matrix (Fin (T - 1)) (Fin (T - 1)) ℝ}
    (hLag : AgreesOnBand L' (contigSubmatrix C 0 (T - 1) (by omega)) m)
    (hRag : AgreesOnBand R' (contigSubmatrix C 1 (T - 1) (by omega)) m) :
    AgreesOnBand (bandGlue (by omega) L' R') C m := by
  intro i j hij
  rw [bandGlue_apply]
  by_cases h1 : i.1 < T - 1 ∧ j.1 < T - 1
  · rw [dite_eq_left h1]
    have heq := hLag ⟨i.1, h1.1⟩ ⟨j.1, h1.2⟩ hij
    simp only [contigSubmatrix_apply] at heq
    refine heq.trans ?_
    congr 1 <;> exact Fin.ext (by simp)
  · rw [abs_le] at hij
    have h2 : 1 ≤ i.1 ∧ 1 ≤ j.1 := by omega
    rw [dite_eq_right h1, dite_eq_left h2]
    have heq := hRag ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩ (by rw [abs_le]; dsimp; omega)
    simp only [contigSubmatrix_apply] at heq
    refine heq.trans ?_
    congr 1 <;> exact Fin.ext (by dsimp; omega)

/-- Recursive Dym–Gohberg maximum-entropy `m`-band extension `Σ_ME(C, m)`: returns `C` when
`T ≤ m + 1`, and applies `oneStepExtension` to the glued `m`-band extensions of the leading and
trailing `(T - 1) × (T - 1)` submatrices when `m + 2 ≤ T`. -/
@[expose]
noncomputable def bandExtension {T : ℕ} (C : Matrix (Fin T) (Fin T) ℝ) (m : ℕ) :
    Matrix (Fin T) (Fin T) ℝ :=
  if hm : m + 2 ≤ T then
    oneStepExtension (by omega)
      (bandGlue (by omega)
        (bandExtension (contigSubmatrix C 0 (T - 1) (by omega)) m)
        (bandExtension (contigSubmatrix C 1 (T - 1) (by omega)) m))
  else
    C
termination_by T
decreasing_by all_goals omega

theorem bandExtension_def {T : ℕ} (C : Matrix (Fin T) (Fin T) ℝ) (m : ℕ) :
    bandExtension C m =
      if hm : m + 2 ≤ T then
        oneStepExtension (by omega)
          (bandGlue (by omega)
            (bandExtension (contigSubmatrix C 0 (T - 1) (by omega)) m)
            (bandExtension (contigSubmatrix C 1 (T - 1) (by omega)) m))
      else
        C := by
  rw [bandExtension]

/-- When `T ≤ m + 1`, `bandExtension C m = C`. -/
theorem bandExtension_of_le {T m : ℕ} (C : Matrix (Fin T) (Fin T) ℝ) (hT : T ≤ m + 1) :
    bandExtension C m = C := by
  rw [bandExtension_def, dite_eq_right (by omega)]

/-- When `m + 2 ≤ T`, `bandExtension C m` unfolds to `oneStepExtension` of the glued recursive
extensions. -/
theorem bandExtension_of_ge {T m : ℕ} (C : Matrix (Fin T) (Fin T) ℝ) (hm : m + 2 ≤ T) :
    bandExtension C m =
      oneStepExtension (by omega)
        (bandGlue (by omega)
          (bandExtension (contigSubmatrix C 0 (T - 1) (by omega)) m)
          (bandExtension (contigSubmatrix C 1 (T - 1) (by omega)) m)) := by
  rw [bandExtension_def, dite_eq_left hm]

end Construction

/-! ### 2. The Dym–Gohberg band completion theorem -/

section DymGohbergTheorem

private theorem bandExtension_core {T m : ℕ} (hm : m < T) {C : Matrix (Fin T) (Fin T) ℝ}
    (hSymm : C.IsSymm)
    (hBlocks : ∀ t : ℕ, (ht : t + (m + 1) ≤ T) → (contigSubmatrix C t (m + 1) ht).PosDef) :
    (bandExtension C m).PosDef ∧
      AgreesOnBand (bandExtension C m) C m ∧
      ((bandExtension C m)⁻¹).IsBanded m m := by
  induction T with
  | zero => omega
  | succ k ih =>
    by_cases hbase : k + 1 ≤ m + 1
    · obtain rfl : m = k := by omega
      rw [bandExtension_of_le C hbase]
      have hpos : C.PosDef := by simpa using hBlocks 0 (by omega)
      exact ⟨hpos, AgreesOnBand.refl C m, isBanded_of_le C⁻¹ (by omega)⟩
    · have hm2 : m + 2 ≤ k + 1 := by omega
      have hmk : m < k := by omega
      have hBlocks_L : ∀ t : ℕ, (ht : t + (m + 1) ≤ k) →
          (contigSubmatrix (contigSubmatrix C 0 k (by omega)) t (m + 1) ht).PosDef := by
        intro t ht
        have heq : contigSubmatrix (contigSubmatrix C 0 k (by omega)) t (m + 1) ht =
            contigSubmatrix C t (m + 1) (by omega) := by
          rw [contigSubmatrix_contigSubmatrix]; congr 2; exact Nat.zero_add t
        rw [heq]
        exact hBlocks t (by omega)
      have hBlocks_R : ∀ t : ℕ, (ht : t + (m + 1) ≤ k) →
          (contigSubmatrix (contigSubmatrix C 1 k (by omega)) t (m + 1) ht).PosDef := by
        intro t ht
        have heq : contigSubmatrix (contigSubmatrix C 1 k (by omega)) t (m + 1) ht =
            contigSubmatrix C (1 + t) (m + 1) (by omega) := by
          rw [contigSubmatrix_contigSubmatrix]
        rw [heq]
        exact hBlocks (1 + t) (by omega)
      obtain ⟨hLpos, hLag, hLB⟩ := ih hmk (IsSymm.contigSubmatrix hSymm 0 k (by omega)) hBlocks_L
      obtain ⟨hRpos, hRag, hRB⟩ := ih hmk (IsSymm.contigSubmatrix hSymm 1 k (by omega)) hBlocks_R
      set L' := bandExtension (contigSubmatrix C 0 k (by omega)) m
      set R' := bandExtension (contigSubmatrix C 1 k (by omega)) m
      have hOverlap :
          contigSubmatrix L' 1 (k - 1) (by omega) =
            contigSubmatrix R' 0 (k - 1) (by omega) := by
        have hM1pos := PosDef.contigSubmatrix hLpos 1 (k - 1) (by omega)
        have hM2pos := PosDef.contigSubmatrix hRpos 0 (k - 1) (by omega)
        have hM1B := PosDef.isBanded_inv_contigSubmatrix hLpos hLB 1 (k - 1) (by omega)
        have hM2B := PosDef.isBanded_inv_contigSubmatrix hRpos hRB 0 (k - 1) (by omega)
        have hCL_mid : contigSubmatrix (contigSubmatrix C 0 k (by omega)) 1 (k - 1) (by omega) =
            contigSubmatrix C 1 (k - 1) (by omega) := by
          rw [contigSubmatrix_contigSubmatrix]
        have hCR_mid : contigSubmatrix (contigSubmatrix C 1 k (by omega)) 0 (k - 1) (by omega) =
            contigSubmatrix C 1 (k - 1) (by omega) := by
          rw [contigSubmatrix_contigSubmatrix]
        have hAg1 : AgreesOnBand (contigSubmatrix L' 1 (k - 1) (by omega))
            (contigSubmatrix C 1 (k - 1) (by omega)) m := by
          rw [← hCL_mid]; exact hLag.contigSubmatrix 1 (k - 1) (by omega)
        have hAg2 : AgreesOnBand (contigSubmatrix R' 0 (k - 1) (by omega))
            (contigSubmatrix C 1 (k - 1) (by omega)) m := by
          rw [← hCR_mid]; exact hRag.contigSubmatrix 0 (k - 1) (by omega)
        exact PosDef.eq_of_isBanded_inv_of_agreesOnBand hM1pos hM2pos hM1B hM2B
          (hAg1.trans hAg2.symm)
      set G := bandGlue (T := k + 1) (by omega) L' R'
      have hGsymm : G.IsSymm := isSymm_bandGlue (by omega)
        (isHermitian_iff_isSymm.mp hLpos.isHermitian)
        (isHermitian_iff_isSymm.mp hRpos.isHermitian)
      have hGL : contigSubmatrix G 0 k (by omega) = L' :=
        contigSubmatrix_bandGlue_left (T := k + 1) (by omega) L' R' (by omega)
      have hGR : contigSubmatrix G 1 k (by omega) = R' :=
        contigSubmatrix_bandGlue_right (T := k + 1) (by omega) hOverlap (by omega)
      have hGag : AgreesOnBand G C m := agreesOnBand_bandGlue hm2 hLag hRag
      rw [bandExtension_of_ge C hm2]
      change (oneStepExtension (by omega) G).PosDef ∧
        AgreesOnBand (oneStepExtension (by omega) G) C m ∧
        ((oneStepExtension (by omega) G)⁻¹).IsBanded m m
      have hGLpos : (contigSubmatrix G 0 (k + 1 - 1) (by omega)).PosDef := hGL ▸ hLpos
      have hGRpos : (contigSubmatrix G 1 (k + 1 - 1) (by omega)).PosDef := hGR ▸ hRpos
      have hGLB : ((contigSubmatrix G 0 (k + 1 - 1) (by omega))⁻¹).IsBanded m m := hGL ▸ hLB
      have hGRB : ((contigSubmatrix G 1 (k + 1 - 1) (by omega))⁻¹).IsBanded m m := hGR ▸ hRB
      refine ⟨posDef_oneStepExtension (by omega) hGsymm hGLpos hGRpos, ?_,
        isBanded_inv_oneStepExtension_of_isBanded (by omega) hGsymm hGLpos hGRpos hGLB hGRB⟩
      exact ((agreesOnBand_oneStepExtension (by omega) G).mono (by omega)).trans hGag

/-- **Positive definiteness of the Dym–Gohberg band extension**: for `m < T` and symmetric `C`, if
every contiguous `(m + 1) × (m + 1)` principal submatrix of `C` is positive definite, then
`(bandExtension C m).PosDef`. -/
theorem posDef_bandExtension {T m : ℕ} (hm : m < T) {C : Matrix (Fin T) (Fin T) ℝ}
    (hSymm : C.IsSymm)
    (hBlocks : ∀ t : ℕ, (ht : t + (m + 1) ≤ T) → (contigSubmatrix C t (m + 1) ht).PosDef) :
    (bandExtension C m).PosDef :=
  (bandExtension_core hm hSymm hBlocks).1

/-- `bandExtension C m` agrees with `C` on the `m`-band under the Dym–Gohberg hypotheses. -/
theorem agreesOnBand_bandExtension {T m : ℕ} (hm : m < T) {C : Matrix (Fin T) (Fin T) ℝ}
    (hSymm : C.IsSymm)
    (hBlocks : ∀ t : ℕ, (ht : t + (m + 1) ≤ T) → (contigSubmatrix C t (m + 1) ht).PosDef) :
    AgreesOnBand (bandExtension C m) C m :=
  (bandExtension_core hm hSymm hBlocks).2.1

/-- `(bandExtension C m)⁻¹` is `(m, m)`-banded under the Dym–Gohberg hypotheses. -/
theorem isBanded_inv_bandExtension {T m : ℕ} (hm : m < T) {C : Matrix (Fin T) (Fin T) ℝ}
    (hSymm : C.IsSymm)
    (hBlocks : ∀ t : ℕ, (ht : t + (m + 1) ≤ T) → (contigSubmatrix C t (m + 1) ht).PosDef) :
    ((bandExtension C m)⁻¹).IsBanded m m :=
  (bandExtension_core hm hSymm hBlocks).2.2

/-- **Dym–Gohberg band completion existence criterion**: for `m < T` and symmetric
`C : Matrix (Fin T) (Fin T) ℝ`, there exists a positive-definite `S` agreeing with `C` on the
`m`-band if and only if every contiguous `(m + 1) × (m + 1)` principal submatrix of `C` is
positive definite. -/
theorem exists_posDef_agreesOnBand_iff {T m : ℕ} (hm : m < T) {C : Matrix (Fin T) (Fin T) ℝ}
    (hSymm : C.IsSymm) :
    (∃ S : Matrix (Fin T) (Fin T) ℝ, S.PosDef ∧ AgreesOnBand S C m) ↔
      ∀ t : ℕ, (ht : t + (m + 1) ≤ T) → (contigSubmatrix C t (m + 1) ht).PosDef := by
  refine ⟨?_, fun hBlocks ↦ ⟨bandExtension C m, posDef_bandExtension hm hSymm hBlocks,
    agreesOnBand_bandExtension hm hSymm hBlocks⟩⟩
  rintro ⟨S, hS, hAg⟩ t ht
  have heq : contigSubmatrix C t (m + 1) ht = contigSubmatrix S t (m + 1) ht :=
    ((agreesOnBand_iff_eq_of_le (le_refl (m + 1))).mp (hAg.contigSubmatrix t (m + 1) ht)).symm
  rw [heq]
  exact PosDef.contigSubmatrix hS t (m + 1) ht

/-- **Uniqueness of the Dym–Gohberg banded-inverse completion**: under the Dym–Gohberg hypotheses,
any positive-definite `S` agreeing with `C` on the `m`-band with `(S⁻¹).IsBanded m m` equals
`bandExtension C m`. -/
theorem eq_bandExtension_of_isBanded_inv {T m : ℕ} (hm : m < T) {C S : Matrix (Fin T) (Fin T) ℝ}
    (hSymm : C.IsSymm)
    (hBlocks : ∀ t : ℕ, (ht : t + (m + 1) ≤ T) → (contigSubmatrix C t (m + 1) ht).PosDef)
    (hS : S.PosDef) (hAg : AgreesOnBand S C m) (hSB : (S⁻¹).IsBanded m m) :
    S = bandExtension C m :=
  PosDef.eq_of_isBanded_inv_of_agreesOnBand hS (posDef_bandExtension hm hSymm hBlocks) hSB
    (isBanded_inv_bandExtension hm hSymm hBlocks)
    (hAg.trans (agreesOnBand_bandExtension hm hSymm hBlocks).symm)

/-- **Maximum-entropy optimality of `bandExtension C m`**: under the Dym–Gohberg hypotheses,
`Real.log S.det ≤ Real.log (bandExtension C m).det` for every positive-definite `m`-band completion
`S` of `C`. -/
theorem log_det_le_bandExtension {T m : ℕ} (hm : m < T) {C S : Matrix (Fin T) (Fin T) ℝ}
    (hSymm : C.IsSymm)
    (hBlocks : ∀ t : ℕ, (ht : t + (m + 1) ≤ T) → (contigSubmatrix C t (m + 1) ht).PosDef)
    (hS : S.PosDef) (hAg : AgreesOnBand S C m) :
    Real.log S.det ≤ Real.log (bandExtension C m).det :=
  PosDef.log_det_le_of_isBanded_inv (posDef_bandExtension hm hSymm hBlocks) hS
    (isBanded_inv_bandExtension hm hSymm hBlocks)
    (hAg.trans (agreesOnBand_bandExtension hm hSymm hBlocks).symm)

/-- Equality `Real.log S.det = Real.log (bandExtension C m).det` on the positive-definite `m`-band
fiber holds if and only if `S = bandExtension C m`. -/
theorem eq_bandExtension_iff_log_det_eq {T m : ℕ} (hm : m < T) {C S : Matrix (Fin T) (Fin T) ℝ}
    (hSymm : C.IsSymm)
    (hBlocks : ∀ t : ℕ, (ht : t + (m + 1) ≤ T) → (contigSubmatrix C t (m + 1) ht).PosDef)
    (hS : S.PosDef) (hAg : AgreesOnBand S C m) :
    S = bandExtension C m ↔ Real.log S.det = Real.log (bandExtension C m).det :=
  (PosDef.log_det_eq_iff_of_isBanded_inv (posDef_bandExtension hm hSymm hBlocks) hS
    (isBanded_inv_bandExtension hm hSymm hBlocks)
    (hAg.trans (agreesOnBand_bandExtension hm hSymm hBlocks).symm)).symm

/-- Strict log-determinant inequality for any positive-definite `m`-band completion
`S ≠ bandExtension C m`. -/
theorem log_det_lt_bandExtension_of_ne {T m : ℕ} (hm : m < T) {C S : Matrix (Fin T) (Fin T) ℝ}
    (hSymm : C.IsSymm)
    (hBlocks : ∀ t : ℕ, (ht : t + (m + 1) ≤ T) → (contigSubmatrix C t (m + 1) ht).PosDef)
    (hS : S.PosDef) (hAg : AgreesOnBand S C m) (hne : S ≠ bandExtension C m) :
    Real.log S.det < Real.log (bandExtension C m).det :=
  PosDef.log_det_lt_of_isBanded_inv_of_ne (posDef_bandExtension hm hSymm hBlocks) hS
    (isBanded_inv_bandExtension hm hSymm hBlocks)
    (hAg.trans (agreesOnBand_bandExtension hm hSymm hBlocks).symm) hne

/-- `bandExtension C m` is the unique global maximizer of `Real.log ·.det` over the
positive-definite `m`-band fiber `{S' | S'.PosDef ∧ AgreesOnBand S' C m}`. -/
theorem eq_bandExtension_iff_log_det_max {T m : ℕ} (hm : m < T) {C S : Matrix (Fin T) (Fin T) ℝ}
    (hSymm : C.IsSymm)
    (hBlocks : ∀ t : ℕ, (ht : t + (m + 1) ≤ T) → (contigSubmatrix C t (m + 1) ht).PosDef)
    (hS : S.PosDef) (hAg : AgreesOnBand S C m) :
    S = bandExtension C m ↔
      ∀ S' : Matrix (Fin T) (Fin T) ℝ, S'.PosDef → AgreesOnBand S' C m →
        Real.log S'.det ≤ Real.log S.det := by
  refine ⟨fun h S' hS' hAg' ↦ h ▸ log_det_le_bandExtension hm hSymm hBlocks hS' hAg', fun hmax ↦ ?_⟩
  have h1 := log_det_le_bandExtension hm hSymm hBlocks hS hAg
  have h2 := hmax (bandExtension C m) (posDef_bandExtension hm hSymm hBlocks)
    (agreesOnBand_bandExtension hm hSymm hBlocks)
  exact (eq_bandExtension_iff_log_det_eq hm hSymm hBlocks hS hAg).mpr (le_antisymm h1 h2)

end DymGohbergTheorem

/-! ### 3. Gohberg–Goldberg–Kaashoek recursive submatrix characterization -/

section RecursiveCharacterization

private theorem eq_bandExtension_of_submatrix_fixed {T m : ℕ} {K : Matrix (Fin T) (Fin T) ℝ}
    (hRec : ∀ s len : ℕ, (hlen : m + 2 ≤ len) → (hs : s + len ≤ T) →
      contigSubmatrix K s len hs = oneStepExtension (by omega) (contigSubmatrix K s len hs)) :
    K = bandExtension K m := by
  induction T with
  | zero => exact (bandExtension_of_le K (by omega)).symm
  | succ k ih =>
    by_cases hle : k + 1 ≤ m + 1
    · exact (bandExtension_of_le K hle).symm
    · have hm2 : m + 2 ≤ k + 1 := by omega
      have hRecL : ∀ s len : ℕ, (hlen : m + 2 ≤ len) → (hs : s + len ≤ k) →
          contigSubmatrix (contigSubmatrix K 0 k (by omega)) s len hs =
            oneStepExtension (by omega)
              (contigSubmatrix (contigSubmatrix K 0 k (by omega)) s len hs) := by
        intro s len hlen hs
        have heq : contigSubmatrix (contigSubmatrix K 0 k (by omega)) s len hs =
            contigSubmatrix K s len (by omega) := by
          rw [contigSubmatrix_contigSubmatrix]; congr 2; exact Nat.zero_add s
        rw [heq]
        exact hRec s len hlen (by omega)
      have hRecR : ∀ s len : ℕ, (hlen : m + 2 ≤ len) → (hs : s + len ≤ k) →
          contigSubmatrix (contigSubmatrix K 1 k (by omega)) s len hs =
            oneStepExtension (by omega)
              (contigSubmatrix (contigSubmatrix K 1 k (by omega)) s len hs) := by
        intro s len hlen hs
        have heq : contigSubmatrix (contigSubmatrix K 1 k (by omega)) s len hs =
            contigSubmatrix K (1 + s) len (by omega) := by rw [contigSubmatrix_contigSubmatrix]
        rw [heq]
        exact hRec (1 + s) len hlen (by omega)
      have hKL : bandExtension (contigSubmatrix K 0 k (by omega)) m =
          contigSubmatrix K 0 k (by omega) := (ih hRecL).symm
      have hKR : bandExtension (contigSubmatrix K 1 k (by omega)) m =
          contigSubmatrix K 1 k (by omega) := (ih hRecR).symm
      rw [bandExtension_of_ge K hm2]
      have hKL' : bandExtension (contigSubmatrix K 0 (k + 1 - 1) (by omega)) m =
          contigSubmatrix K 0 (k + 1 - 1) (by omega) := hKL
      have hKR' : bandExtension (contigSubmatrix K 1 (k + 1 - 1) (by omega)) m =
          contigSubmatrix K 1 (k + 1 - 1) (by omega) := hKR
      rw [hKL', hKR']
      have hGlueAg : AgreesOnBand
          (bandGlue (T := k + 1) (by omega) (contigSubmatrix K 0 (k + 1 - 1) (by omega))
            (contigSubmatrix K 1 (k + 1 - 1) (by omega))) K (k + 1 - 2) :=
        agreesOnBand_bandGlue (m := k + 1 - 2) (by omega)
          (AgreesOnBand.refl _ _) (AgreesOnBand.refl _ _)
      rw [oneStepExtension_congr_of_agreesOnBand (by omega) hGlueAg]
      have htop := hRec 0 (k + 1) hm2 (by omega)
      simpa using htop

/-- **Gohberg–Goldberg–Kaashoek submatrix equivalence**: for any positive-definite
`K : Matrix (Fin T) (Fin T) ℝ` and `m < T`, `K⁻¹` is `(m, m)`-banded if and only if every
contiguous principal submatrix of `K` of order `len ≥ m + 2` equals its own `oneStepExtension`. -/
theorem PosDef.isBanded_inv_iff_contigSubmatrix_eq_oneStepExtension {T m : ℕ} (hm : m < T)
    {K : Matrix (Fin T) (Fin T) ℝ} (hK : K.PosDef) :
    (K⁻¹).IsBanded m m ↔
      ∀ s len : ℕ, (hlen : m + 2 ≤ len) → (hs : s + len ≤ T) →
        PaperLib.Matrix.contigSubmatrix K s len hs =
          oneStepExtension (by omega) (PaperLib.Matrix.contigSubmatrix K s len hs) := by
  refine ⟨fun hB s len hlen hs ↦ ?_, fun hRec ↦ ?_⟩
  · set S := PaperLib.Matrix.contigSubmatrix K s len hs
    have hSpos : S.PosDef := PosDef.contigSubmatrix hK s len hs
    have hSsymm : S.IsSymm := isHermitian_iff_isSymm.mp hSpos.isHermitian
    have hSB : (S⁻¹).IsBanded (len - 2) (len - 2) :=
      (PosDef.isBanded_inv_contigSubmatrix hK hB s len hs).mono (by omega) (by omega)
    have hSL := PosDef.contigSubmatrix hSpos 0 (len - 1) (by omega)
    have hSR := PosDef.contigSubmatrix hSpos 1 (len - 1) (by omega)
    exact PosDef.eq_of_isBanded_inv_of_agreesOnBand hSpos
      (posDef_oneStepExtension (by omega) hSsymm hSL hSR) hSB
      (isBanded_inv_oneStepExtension (by omega) hSsymm hSL hSR)
      (agreesOnBand_oneStepExtension (by omega) S).symm
  · have hEq : K = bandExtension K m := eq_bandExtension_of_submatrix_fixed hRec
    have hKsymm : K.IsSymm := isHermitian_iff_isSymm.mp hK.isHermitian
    have hBlocks : ∀ t : ℕ, (ht : t + (m + 1) ≤ T) →
        (PaperLib.Matrix.contigSubmatrix K t (m + 1) ht).PosDef :=
      fun t ht ↦ PosDef.contigSubmatrix hK t (m + 1) ht
    rw [hEq]
    exact isBanded_inv_bandExtension hm hKsymm hBlocks

/-- For positive-definite `K : Matrix (Fin T) (Fin T) ℝ` and `m < T`, `(K⁻¹).IsBanded m m` holds if
and only if `K = bandExtension K m`. -/
theorem PosDef.isBanded_inv_iff_eq_bandExtension {T m : ℕ} (hm : m < T)
    {K : Matrix (Fin T) (Fin T) ℝ} (hK : K.PosDef) :
    (K⁻¹).IsBanded m m ↔ K = bandExtension K m := by
  have hKsymm : K.IsSymm := isHermitian_iff_isSymm.mp hK.isHermitian
  have hBlocks : ∀ t : ℕ, (ht : t + (m + 1) ≤ T) →
      (PaperLib.Matrix.contigSubmatrix K t (m + 1) ht).PosDef :=
    fun t ht ↦ PosDef.contigSubmatrix hK t (m + 1) ht
  refine ⟨fun hB ↦ eq_bandExtension_of_isBanded_inv hm hKsymm hBlocks hK
    (AgreesOnBand.refl K m) hB, fun hEq ↦ ?_⟩
  rw [hEq]
  exact isBanded_inv_bandExtension hm hKsymm hBlocks

/-- For positive-definite `K : Matrix (Fin T) (Fin T) ℝ` and `m < T`, `K = bandExtension K m` holds
if and only if every contiguous principal submatrix of `K` of order `len ≥ m + 2` is fixed by
`oneStepExtension`. -/
theorem PosDef.eq_bandExtension_iff_contigSubmatrix_eq_oneStepExtension {T m : ℕ} (hm : m < T)
    {K : Matrix (Fin T) (Fin T) ℝ} (hK : K.PosDef) :
    K = bandExtension K m ↔
      ∀ s len : ℕ, (hlen : m + 2 ≤ len) → (hs : s + len ≤ T) →
        PaperLib.Matrix.contigSubmatrix K s len hs =
          oneStepExtension (by omega) (PaperLib.Matrix.contigSubmatrix K s len hs) :=
  (PosDef.isBanded_inv_iff_eq_bandExtension hm hK).symm.trans
    (PosDef.isBanded_inv_iff_contigSubmatrix_eq_oneStepExtension hm hK)

/-- **Recursive submatrix property of `bandExtension C m`**: under the Dym–Gohberg hypotheses,
every contiguous principal submatrix of `bandExtension C m` of order `len ≥ m + 2` equals its own
`oneStepExtension`. -/
theorem contigSubmatrix_bandExtension_eq_oneStepExtension {T m : ℕ} (hm : m < T)
    {C : Matrix (Fin T) (Fin T) ℝ} (hSymm : C.IsSymm)
    (hBlocks : ∀ t : ℕ, (ht : t + (m + 1) ≤ T) → (contigSubmatrix C t (m + 1) ht).PosDef)
    (s len : ℕ) (hlen : m + 2 ≤ len) (hs : s + len ≤ T) :
    contigSubmatrix (bandExtension C m) s len hs =
      oneStepExtension (by omega) (contigSubmatrix (bandExtension C m) s len hs) :=
  (PosDef.isBanded_inv_iff_contigSubmatrix_eq_oneStepExtension hm
    (posDef_bandExtension hm hSymm hBlocks)).mp
    (isBanded_inv_bandExtension hm hSymm hBlocks) s len hlen hs

end RecursiveCharacterization

/-! ### 4. Concrete `3 × 3` (`m = 1`) positive and sharpness witnesses -/

section Witnesses

/-- Concrete `3 × 3` symmetric input matrix `C⁺` (`[[2, 1, 3], [1, 2, 1], [3, 1, 2]]`) which is
indefinite itself yet has positive-definite contiguous `2 × 2` blocks. -/
@[expose]
def bandPosWitnessInput : Matrix (Fin 3) (Fin 3) ℝ :=
  of fun i j : Fin 3 ↦
    match i.1, j.1 with
    | 0, 0 => 2 | 0, 1 => 1 | 0, _ => 3
    | 1, 0 => 1 | 1, 1 => 2 | 1, _ => 1
    | _, 0 => 3 | _, 1 => 1 | _, _ => 2

/-- Explicit `3 × 3` maximum-entropy tridiagonal band completion `Σ_ME(C⁺, 1)`
(`[[2, 1, 1/2], [1, 2, 1], [1/2, 1, 2]]`). -/
@[expose]
noncomputable def bandPosWitnessCompletion : Matrix (Fin 3) (Fin 3) ℝ :=
  of fun i j : Fin 3 ↦
    match i.1, j.1 with
    | 0, 0 => 2 | 0, 1 => 1 | 0, _ => 1 / 2
    | 1, 0 => 1 | 1, 1 => 2 | 1, _ => 1
    | _, 0 => 1 / 2 | _, 1 => 1 | _, _ => 2

/-- Explicit tridiagonal (`(1, 1)`-banded) inverse of `bandPosWitnessCompletion`
(`[[2/3, -1/3, 0], [-1/3, 5/6, -1/3], [0, -1/3, 2/3]]`). -/
@[expose]
noncomputable def bandPosWitnessInv : Matrix (Fin 3) (Fin 3) ℝ :=
  of fun i j : Fin 3 ↦
    match i.1, j.1 with
    | 0, 0 => 2 / 3 | 0, 1 => -1 / 3 | 0, _ => 0
    | 1, 0 => -1 / 3 | 1, 1 => 5 / 6 | 1, _ => -1 / 3
    | _, 0 => 0 | _, 1 => -1 / 3 | _, _ => 2 / 3

private theorem isSymm_bandPosWitnessInput : bandPosWitnessInput.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- `bandPosWitnessInput` itself is not positive definite (`vᵀ C⁺ v = -2 < 0` at `v = (1, 0, -1)`).
-/
theorem not_posDef_bandPosWitnessInput : ¬bandPosWitnessInput.PosDef := by
  intro h
  let v : Fin 3 → ℝ := ![1, 0, -1]
  have hv : v ≠ 0 := fun h0 ↦ by simpa [v] using congrFun h0 0
  have hpos := h.dotProduct_mulVec_pos hv
  have hval : star v ⬝ᵥ (bandPosWitnessInput *ᵥ v) = -2 := by
    simp [v, dotProduct, mulVec, Fin.sum_univ_three, bandPosWitnessInput]
    norm_num
  linarith

private theorem posDef_two_one_one_two :
    (of (fun i j : Fin 2 ↦ if i = j then (2 : ℝ) else 1)).PosDef := by
  set A : Matrix (Fin 2) (Fin 2) ℝ := of fun i j ↦ if i = j then 2 else 1
  have hHerm : A.IsHermitian := by
    rw [isHermitian_iff_isSymm]; ext i j; fin_cases i <;> fin_cases j <;> rfl
  refine PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
  have h01 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h; push Not at h; apply hx; ext i; fin_cases i <;> simp [h]
  have hquad : star x ⬝ᵥ (A *ᵥ x) = (x 0 + x 1) ^ 2 + (x 0) ^ 2 + (x 1) ^ 2 := by
    simp [A, dotProduct, mulVec, Fin.sum_univ_two]
    ring
  rw [hquad]
  rcases h01 with h0 | h1
  · have hp : 0 < (x 0) ^ 2 := sq_pos_of_ne_zero h0
    nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
  · have hp : 0 < (x 1) ^ 2 := sq_pos_of_ne_zero h1
    nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0)]

/-- Every contiguous `2 × 2` principal submatrix of `bandPosWitnessInput` is positive definite. -/
theorem posDef_contigSubmatrix_bandPosWitnessInput (t : ℕ) (ht : t + 2 ≤ 3) :
    (contigSubmatrix bandPosWitnessInput t 2 ht).PosDef := by
  have ht01 : t = 0 ∨ t = 1 := by omega
  have heq : contigSubmatrix bandPosWitnessInput t 2 ht =
      of (fun i j : Fin 2 ↦ if i = j then (2 : ℝ) else 1) := by
    rcases ht01 with rfl | rfl <;>
    · ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [heq]
  exact posDef_two_one_one_two

private theorem posDef_bandPosWitnessCompletion : bandPosWitnessCompletion.PosDef := by
  have hHerm : bandPosWitnessCompletion.IsHermitian := by
    rw [isHermitian_iff_isSymm]; ext i j; fin_cases i <;> fin_cases j <;> rfl
  refine PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
  have hquad : star x ⬝ᵥ (bandPosWitnessCompletion *ᵥ x) =
      2 * (x 1 + (x 0 + x 2) / 2) ^ 2 + (3 / 2) * (x 0) ^ 2 + (3 / 2) * (x 2) ^ 2 := by
    simp [bandPosWitnessCompletion, dotProduct, mulVec, Fin.sum_univ_three]
    ring
  rw [hquad]
  by_cases hx0 : x 0 ≠ 0
  · have hp : 0 < (x 0) ^ 2 := sq_pos_of_ne_zero hx0
    nlinarith [sq_nonneg (x 1 + (x 0 + x 2) / 2), sq_nonneg (x 2)]
  · push Not at hx0
    by_cases hx2 : x 2 ≠ 0
    · have hp : 0 < (x 2) ^ 2 := sq_pos_of_ne_zero hx2
      nlinarith [sq_nonneg (x 1 + (x 0 + x 2) / 2), sq_nonneg (x 0)]
    · push Not at hx2
      have hx1 : x 1 ≠ 0 := by
        intro h1; apply hx; ext i; fin_cases i <;> simp [hx0, h1, hx2]
      have hp : 0 < (x 1) ^ 2 := sq_pos_of_ne_zero hx1
      rw [hx0, hx2]
      nlinarith

private theorem inv_bandPosWitnessCompletion :
    bandPosWitnessCompletion⁻¹ = bandPosWitnessInv := by
  apply inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [_root_.Matrix.mul_apply, Fin.sum_univ_three, bandPosWitnessCompletion,
      bandPosWitnessInv] <;>
    norm_num

/-- The recursive Dym–Gohberg `1`-band extension of `bandPosWitnessInput` equals the explicit
positive-definite matrix `bandPosWitnessCompletion` with corner `1 / 2`. -/
theorem bandExtension_bandPosWitnessInput :
    bandExtension bandPosWitnessInput 1 = bandPosWitnessCompletion := by
  symm
  refine eq_bandExtension_of_isBanded_inv (by omega) isSymm_bandPosWitnessInput
    posDef_contigSubmatrix_bandPosWitnessInput posDef_bandPosWitnessCompletion ?_ ?_
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [bandPosWitnessCompletion, bandPosWitnessInput]
  · rw [inv_bandPosWitnessCompletion, isBanded_self_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [bandPosWitnessInv]

/-- Explicit tridiagonal inverse of `bandExtension bandPosWitnessInput 1`. -/
theorem inv_bandExtension_bandPosWitnessInput :
    (bandExtension bandPosWitnessInput 1)⁻¹ = bandPosWitnessInv := by
  rw [bandExtension_bandPosWitnessInput, inv_bandPosWitnessCompletion]

/-- The Gohberg–Goldberg–Kaashoek one-step corner value of `bandPosWitnessInput` is `1 / 2`. -/
theorem oneStepCorner_bandPosWitnessInput :
    oneStepCorner (by omega) bandPosWitnessInput = 1 / 2 := by
  have h1 : bandExtension bandPosWitnessInput 1 =
      oneStepExtension (by omega) bandPosWitnessInput := by
    rw [bandExtension_of_ge bandPosWitnessInput (by omega)]
    rw [bandExtension_of_le _ (by omega), bandExtension_of_le _ (by omega)]
    refine oneStepExtension_congr_of_agreesOnBand (by omega) ?_
    exact agreesOnBand_bandGlue (m := 1) (by omega)
      (AgreesOnBand.refl _ _) (AgreesOnBand.refl _ _)
  have h2 := congrFun (congrFun (h1.symm.trans bandExtension_bandPosWitnessInput) 0) 2
  simpa [oneStepExtension_apply, bandPosWitnessCompletion] using h2

/-- Concrete `3 × 3` symmetric sharpness witness `C⁻` (`[[2, 1, 0], [1, 1, 2], [0, 2, 1]]`) with
positive diagonal and positive-definite leading `2 × 2` block, whose trailing `2 × 2` block fails
to be positive definite. -/
@[expose]
def bandSharpnessWitness : Matrix (Fin 3) (Fin 3) ℝ :=
  of fun i j : Fin 3 ↦
    match i.1, j.1 with
    | 0, 0 => 2 | 0, 1 => 1 | 0, _ => 0
    | 1, 0 => 1 | 1, 1 => 1 | 1, _ => 2
    | _, 0 => 0 | _, 1 => 2 | _, _ => 1

/-- `bandSharpnessWitness` is symmetric, has positive-definite `1 × 1` contiguous blocks (positive
diagonal), and has positive-definite leading `2 × 2` contiguous block. -/
theorem posDef_diag_and_leading_bandSharpnessWitness :
    bandSharpnessWitness.IsSymm ∧
      (∀ t : ℕ, (ht : t + 1 ≤ 3) → (contigSubmatrix bandSharpnessWitness t 1 ht).PosDef) ∧
      (contigSubmatrix bandSharpnessWitness 0 2 (by omega)).PosDef := by
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl, fun t ht ↦ ?_, ?_⟩
  · have hpos_diag : 0 < bandSharpnessWitness ⟨t, by omega⟩ ⟨t, by omega⟩ := by
      have ht012 : t = 0 ∨ t = 1 ∨ t = 2 := by omega
      rcases ht012 with rfl | rfl | rfl <;> simp [bandSharpnessWitness]
    have hHerm : (contigSubmatrix bandSharpnessWitness t 1 ht).IsHermitian := by
      rw [isHermitian_iff_isSymm]; ext i j; fin_cases i; fin_cases j; rfl
    refine PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
    have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i; exact h0)
    have hq : star x ⬝ᵥ (contigSubmatrix bandSharpnessWitness t 1 ht *ᵥ x) =
        bandSharpnessWitness ⟨t, by omega⟩ ⟨t, by omega⟩ * (x 0) ^ 2 := by
      simp [dotProduct, mulVec, contigSubmatrix_apply]
      ring
    rw [hq]
    exact mul_pos hpos_diag (sq_pos_of_ne_zero hx0)
  · set L := contigSubmatrix bandSharpnessWitness 0 2 (by omega)
    have hHerm : L.IsHermitian := by
      rw [isHermitian_iff_isSymm]; ext i j; fin_cases i <;> fin_cases j <;> rfl
    refine PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
    have hq : star x ⬝ᵥ (L *ᵥ x) = (x 0) ^ 2 + (x 0 + x 1) ^ 2 := by
      simp [L, dotProduct, mulVec, Fin.sum_univ_two, contigSubmatrix_apply, bandSharpnessWitness]
      ring
    rw [hq]
    by_cases hx0 : x 0 ≠ 0
    · nlinarith [sq_pos_of_ne_zero hx0, sq_nonneg (x 0 + x 1)]
    · push Not at hx0
      have hx1 : x 1 ≠ 0 := fun h1 ↦ hx (by ext i; fin_cases i <;> simp [hx0, h1])
      rw [hx0, zero_add]
      nlinarith [sq_pos_of_ne_zero hx1]

/-- **Sharpness of the Dym–Gohberg contiguous `(m + 1) × (m + 1)` block condition**: no
positive-definite `3 × 3` matrix agrees with `bandSharpnessWitness` on the `1`-band. -/
theorem not_exists_posDef_agreesOnBand_bandSharpnessWitness :
    ¬∃ S : Matrix (Fin 3) (Fin 3) ℝ, S.PosDef ∧ AgreesOnBand S bandSharpnessWitness 1 := by
  rw [exists_posDef_agreesOnBand_iff (by omega)
    posDef_diag_and_leading_bandSharpnessWitness.1]
  intro hBlocks
  have hR := hBlocks 1 (by omega)
  let u : Fin 2 → ℝ := ![1, -1]
  have hu : u ≠ 0 := fun h0 ↦ by simpa [u] using congrFun h0 0
  have hpos := hR.dotProduct_mulVec_pos hu
  have hval : star u ⬝ᵥ (contigSubmatrix bandSharpnessWitness 1 2 (by omega) *ᵥ u) = -2 := by
    simp [u, dotProduct, mulVec, Fin.sum_univ_two, contigSubmatrix_apply, bandSharpnessWitness]
    norm_num
  linarith

end Witnesses

end PaperLib.Matrix
