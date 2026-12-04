/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Rep.Dihedral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.RepresentationTheory.CharacterTable.Completeness

/-!
# Even Dihedral Groups: Two-Dimensional Representations and Complete Classification

This module develops the two-dimensional orthogonal and unitary representations of dihedral groups
`DihedralGroup n` and completes the classification of all irreducible complex representations of
even-degree dihedral groups `DihedralGroup (2 * m)` (`0 < m`). All results are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Two-dimensional orthogonal and unitary representations**:
   `DihedralGroup.twoDimRealMatrixHom`, `DihedralGroup.twoDimOrthogonalHom`,
   `DihedralGroup.twoDimUnitaryMatrixHom`, and `DihedralGroup.twoDimUnitaryRep` (`k = 0, 1, ...`),
   with exact character formulas, reflection symmetry `twoDimUnitaryRepEquivSub` (`k ↔ n - k`),
   reducible splittings `twoDimUnitaryRepZeroEquivProd` (`k = 0`) and
   `twoDimUnitaryRepHalfEquivProd` (`k = m`), sharp irreducibility
   `isIrreducible_twoDimUnitaryRep_iff` (`¬ (n ∣ 2 * k)`) and
   `isIrreducible_twoDimUnitaryRep_even_iff_of_le` (`0 < k ∧ k < m`), and faithfulness criterion
   `injective_twoDimUnitaryRep_iff` (`Nat.Coprime n k`).
2. **Pairwise inequivalence, completeness, and concrete witnesses**:
   `DihedralGroup.evenIrrepFamily` collects the `m + 3` irreps (4 linear + `m - 1`
   two-dimensional), proved pairwise inequivalent (`pairwise_isEmpty_equiv_evenIrrepFamily`) and
   exhaustive among all complex irreps via `TauCeti.ClassFunction.exists_nonempty_equiv`
   (`existsUnique_nonempty_equiv_evenIrrepFamily`, `exists_nonempty_equiv_even_irrep`,
   `finrank_eq_one_or_two_of_isIrreducible_even`), together with explicit witnesses on `D_4` and
   `D_6`.

## Main definitions

* `DihedralGroup.twoDimRealMatrixHom`, `DihedralGroup.twoDimOrthogonalHom`,
  `DihedralGroup.twoDimUnitaryMatrixHom`, `DihedralGroup.twoDimUnitaryRep`:
  2D real matrix, orthogonal, unitary matrix, and Hilbert-space representations.
* `DihedralGroup.twoDimUnitaryRepEquivSub`, `DihedralGroup.twoDimUnitaryRepZeroEquivProd`,
  `DihedralGroup.twoDimUnitaryRepHalfEquivProd`: symmetry and degenerate splittings at `k = 0, m`.
* `DihedralGroup.evenIrrepDim`, `DihedralGroup.evenIrrepFamily`:
  dimension function and complete indexed family of `m + 3` irreducible unitary representations of
  `DihedralGroup (2 * m)` (`0 < m`).

## Main results

* `DihedralGroup.character_twoDimUnitaryRep_r`, `DihedralGroup.character_twoDimUnitaryRep_sr`:
  exact trace character formulas on rotations and reflections.
* `DihedralGroup.isIrreducible_twoDimUnitaryRep_iff`,
  `DihedralGroup.isIrreducible_twoDimUnitaryRep_even_iff`,
  `DihedralGroup.isIrreducible_twoDimUnitaryRep_even_iff_of_le`,
  `DihedralGroup.ker_twoDimRealMatrixHom_eq_bot_iff`,
  `DihedralGroup.injective_twoDimUnitaryRep_iff`:
  sharp irreducibility and faithfulness criteria.
* `DihedralGroup.pairwise_isEmpty_equiv_evenIrrepFamily`,
  `DihedralGroup.existsUnique_nonempty_equiv_evenIrrepFamily`,
  `DihedralGroup.exists_nonempty_equiv_even_irrep`,
  `DihedralGroup.finrank_eq_one_or_two_of_isIrreducible_even`:
  complete irreducible representation classification for `DihedralGroup (2 * m)` (`0 < m`),
  together with explicit witnesses on `D_4` and `D_6`.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, Graduate Texts in Mathematics **42**,
  Springer-Verlag, New York, 1977 (`doi:10.1007/978-1-4684-9458-7`, `ISBN 978-0-387-90190-9`).
* G. D. James and M. W. Liebeck, *Representations and Characters of Groups*, 2nd ed., Cambridge
  University Press, 2001 (`doi:10.1017/cbo9780511814532`).
* W. Fulton and J. Harris, *Representation Theory: A First Course*, Graduate Texts in Mathematics
  **129**, Springer, 2004 (`doi:10.1007/978-1-4612-0979-9`, `ISBN 0-387-97495-4`).
-/

public section

open scoped InnerProductSpace Matrix

namespace DihedralGroup

/-! ### 1. Two-Dimensional Orthogonal and Unitary Representations -/

section TwoDimensional

private noncomputable def dihedralAngle (n k : ℕ) (i : ZMod n) : ℝ :=
  2 * Real.pi * (k : ℝ) * (i.val : ℝ) / n

private noncomputable def rotMatrix (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun a b : Fin 2 ↦
    match a, b with
    | 0, 0 => Real.cos θ
    | 0, 1 => -Real.sin θ
    | 1, 0 => Real.sin θ
    | 1, 1 => Real.cos θ

private noncomputable def reflMatrix (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun a b : Fin 2 ↦
    match a, b with
    | 0, 0 => Real.cos θ
    | 0, 1 => -Real.sin θ
    | 1, 0 => -Real.sin θ
    | 1, 1 => -Real.cos θ

private lemma dihedralAngle_modEq {n k : ℕ} [NeZero n] {a : ℤ} {i : ZMod n}
    (ha : a ≡ (i.val : ℤ) [ZMOD n]) :
    Real.cos (2 * Real.pi * (k : ℝ) * (a : ℝ) / n) = Real.cos (dihedralAngle n k i) ∧
      Real.sin (2 * Real.pi * (k : ℝ) * (a : ℝ) / n) = Real.sin (dihedralAngle n k i) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp ha.symm
  have ha_eq : (a : ℝ) = (i.val : ℝ) + (n : ℝ) * (q : ℝ) := by
    have hqr : (a : ℝ) - (i.val : ℝ) = (n : ℝ) * (q : ℝ) := by exact_mod_cast hq
    linarith
  have hθ : 2 * Real.pi * (k : ℝ) * (a : ℝ) / n =
      dihedralAngle n k i + ((k : ℤ) * q : ℤ) * (2 * Real.pi) := by
    rw [ha_eq, dihedralAngle]
    push_cast
    field_simp
  rw [hθ, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  exact ⟨rfl, rfl⟩

private lemma cos_sin_comb_angle {n k : ℕ} [NeZero n] (s : Bool) (i j : ZMod n) :
    Real.cos (if s then dihedralAngle n k i + dihedralAngle n k j
        else dihedralAngle n k j - dihedralAngle n k i) =
      Real.cos (dihedralAngle n k (if s then i + j else j - i)) ∧
    Real.sin (if s then dihedralAngle n k i + dihedralAngle n k j
        else dihedralAngle n k j - dihedralAngle n k i) =
      Real.sin (dihedralAngle n k (if s then i + j else j - i)) := by
  cases s
  · have hmod : ((j.val : ℤ) - i.val) ≡ ((j - i).val : ℤ) [ZMOD n] := by
      rw [← ZMod.intCast_eq_intCast_iff]
      push_cast
      simp
    have h := dihedralAngle_modEq (k := k) hmod
    have hang : 2 * Real.pi * (k : ℝ) * (((j.val : ℤ) - i.val : ℤ) : ℝ) / n =
        dihedralAngle n k j - dihedralAngle n k i := by
      simp only [dihedralAngle, Int.cast_sub, Int.cast_natCast]
      ring
    rwa [hang] at h
  · have hmod : ((i.val : ℤ) + j.val) ≡ ((i + j).val : ℤ) [ZMOD n] := by
      rw [← ZMod.intCast_eq_intCast_iff]
      push_cast
      simp
    have h := dihedralAngle_modEq (k := k) hmod
    have hang : 2 * Real.pi * (k : ℝ) * (((i.val : ℤ) + j.val : ℤ) : ℝ) / n =
        dihedralAngle n k i + dihedralAngle n k j := by
      simp only [dihedralAngle, Int.cast_add, Int.cast_natCast]
      ring
    rwa [hang] at h

/-- Two-dimensional real matrix homomorphism `DihedralGroup n →* Matrix (Fin 2) (Fin 2) ℝ`
sending `r i` to `R(2πki/n)` and `sr i` to `diag(1, -1) * R(2πki/n)`. -/
@[expose] noncomputable def twoDimRealMatrixHom (n k : ℕ) [NeZero n] :
    DihedralGroup n →* Matrix (Fin 2) (Fin 2) ℝ where
  toFun
    | .r i => Matrix.of fun a b : Fin 2 ↦
        match a, b with
        | 0, 0 => Real.cos (2 * Real.pi * (k : ℝ) * (i.val : ℝ) / n)
        | 0, 1 => -Real.sin (2 * Real.pi * (k : ℝ) * (i.val : ℝ) / n)
        | 1, 0 => Real.sin (2 * Real.pi * (k : ℝ) * (i.val : ℝ) / n)
        | 1, 1 => Real.cos (2 * Real.pi * (k : ℝ) * (i.val : ℝ) / n)
    | .sr i => Matrix.of fun a b : Fin 2 ↦
        match a, b with
        | 0, 0 => Real.cos (2 * Real.pi * (k : ℝ) * (i.val : ℝ) / n)
        | 0, 1 => -Real.sin (2 * Real.pi * (k : ℝ) * (i.val : ℝ) / n)
        | 1, 0 => -Real.sin (2 * Real.pi * (k : ℝ) * (i.val : ℝ) / n)
        | 1, 1 => -Real.cos (2 * Real.pi * (k : ℝ) * (i.val : ℝ) / n)
  map_one' := by
    change rotMatrix (dihedralAngle n k 0) = 1
    ext a b
    fin_cases a <;> fin_cases b <;> simp [rotMatrix, dihedralAngle]
  map_mul' := by
    rintro (i | i) (j | j)
    · rw [r_mul_r]
      obtain ⟨hc, hs⟩ := cos_sin_comb_angle (k := k) true i j
      simp only [↓reduceIte, Real.cos_add, Real.sin_add, dihedralAngle] at hc hs
      change rotMatrix (dihedralAngle n k (i + j)) = rotMatrix _ * rotMatrix _
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp only [rotMatrix, dihedralAngle, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.of_apply] <;>
        first | exact hs.symm | (rw [← hc]; ring) | (rw [← hs]; ring)
    · rw [r_mul_sr]
      obtain ⟨hc, hs⟩ := cos_sin_comb_angle (k := k) false i j
      simp only [Bool.false_eq_true, ↓reduceIte, Real.cos_sub, Real.sin_sub,
        dihedralAngle] at hc hs
      change reflMatrix (dihedralAngle n k (j - i)) = rotMatrix _ * reflMatrix _
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp only [rotMatrix, reflMatrix, dihedralAngle, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.of_apply] <;>
        first | (rw [← hc]; ring) | (rw [← hs]; ring)
    · rw [sr_mul_r]
      obtain ⟨hc, hs⟩ := cos_sin_comb_angle (k := k) true i j
      simp only [↓reduceIte, Real.cos_add, Real.sin_add, dihedralAngle] at hc hs
      change reflMatrix (dihedralAngle n k (i + j)) = reflMatrix _ * rotMatrix _
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp only [rotMatrix, reflMatrix, dihedralAngle, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.of_apply] <;>
        first | (rw [← hc]; ring) | (rw [← hs]; ring)
    · rw [sr_mul_sr]
      obtain ⟨hc, hs⟩ := cos_sin_comb_angle (k := k) false i j
      simp only [Bool.false_eq_true, ↓reduceIte, Real.cos_sub, Real.sin_sub,
        dihedralAngle] at hc hs
      change rotMatrix (dihedralAngle n k (j - i)) = reflMatrix _ * reflMatrix _
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp only [rotMatrix, reflMatrix, dihedralAngle, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.of_apply] <;>
        first | (rw [← hc]; ring) | (rw [← hs]; ring)

/-- Explicit matrix formula for `twoDimRealMatrixHom n k (r i)`. -/
@[simp, grind =] theorem twoDimRealMatrixHom_r (n k : ℕ) [NeZero n] (i : ZMod n) :
    twoDimRealMatrixHom n k (r i) = Matrix.of fun a b : Fin 2 ↦
      match a, b with
      | 0, 0 => Real.cos (2 * Real.pi * (k : ℝ) * (i.val : ℝ) / n)
      | 0, 1 => -Real.sin (2 * Real.pi * (k : ℝ) * (i.val : ℝ) / n)
      | 1, 0 => Real.sin (2 * Real.pi * (k : ℝ) * (i.val : ℝ) / n)
      | 1, 1 => Real.cos (2 * Real.pi * (k : ℝ) * (i.val : ℝ) / n) := rfl

/-- Explicit matrix formula for `twoDimRealMatrixHom n k (sr i)`. -/
@[simp, grind =] theorem twoDimRealMatrixHom_sr (n k : ℕ) [NeZero n] (i : ZMod n) :
    twoDimRealMatrixHom n k (sr i) = Matrix.of fun a b : Fin 2 ↦
      match a, b with
      | 0, 0 => Real.cos (2 * Real.pi * (k : ℝ) * (i.val : ℝ) / n)
      | 0, 1 => -Real.sin (2 * Real.pi * (k : ℝ) * (i.val : ℝ) / n)
      | 1, 0 => -Real.sin (2 * Real.pi * (k : ℝ) * (i.val : ℝ) / n)
      | 1, 1 => -Real.cos (2 * Real.pi * (k : ℝ) * (i.val : ℝ) / n) := rfl

/-- For `1 < n`, `twoDimRealMatrixHom n k (r 1)` is the rotation by `2πk/n`. -/
theorem twoDimRealMatrixHom_r_one (n k : ℕ) [NeZero n] (hn : 1 < n) :
    twoDimRealMatrixHom n k (r 1) = Matrix.of fun a b : Fin 2 ↦
      match a, b with
      | 0, 0 => Real.cos (2 * Real.pi * (k : ℝ) / n)
      | 0, 1 => -Real.sin (2 * Real.pi * (k : ℝ) / n)
      | 1, 0 => Real.sin (2 * Real.pi * (k : ℝ) / n)
      | 1, 1 => Real.cos (2 * Real.pi * (k : ℝ) / n) := by
  have h1 : (1 : ZMod n).val = 1 := ZMod.val_one'' (by omega)
  rw [twoDimRealMatrixHom_r, h1, Nat.cast_one, mul_one]

/-- On `sr 0`, `twoDimRealMatrixHom n k` equals `diag(1, -1)`. -/
theorem twoDimRealMatrixHom_sr_zero (n k : ℕ) [NeZero n] :
    twoDimRealMatrixHom n k (sr 0) = Matrix.of fun a b : Fin 2 ↦
      match a, b with
      | 0, 0 => 1
      | 0, 1 => 0
      | 1, 0 => 0
      | 1, 1 => -1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp

private lemma ortho_matrix_of {a b c d : ℝ} (h1 : a ^ 2 + b ^ 2 = 1) (h2 : c ^ 2 + d ^ 2 = 1)
    (h12 : a * c + b * d = 0) :
    (Matrix.of fun x y : Fin 2 ↦
      match x, y with | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d) ∈
        Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext x y
  fin_cases x <;> fin_cases y <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
      Fin.sum_univ_two, ↓reduceIte]
  · linear_combination h1
  · split_ifs with h
    · exact absurd h (by decide)
    · linear_combination h12
  · split_ifs with h
    · exact absurd h (by decide)
    · linear_combination h12
  · linear_combination h2

/-- Every matrix in the image of `twoDimRealMatrixHom n k` is real orthogonal. -/
theorem twoDimRealMatrixHom_mem_orthogonalGroup (n k : ℕ) [NeZero n] (g : DihedralGroup n) :
    twoDimRealMatrixHom n k g ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rcases g with i | i
  · have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi * (k : ℝ) * (i.val : ℝ) / n)
    rw [twoDimRealMatrixHom_r]
    exact ortho_matrix_of (by linarith [hcs]) (by linarith [hcs]) (by ring)
  · have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi * (k : ℝ) * (i.val : ℝ) / n)
    rw [twoDimRealMatrixHom_sr]
    exact ortho_matrix_of (by linarith [hcs]) (by linarith [hcs]) (by ring)

/-- Two-dimensional real orthogonal representation `DihedralGroup n →* O₂(ℝ)`. -/
@[expose] noncomputable def twoDimOrthogonalHom (n k : ℕ) [NeZero n] :
    DihedralGroup n →* Matrix.orthogonalGroup (Fin 2) ℝ where
  toFun g := ⟨twoDimRealMatrixHom n k g, twoDimRealMatrixHom_mem_orthogonalGroup n k g⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' g h := Subtype.ext (map_mul _ g h)

/-- Underlying real matrix of `twoDimOrthogonalHom n k g`. -/
@[simp, grind =] theorem coe_twoDimOrthogonalHom (n k : ℕ) [NeZero n] (g : DihedralGroup n) :
    (twoDimOrthogonalHom n k g : Matrix (Fin 2) (Fin 2) ℝ) = twoDimRealMatrixHom n k g := rfl

/-- Two-dimensional complex unitary matrix representation `DihedralGroup n →* U₂(ℂ)`. -/
@[expose] noncomputable def twoDimUnitaryMatrixHom (n k : ℕ) [NeZero n] :
    DihedralGroup n →* Matrix.unitaryGroup (Fin 2) ℂ where
  toFun g := ⟨(twoDimRealMatrixHom n k g).map Complex.ofReal, by
    rw [Matrix.mem_unitaryGroup_iff]
    have hort := twoDimRealMatrixHom_mem_orthogonalGroup n k g
    rw [Matrix.mem_orthogonalGroup_iff] at hort
    ext a b
    have hmul := congrArg Complex.ofReal (congrFun (congrFun hort a) b)
    by_cases hab : a = b
    · subst hab
      simpa [Matrix.mul_apply, RCLike.star_def] using hmul
    · simpa [Matrix.mul_apply, RCLike.star_def, hab] using hmul⟩
  map_one' := Subtype.ext (by ext a b; by_cases h : a = b <;> simp [h])
  map_mul' g h := Subtype.ext (by ext a b; simp [map_mul, Matrix.mul_apply])

/-- Underlying complex matrix of `twoDimUnitaryMatrixHom n k g`. -/
@[simp, grind =] theorem coe_twoDimUnitaryMatrixHom (n k : ℕ) [NeZero n] (g : DihedralGroup n) :
    (twoDimUnitaryMatrixHom n k g : Matrix (Fin 2) (Fin 2) ℂ) =
      (twoDimRealMatrixHom n k g).map Complex.ofReal := rfl

/-- Two-dimensional continuous unitary representation of `DihedralGroup n` on
`EuclideanSpace ℂ (Fin 2)`. -/
@[expose] noncomputable def twoDimUnitaryRep (n k : ℕ) [NeZero n] :
    ContRepresentation ℂ (DihedralGroup n) (EuclideanSpace ℂ (Fin 2)) :=
  let _ : TopologicalSpace (DihedralGroup n) := ⊥
  let _ : DiscreteTopology (DihedralGroup n) := ⟨rfl⟩
  ContRepresentation.ofUnitaryMatrixHom ⟨twoDimUnitaryMatrixHom n k, continuous_of_discreteTopology⟩

/-- Definitional bridge expressing `twoDimUnitaryRep n k` via
`ContRepresentation.ofUnitaryMatrixHom` for any discrete topology on `DihedralGroup n`. -/
theorem twoDimUnitaryRep_def (n k : ℕ) [NeZero n] [TopologicalSpace (DihedralGroup n)]
    [DiscreteTopology (DihedralGroup n)] :
    twoDimUnitaryRep n k = ContRepresentation.ofUnitaryMatrixHom
      ⟨twoDimUnitaryMatrixHom n k, continuous_of_discreteTopology⟩ := by
  refine DFunLike.ext _ _ fun g ↦ ContinuousLinearMap.ext fun v ↦ ?_
  have h1 : twoDimUnitaryRep n k g v =
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
        (twoDimUnitaryMatrixHom n k g : Matrix (Fin 2) (Fin 2) ℂ) v := by
    let _ : TopologicalSpace (DihedralGroup n) := ⊥
    let _ : DiscreteTopology (DihedralGroup n) := ⟨rfl⟩
    change (ContRepresentation.ofUnitaryMatrixHom
      (⟨twoDimUnitaryMatrixHom n k, continuous_of_discreteTopology⟩ :
        DihedralGroup n →ₜ* Matrix.unitaryGroup (Fin 2) ℂ) g) v = _
    rw [ContRepresentation.ofUnitaryMatrixHom_def]
    rfl
  rw [h1, ContRepresentation.ofUnitaryMatrixHom_def]
  rfl

/-- Coordinate action of `twoDimUnitaryRep n k g` as matrix-vector multiplication. -/
@[simp, grind =] theorem ofLp_twoDimUnitaryRep_apply (n k : ℕ) [NeZero n] (g : DihedralGroup n)
    (v : EuclideanSpace ℂ (Fin 2)) : WithLp.ofLp (twoDimUnitaryRep n k g v) =
      (twoDimUnitaryMatrixHom n k g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ WithLp.ofLp v := by
  let _ : TopologicalSpace (DihedralGroup n) := ⊥
  let _ : DiscreteTopology (DihedralGroup n) := ⟨rfl⟩
  let φ : DihedralGroup n →ₜ* Matrix.unitaryGroup (Fin 2) ℂ :=
    ⟨twoDimUnitaryMatrixHom n k, continuous_of_discreteTopology⟩
  change WithLp.ofLp (ContRepresentation.ofUnitaryMatrixHom φ g v) =
    (φ g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ WithLp.ofLp v
  rw [ContRepresentation.ofLp_ofUnitaryMatrixHom_apply]

/-- Action of `twoDimUnitaryRep n k g` on `WithLp.toLp 2 v`. -/
@[simp, grind =] theorem twoDimUnitaryRep_apply_toLp (n k : ℕ) [NeZero n] (g : DihedralGroup n)
    (v : Fin 2 → ℂ) : twoDimUnitaryRep n k g (WithLp.toLp 2 v) =
      WithLp.toLp 2 ((twoDimUnitaryMatrixHom n k g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v) := by
  ext i
  simp [ofLp_twoDimUnitaryRep_apply]

/-- Unitarity of `twoDimUnitaryRep n k`. -/
theorem isUnitary_twoDimUnitaryRep (n k : ℕ) [NeZero n] : (twoDimUnitaryRep n k).IsUnitary := by
  let _ : TopologicalSpace (DihedralGroup n) := ⊥
  let _ : DiscreteTopology (DihedralGroup n) := ⟨rfl⟩
  rw [twoDimUnitaryRep_def]
  exact ContRepresentation.isUnitary_ofUnitaryMatrixHom _

/-- Continuity of `twoDimUnitaryRep n k` for discrete `DihedralGroup n`. -/
theorem continuous_twoDimUnitaryRep (n k : ℕ) [NeZero n] [TopologicalSpace (DihedralGroup n)]
    [DiscreteTopology (DihedralGroup n)] : Continuous (twoDimUnitaryRep n k) :=
  continuous_of_discreteTopology

private lemma character_twoDimUnitaryRep_eq_trace (n k : ℕ) [NeZero n] (g : DihedralGroup n) :
    (twoDimUnitaryRep n k).toRepresentation.character g =
      (twoDimUnitaryMatrixHom n k g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 +
        (twoDimUnitaryMatrixHom n k g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 := by
  let _ : TopologicalSpace (DihedralGroup n) := ⊥
  let _ : DiscreteTopology (DihedralGroup n) := ⟨rfl⟩
  let φ : DihedralGroup n →ₜ* Matrix.unitaryGroup (Fin 2) ℂ :=
    ⟨twoDimUnitaryMatrixHom n k, continuous_of_discreteTopology⟩
  let e := EuclideanSpace.basisFun (Fin 2) ℂ
  rw [Representation.character, LinearMap.trace_eq_sum_inner _ e, Fin.sum_univ_two]
  change ⟪e 0, (twoDimUnitaryRep n k g) (e 0)⟫_ℂ + ⟪e 1, (twoDimUnitaryRep n k g) (e 1)⟫_ℂ = _
  rw [twoDimUnitaryRep_def]
  exact congrArg₂ (· + ·) (ContRepresentation.inner_basisFun_ofUnitaryMatrixHom φ g 0 0)
    (ContRepresentation.inner_basisFun_ofUnitaryMatrixHom φ g 1 1)

/-- Trace character of `twoDimUnitaryRep n k` on rotation `r i`. -/
@[simp, grind =] theorem character_twoDimUnitaryRep_r (n k : ℕ) [NeZero n] (i : ZMod n) :
    (twoDimUnitaryRep n k).toRepresentation.character (r i) =
      ((2 * Real.cos (2 * Real.pi * (k : ℝ) * (i.val : ℝ) / n) : ℝ) : ℂ) := by
  rw [character_twoDimUnitaryRep_eq_trace]
  simp only [coe_twoDimUnitaryMatrixHom, twoDimRealMatrixHom_r, Matrix.map_apply, Matrix.of_apply]
  push_cast
  ring

/-- Trace character of `twoDimUnitaryRep n k` on any reflection `sr i` vanishes. -/
@[simp, grind =] theorem character_twoDimUnitaryRep_sr (n k : ℕ) [NeZero n] (i : ZMod n) :
    (twoDimUnitaryRep n k).toRepresentation.character (sr i) = 0 := by
  rw [character_twoDimUnitaryRep_eq_trace]
  simp only [coe_twoDimUnitaryMatrixHom, twoDimRealMatrixHom_sr, Matrix.map_apply, Matrix.of_apply,
    Complex.ofReal_neg, add_neg_cancel]

private lemma twoDimRealMatrixHom_conj_diag {n k : ℕ} [NeZero n] (hk : k ≤ n)
    (g : DihedralGroup n) :
    twoDimRealMatrixHom n k (sr 0) * twoDimRealMatrixHom n k g =
      twoDimRealMatrixHom n (n - k) g * twoDimRealMatrixHom n k (sr 0) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hcs (i : ZMod n) :
      Real.cos (2 * Real.pi * ((n - k : ℕ) : ℝ) * (i.val : ℝ) / n) =
        Real.cos (2 * Real.pi * (k : ℝ) * (i.val : ℝ) / n) ∧
      Real.sin (2 * Real.pi * ((n - k : ℕ) : ℝ) * (i.val : ℝ) / n) =
        -Real.sin (2 * Real.pi * (k : ℝ) * (i.val : ℝ) / n) := by
    have hang : 2 * Real.pi * ((n - k : ℕ) : ℝ) * (i.val : ℝ) / n =
        -(2 * Real.pi * (k : ℝ) * (i.val : ℝ) / n) + ((i.val : ℤ) : ℝ) * (2 * Real.pi) := by
      rw [Nat.cast_sub hk]
      push_cast
      field_simp
      ring
    rw [hang, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, Real.cos_neg, Real.sin_neg]
    exact ⟨rfl, rfl⟩
  rw [twoDimRealMatrixHom_sr_zero]
  rcases g with i | i <;> obtain ⟨hc, hs⟩ := hcs i <;>
    ext a b <;> fin_cases a <;> fin_cases b <;>
    simp only [twoDimRealMatrixHom_r, twoDimRealMatrixHom_sr, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, hc, hs] <;> ring

/-- Reflection symmetry equivalence `(twoDimUnitaryRep n k).toRepresentation.Equiv
(twoDimUnitaryRep n (n - k)).toRepresentation` for `k ≤ n`, via `diag(1, -1)`. -/
@[expose] noncomputable def twoDimUnitaryRepEquivSub (n k : ℕ) [NeZero n] (hk : k ≤ n) :
    (twoDimUnitaryRep n k).toRepresentation.Equiv (twoDimUnitaryRep n (n - k)).toRepresentation :=
  let J : Matrix (Fin 2) (Fin 2) ℂ := (twoDimRealMatrixHom n k (sr 0)).map Complex.ofReal
  Representation.Equiv.mk
    { toFun := fun v ↦ WithLp.toLp 2 (J *ᵥ WithLp.ofLp v)
      invFun := fun v ↦ WithLp.toLp 2 (J *ᵥ WithLp.ofLp v)
      left_inv := fun v ↦ by
        ext a
        fin_cases a <;> simp [J, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      right_inv := fun v ↦ by
        ext a
        fin_cases a <;> simp [J, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      map_add' := fun u v ↦ by ext a; simp [Matrix.mulVec_add]
      map_smul' := fun c v ↦ by ext a; simp [Matrix.mulVec_smul] }
    fun g ↦ LinearMap.ext fun v ↦ by
      ext a
      change (J *ᵥ WithLp.ofLp (twoDimUnitaryRep n k g v)) a =
        WithLp.ofLp (twoDimUnitaryRep n (n - k) g (WithLp.toLp 2 (J *ᵥ WithLp.ofLp v))) a
      rw [ofLp_twoDimUnitaryRep_apply, ofLp_twoDimUnitaryRep_apply, WithLp.ofLp_toLp,
        coe_twoDimUnitaryMatrixHom, coe_twoDimUnitaryMatrixHom, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec]
      have hconj : J * (twoDimRealMatrixHom n k g).map Complex.ofReal =
          (twoDimRealMatrixHom n (n - k) g).map Complex.ofReal * J := by
        ext x y
        simpa [J, Matrix.mul_apply] using congrArg Complex.ofReal
          (congrFun (congrFun (twoDimRealMatrixHom_conj_diag hk g) x) y)
      rw [hconj]

private lemma twoDimUnitaryRepEquivProd_equivariant {n k : ℕ} [NeZero n]
    {χ₀ χ₁ : DihedralGroup n →* Circle}
    (hmat : ∀ g : DihedralGroup n,
      (twoDimUnitaryMatrixHom n k g : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.of fun a b : Fin 2 ↦
        match a, b with
        | 0, 0 => (χ₀ g : ℂ)
        | 0, 1 => 0
        | 1, 0 => 0
        | 1, 1 => (χ₁ g : ℂ))
    (g : DihedralGroup n) (v : EuclideanSpace ℂ (Fin 2)) :
    (WithLp.toLp 2 (fun _ : Fin 1 ↦ twoDimUnitaryRep n k g v 0),
      WithLp.toLp 2 (fun _ : Fin 1 ↦ twoDimUnitaryRep n k g v 1)) =
      ((oneDimRepOfCircle χ₀ g) (WithLp.toLp 2 (fun _ : Fin 1 ↦ v 0)),
        (oneDimRepOfCircle χ₁ g) (WithLp.toLp 2 (fun _ : Fin 1 ↦ v 1))) := by
  rw [oneDimRepOfCircle_apply, oneDimRepOfCircle_apply]
  ext i
  · change (WithLp.ofLp (twoDimUnitaryRep n k g v)) 0 = (χ₀ g : ℂ) * v 0
    rw [ofLp_twoDimUnitaryRep_apply, hmat g]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · change (WithLp.ofLp (twoDimUnitaryRep n k g v)) 1 = (χ₁ g : ℂ) * v 1
    rw [ofLp_twoDimUnitaryRep_apply, hmat g]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- At `k = 0`, `twoDimUnitaryRep (2 * m) 0` splits into `oneDimTriv m ⊕ oneDimRot m`. -/
@[expose] noncomputable def twoDimUnitaryRepZeroEquivProd (m : ℕ) [NeZero m] :
    (twoDimUnitaryRep (2 * m) 0).toRepresentation.Equiv
      ((oneDimTriv m).toRepresentation.prod (oneDimRot m).toRepresentation) :=
  Representation.Equiv.mk
    { toFun := fun v ↦ (WithLp.toLp 2 (fun _ ↦ v 0), WithLp.toLp 2 (fun _ ↦ v 1))
      invFun := fun p ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then p.1 0 else p.2 0)
      left_inv := fun v ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun p ↦ by ext i <;> simp [Fin.eq_zero]
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    fun g ↦ by
      exact LinearMap.ext fun v ↦
        twoDimUnitaryRepEquivProd_equivariant (n := 2 * m) (k := 0) (χ₀ := oneDimTrivHom m)
          (χ₁ := oneDimRotHom m) (fun g' ↦ by
            rcases g' with i | i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
              simp [coe_twoDimUnitaryMatrixHom, twoDimRealMatrixHom_r, twoDimRealMatrixHom_sr])
          g v

/-- At `k = m`, `twoDimUnitaryRep (2 * m) m` splits into `oneDimEven₀ m ⊕ oneDimEven₁ m`. -/
@[expose] noncomputable def twoDimUnitaryRepHalfEquivProd (m : ℕ) [NeZero m] :
    (twoDimUnitaryRep (2 * m) m).toRepresentation.Equiv
      ((oneDimEven₀ m).toRepresentation.prod (oneDimEven₁ m).toRepresentation) :=
  Representation.Equiv.mk
    { toFun := fun v ↦ (WithLp.toLp 2 (fun _ ↦ v 0), WithLp.toLp 2 (fun _ ↦ v 1))
      invFun := fun p ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then p.1 0 else p.2 0)
      left_inv := fun v ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun p ↦ by ext i <;> simp [Fin.eq_zero]
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    fun g ↦ by
      exact LinearMap.ext fun v ↦
        twoDimUnitaryRepEquivProd_equivariant (n := 2 * m) (k := m) (χ₀ := oneDimEven₀Hom m)
          (χ₁ := oneDimEven₁Hom m) (fun g' ↦ by
            have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
            have hang (i : ZMod (2 * m)) :
                2 * Real.pi * (m : ℝ) * (i.val : ℝ) / ((2 * m : ℕ) : ℝ) =
                  (i.val : ℕ) * Real.pi := by
              push_cast
              field_simp
            have hcos (i : ZMod (2 * m)) :
                (Real.cos (2 * Real.pi * (m : ℝ) * (i.val : ℝ) / ((2 * m : ℕ) : ℝ)) : ℂ) =
                  ((-1 : Circle) ^ (ZMod.cast i : ZMod 2).val : ℂ) := by
              rw [hang, Real.cos_nat_mul_pi]
              have hc : (ZMod.cast i : ZMod 2) = (i.val : ZMod 2) := by
                conv_lhs => rw [← ZMod.natCast_zmod_val i]
                exact ZMod.cast_natCast (dvd_mul_right 2 m) i.val
              have hp : ((-1 : Circle) ^ (i.val : ZMod 2).val : ℂ) =
                  (-1 : ℂ) ^ (i.val % 2) := by
                simp only [Circle.coe_neg, Circle.coe_one, ZMod.val_natCast]
              have hmod : (-1 : ℂ) ^ (i.val % 2) = (-1 : ℂ) ^ i.val := by
                conv_rhs => rw [← Nat.div_add_mod i.val 2]
                simp [pow_add, pow_mul]
              rw [hc, hp, hmod]
              push_cast
              rfl
            rcases g' with i | i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
              simp only [coe_twoDimUnitaryMatrixHom, twoDimRealMatrixHom_r, twoDimRealMatrixHom_sr,
                Matrix.map_apply, Matrix.of_apply] <;>
              first
              | (rw [hcos i]; simp)
              | (rw [Complex.ofReal_neg, hcos i]; simp)
              | (rw [hang i, Real.sin_nat_mul_pi]; simp))
          g v

private lemma sin_angle_one_eq_zero_iff (n k : ℕ) [NeZero n] :
    Real.sin (2 * Real.pi * (k : ℝ) / n) = 0 ↔ n ∣ 2 * k := by
  rw [Real.sin_eq_zero_iff]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  constructor
  · rintro ⟨z, hz⟩
    have hz1 := congrArg (· * (n : ℝ)) hz
    rw [div_mul_cancel₀ _ hn0] at hz1
    have hzi : z * (n : ℤ) = (2 * k : ℕ) := by
      exact_mod_cast mul_right_cancel₀ Real.pi_ne_zero
        (by linarith : ((z : ℝ) * n) * Real.pi = (2 * (k : ℝ)) * Real.pi)
    exact Int.ofNat_dvd.mp ⟨z, by linarith⟩
  · rintro ⟨q, hq⟩
    refine ⟨(q : ℤ), ?_⟩
    have hqr : (2 : ℝ) * (k : ℝ) = (n : ℝ) * (q : ℝ) := by exact_mod_cast hq
    field_simp
    push_cast
    linarith

private lemma reducible_twoDimUnitaryRep_of_dvd {n k : ℕ} [NeZero n] (hdvd : n ∣ 2 * k) :
    ¬ (twoDimUnitaryRep n k).toRepresentation.IsIrreducible := by
  intro hirr
  obtain ⟨q, hq⟩ := hdvd
  have hsin (i : ZMod n) : Real.sin (2 * Real.pi * (k : ℝ) * (i.val : ℝ) / n) = 0 := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    have hqr : (2 : ℝ) * (k : ℝ) = (n : ℝ) * (q : ℝ) := by exact_mod_cast hq
    have hang : 2 * Real.pi * (k : ℝ) * (i.val : ℝ) / n = ((q * i.val : ℕ) : ℝ) * Real.pi := by
      push_cast
      field_simp
      linear_combination i.val * hqr
    rw [hang, Real.sin_nat_mul_pi]
  let e0 := EuclideanSpace.basisFun (Fin 2) ℂ 0
  have he0 : e0 ≠ 0 := (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.ne_zero 0
  let W : Subrepresentation (twoDimUnitaryRep n k).toRepresentation :=
    { toSubmodule := ℂ ∙ e0
      apply_mem_toSubmodule := fun g v hv ↦ by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
        rw [map_smul]
        refine Submodule.smul_mem _ c ?_
        have hs0 : (e0 : EuclideanSpace ℂ (Fin 2)) 0 = 1 := by simp [e0]
        have hs1 : (e0 : EuclideanSpace ℂ (Fin 2)) 1 = 0 := by simp [e0]
        have hfin2 (a : Fin 2) : a = 0 ∨ a = 1 := by
          fin_cases a <;> [exact Or.inl rfl; exact Or.inr rfl]
        have hvec : (twoDimUnitaryRep n k g) e0 =
            ((twoDimUnitaryMatrixHom n k g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) • e0 := by
          ext a
          rcases g with i | i <;> rcases hfin2 a with rfl | rfl <;>
            simp only [PiLp.smul_apply, smul_eq_mul, ofLp_twoDimUnitaryRep_apply,
              coe_twoDimUnitaryMatrixHom, twoDimRealMatrixHom_r, twoDimRealMatrixHom_sr,
              Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply, Matrix.of_apply, hs0,
              hs1, mul_one, mul_zero, add_zero, hsin, Complex.ofReal_zero, neg_zero]
        change (twoDimUnitaryRep n k g) e0 ∈ ℂ ∙ e0
        rw [hvec]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e0) }
  rcases hirr.eq_bot_or_eq_top W with hbot | htop
  · have hb : (⊥ : Subrepresentation (twoDimUnitaryRep n k).toRepresentation).toSubmodule = ⊥ :=
      Subrepresentation.toSubmodule_bot
    have hmem : e0 ∈ (⊥ : Submodule ℂ (EuclideanSpace ℂ (Fin 2))) := by
      rw [← hb, ← hbot]
      exact Submodule.mem_span_singleton_self e0
    exact he0 ((Submodule.mem_bot ℂ).mp hmem)
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      (congrArg Subrepresentation.toSubmodule htop ▸ Submodule.mem_top :
        EuclideanSpace.basisFun (Fin 2) ℂ 1 ∈ W.toSubmodule)
    have h1 := congrFun (congrArg WithLp.ofLp hc) 1
    simp [e0] at h1

private lemma twoDimUnitaryRep_r1_basisFun {n k : ℕ} [NeZero n] (hn : n ≠ 1) (j : Fin 2) :
    twoDimUnitaryRep n k (r (1 : ZMod n)) (EuclideanSpace.basisFun (Fin 2) ℂ j) -
      (Real.cos (2 * Real.pi * (k : ℝ) / n) : ℂ) • EuclideanSpace.basisFun (Fin 2) ℂ j =
      (if j = 0 then (Real.sin (2 * Real.pi * (k : ℝ) / n) : ℂ) else
        -(Real.sin (2 * Real.pi * (k : ℝ) / n) : ℂ)) •
        EuclideanSpace.basisFun (Fin 2) ℂ (if j = 0 then 1 else 0) := by
  have hval1 : (1 : ZMod n).val = 1 := ZMod.val_one'' hn
  fin_cases j <;> ext a <;> fin_cases a <;>
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ofLp_twoDimUnitaryRep_apply,
      coe_twoDimUnitaryMatrixHom, twoDimRealMatrixHom_r, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.map_apply, Matrix.of_apply, EuclideanSpace.basisFun_apply,
      Fin.isValue, hval1, Nat.cast_one, mul_one] <;> simp

private lemma isIrreducible_twoDimUnitaryRep_of_not_dvd {n k : ℕ} [NeZero n]
    (hndvd : ¬ (n ∣ 2 * k)) :
    (twoDimUnitaryRep n k).toRepresentation.IsIrreducible := by
  have hne1 : n ≠ 1 := by rintro rfl; exact hndvd (one_dvd _)
  have hsin : Real.sin (2 * Real.pi * (k : ℝ) / n) ≠ 0 :=
    mt (sin_angle_one_eq_zero_iff n k).mp hndvd
  let e0 := EuclideanSpace.basisFun (Fin 2) ℂ 0
  let e1 := EuclideanSpace.basisFun (Fin 2) ℂ 1
  have hnt : Nontrivial (EuclideanSpace ℂ (Fin 2)) :=
    ⟨⟨e0, 0, (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.ne_zero 0⟩⟩
  refine ⟨fun W ↦ ?_⟩
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  right
  have hne_bot : W.toSubmodule ≠ ⊥ := fun h ↦ hbot
    (Subrepresentation.toSubmodule_injective (h.trans Subrepresentation.toSubmodule_bot.symm))
  obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hsr0 : twoDimUnitaryRep n k (sr (0 : ZMod n)) v ∈ W.toSubmodule :=
    W.apply_mem_toSubmodule (sr (0 : ZMod n)) hvW
  have hv0_split : v + twoDimUnitaryRep n k (sr (0 : ZMod n)) v = (2 * v 0) • e0 := by
    ext a
    fin_cases a <;> simp [e0, ofLp_twoDimUnitaryRep_apply, coe_twoDimUnitaryMatrixHom,
      twoDimRealMatrixHom_sr, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  have hv1_split : v - twoDimUnitaryRep n k (sr (0 : ZMod n)) v = (2 * v 1) • e1 := by
    ext a
    fin_cases a <;> simp [e1, ofLp_twoDimUnitaryRep_apply, coe_twoDimUnitaryMatrixHom,
      twoDimRealMatrixHom_sr, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  have hscale {c : ℂ} {u : EuclideanSpace ℂ (Fin 2)} (hc : c ≠ 0) (hu : c • u ∈ W.toSubmodule) :
      u ∈ W.toSubmodule := by
    simpa [smul_smul, inv_mul_cancel₀ hc] using W.toSubmodule.smul_mem c⁻¹ hu
  have hstep (j : Fin 2) (hj : EuclideanSpace.basisFun (Fin 2) ℂ j ∈ W.toSubmodule) :
      EuclideanSpace.basisFun (Fin 2) ℂ (if j = 0 then 1 else 0) ∈ W.toSubmodule := by
    have hr1 : twoDimUnitaryRep n k (r (1 : ZMod n)) (EuclideanSpace.basisFun (Fin 2) ℂ j) ∈
        W.toSubmodule := W.apply_mem_toSubmodule (r (1 : ZMod n)) hj
    have hc : (if j = 0 then (Real.sin (2 * Real.pi * (k : ℝ) / n) : ℂ) else
        -(Real.sin (2 * Real.pi * (k : ℝ) / n) : ℂ)) ≠ 0 := by
      split_ifs <;> simp only [ne_eq, neg_eq_zero, Complex.ofReal_eq_zero, hsin, not_false_eq_true]
    exact hscale hc (twoDimUnitaryRep_r1_basisFun hne1 j ▸
      W.toSubmodule.sub_mem hr1 (W.toSubmodule.smul_mem _ hj))
  have hboth : e0 ∈ W.toSubmodule ∧ e1 ∈ W.toSubmodule := by
    by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := fun h1 ↦ hv0 (by ext a; fin_cases a <;> simp [h0, h1])
      have he1 := hscale (mul_ne_zero two_ne_zero h1) (hv1_split ▸ W.toSubmodule.sub_mem hvW hsr0)
      have he0' : e0 ∈ W.toSubmodule := hstep 1 he1
      exact ⟨he0', he1⟩
    · have he0 := hscale (mul_ne_zero two_ne_zero h0) (hv0_split ▸ W.toSubmodule.add_mem hvW hsr0)
      have he1' : e1 ∈ W.toSubmodule := hstep 0 he0
      exact ⟨he0, he1'⟩
  refine Subrepresentation.toSubmodule_injective (eq_top_iff.mpr fun w _ ↦ ?_)
  have hw : w = w 0 • e0 + w 1 • e1 := by ext a; fin_cases a <;> simp [e0, e1]
  rw [hw]
  exact W.toSubmodule.add_mem (W.toSubmodule.smul_mem _ hboth.1)
    (W.toSubmodule.smul_mem _ hboth.2)

/-- Sharp irreducibility criterion for `twoDimUnitaryRep n k`: irreducible iff `¬ (n ∣ 2 * k)`. -/
theorem isIrreducible_twoDimUnitaryRep_iff (n k : ℕ) [NeZero n] :
    (twoDimUnitaryRep n k).toRepresentation.IsIrreducible ↔ ¬ (n ∣ 2 * k) :=
  ⟨fun h hd ↦ reducible_twoDimUnitaryRep_of_dvd hd h,
    fun h ↦ isIrreducible_twoDimUnitaryRep_of_not_dvd h⟩

/-- Even-degree irreducibility criterion: irreducible iff `¬ (m ∣ k)`. -/
theorem isIrreducible_twoDimUnitaryRep_even_iff (m k : ℕ) [NeZero m] :
    (twoDimUnitaryRep (2 * m) k).toRepresentation.IsIrreducible ↔ ¬ (m ∣ k) := by
  rw [isIrreducible_twoDimUnitaryRep_iff, Nat.mul_dvd_mul_iff_left two_pos]

/-- Bounded even-degree irreducibility: for `k ≤ m`, irreducible iff `0 < k ∧ k < m`. -/
theorem isIrreducible_twoDimUnitaryRep_even_iff_of_le (m k : ℕ) [NeZero m] (hk : k ≤ m) :
    (twoDimUnitaryRep (2 * m) k).toRepresentation.IsIrreducible ↔ 0 < k ∧ k < m := by
  rw [isIrreducible_twoDimUnitaryRep_even_iff]
  exact ⟨fun h ↦ ⟨Nat.pos_of_ne_zero fun h0 ↦ h (h0 ▸ dvd_zero m),
      lt_of_le_of_ne hk fun hm ↦ h (hm ▸ dvd_refl m)⟩,
    fun ⟨hk0, hkm⟩ hdvd ↦ absurd (Nat.le_of_dvd hk0 hdvd) (not_le_of_gt hkm)⟩

/-- At `k = 0`, `twoDimUnitaryRep (2 * m) 0` is reducible. -/
theorem not_isIrreducible_twoDimUnitaryRep_zero (m : ℕ) [NeZero m] :
    ¬ (twoDimUnitaryRep (2 * m) 0).toRepresentation.IsIrreducible := by
  rw [isIrreducible_twoDimUnitaryRep_even_iff]
  simp

/-- At `k = m`, `twoDimUnitaryRep (2 * m) m` is reducible. -/
theorem not_isIrreducible_twoDimUnitaryRep_half (m : ℕ) [NeZero m] :
    ¬ (twoDimUnitaryRep (2 * m) m).toRepresentation.IsIrreducible := by
  rw [isIrreducible_twoDimUnitaryRep_even_iff]
  simp

private lemma cos_sin_angle_eq_one_zero_iff (n k : ℕ) [NeZero n] (i : ZMod n) :
    Real.cos (dihedralAngle n k i) = 1 ∧ Real.sin (dihedralAngle n k i) = 0 ↔ n ∣ k * i.val := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  constructor
  · rintro ⟨hc, -⟩
    rw [Real.cos_eq_one_iff] at hc
    obtain ⟨z, hz⟩ := hc
    have hz1 := congrArg (· * (n : ℝ)) hz
    rw [dihedralAngle, div_mul_cancel₀ _ hn0] at hz1
    have hzi : (k * i.val : ℕ) = z * n := by
      exact_mod_cast mul_right_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero)
        (by linarith : ((k : ℝ) * i.val) * (2 * Real.pi) = ((z : ℝ) * n) * (2 * Real.pi))
    exact Int.ofNat_dvd.mp ⟨z, by linarith⟩
  · rintro ⟨q, hq⟩
    have hqr : (k : ℝ) * (i.val : ℝ) = (n : ℝ) * (q : ℝ) := by exact_mod_cast hq
    have hang : dihedralAngle n k i = (q : ℤ) * (2 * Real.pi) := by
      rw [dihedralAngle]
      field_simp
      rw [hqr]
      norm_cast
    rw [hang, Real.cos_int_mul_two_pi, ← zero_add ((q : ℤ) * (2 * Real.pi)),
      Real.sin_add_int_mul_two_pi, Real.sin_zero]
    exact ⟨rfl, rfl⟩

/-- Sharp faithfulness criterion: `(twoDimRealMatrixHom n k).ker = ⊥ ↔ Nat.Coprime n k`. -/
theorem ker_twoDimRealMatrixHom_eq_bot_iff (n k : ℕ) [NeZero n] :
    (twoDimRealMatrixHom n k).ker = ⊥ ↔ Nat.Coprime n k := by
  constructor
  · intro hker
    by_contra hnc
    let d := Nat.gcd n k
    have hd1 : 1 < d := by
      rw [Nat.Coprime] at hnc
      have hpos := Nat.gcd_pos_of_pos_left k (NeZero.pos n)
      omega
    have hdn := Nat.gcd_dvd_left n k
    have hdk := Nat.gcd_dvd_right n k
    let i : ZMod n := ((n / d : ℕ) : ZMod n)
    have hival : i.val = n / d := ZMod.val_natCast_of_lt (Nat.div_lt_self (NeZero.pos n) hd1)
    have hi0 : i ≠ 0 := fun h ↦ by
      have hpos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) hdn) (by omega)
      have hv := congrArg ZMod.val h
      rw [hival, ZMod.val_zero] at hv
      omega
    have hdvd : n ∣ k * i.val := by
      rw [hival]
      obtain ⟨u, hu⟩ := hdk
      rw [hu, mul_assoc, mul_left_comm, Nat.mul_div_cancel' hdn]
      exact dvd_mul_left n u
    obtain ⟨hc, hs⟩ := (cos_sin_angle_eq_one_zero_iff n k i).mpr hdvd
    rw [dihedralAngle] at hc hs
    have hker_mem : r i ∈ (twoDimRealMatrixHom n k).ker := by
      rw [MonoidHom.mem_ker]
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp only [twoDimRealMatrixHom_r, Matrix.of_apply, Matrix.one_apply, hc, hs, neg_zero] <;>
        split_ifs with h <;> first | rfl | exact absurd h (by decide)
    rw [hker, Subgroup.mem_bot] at hker_mem
    exact hi0 (r.inj hker_mem)
  · intro hcop
    rw [eq_bot_iff]
    intro g hg
    rw [MonoidHom.mem_ker] at hg
    rcases g with i | i
    · have hc : Real.cos (dihedralAngle n k i) = 1 := by
        simpa [twoDimRealMatrixHom_r, dihedralAngle] using congrFun (congrFun hg 0) 0
      have hs : Real.sin (dihedralAngle n k i) = 0 := by
        simpa [twoDimRealMatrixHom_r, dihedralAngle] using congrFun (congrFun hg 1) 0
      have hidvd := hcop.dvd_of_dvd_mul_left ((cos_sin_angle_eq_one_zero_iff n k i).mp ⟨hc, hs⟩)
      rw [(ZMod.val_eq_zero i).mp (Nat.eq_zero_of_dvd_of_lt hidvd (ZMod.val_lt i)), r_zero]
      exact Subgroup.mem_bot.mpr rfl
    · exfalso
      have hdet := congrArg Matrix.det hg
      have hcs := Real.cos_sq_add_sin_sq (dihedralAngle n k i)
      simp only [twoDimRealMatrixHom_sr, Matrix.det_fin_two, Matrix.of_apply,
        Matrix.det_one] at hdet
      rw [dihedralAngle] at hcs
      linarith

/-- Sharp injectivity criterion for `twoDimUnitaryRep n k`: injective iff `Nat.Coprime n k`. -/
theorem injective_twoDimUnitaryRep_iff (n k : ℕ) [NeZero n] :
    Function.Injective (twoDimUnitaryRep n k) ↔ Nat.Coprime n k := by
  have hker : (twoDimUnitaryRep n k).toMonoidHom.ker = (twoDimRealMatrixHom n k).ker := by
    ext g
    simp only [MonoidHom.mem_ker, ContRepresentation.toMonoidHom_apply]
    refine ⟨fun hg ↦ ?_, fun hg ↦ ContinuousLinearMap.ext fun v ↦ by
      ext i; simp [ofLp_twoDimUnitaryRep_apply, hg]⟩
    ext a b
    have hev := congrFun (congrArg WithLp.ofLp
      (DFunLike.congr_fun hg (EuclideanSpace.basisFun (Fin 2) ℂ b))) a
    rw [one_apply_eq_self, ofLp_twoDimUnitaryRep_apply, coe_twoDimUnitaryMatrixHom] at hev
    exact Complex.ofReal_injective (by
      fin_cases b <;> fin_cases a <;>
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hev)
  change Function.Injective (twoDimUnitaryRep n k).toMonoidHom ↔ _
  rw [← MonoidHom.ker_eq_bot_iff, hker, ker_twoDimRealMatrixHom_eq_bot_iff]

end TwoDimensional

/-! ### 2. Pairwise Inequivalence, Completeness, and Concrete Witnesses (`D_4`, `D_6`) -/

section CompletenessAndWitnesses

/-- Dimension function `1` on `Fin 4` and `2` on `Fin (m - 1)` for indexing irreps of
`DihedralGroup (2 * m)`. -/
abbrev evenIrrepDim (m : ℕ) : Fin 4 ⊕ Fin (m - 1) → ℕ
  | .inl _ => 1
  | .inr _ => 2

/-- Complete family of `m + 3` irreducible complex unitary representations of `DihedralGroup
(2 * m)` (`0 < m`). -/
@[expose] noncomputable def evenIrrepFamily (m : ℕ) [NeZero m] (i : Fin 4 ⊕ Fin (m - 1)) :
    ContRepresentation ℂ (DihedralGroup (2 * m)) (EuclideanSpace ℂ (Fin (evenIrrepDim m i))) :=
  match i with
  | .inl a => oneDimFamily m a
  | .inr j => twoDimUnitaryRep (2 * m) (j.val + 1)

/-- Every representation in `evenIrrepFamily m` is unitary. -/
theorem isUnitary_evenIrrepFamily (m : ℕ) [NeZero m] (i : Fin 4 ⊕ Fin (m - 1)) :
    (evenIrrepFamily m i).IsUnitary := by
  rcases i with a | j
  · exact isUnitary_oneDimFamily m a
  · exact isUnitary_twoDimUnitaryRep (2 * m) (j.val + 1)

/-- Every representation in `evenIrrepFamily m` is irreducible. -/
theorem isIrreducible_evenIrrepFamily (m : ℕ) [NeZero m] (i : Fin 4 ⊕ Fin (m - 1)) :
    (evenIrrepFamily m i).toRepresentation.IsIrreducible := by
  rcases i with a | j
  · exact isIrreducible_oneDimFamily m a
  · rw [evenIrrepFamily, isIrreducible_twoDimUnitaryRep_even_iff_of_le m (j.val + 1) (by omega)]
    exact ⟨Nat.succ_pos _, by omega⟩

/-- The `m + 3` irreducible representations in `evenIrrepFamily m` are pairwise inequivalent. -/
theorem pairwise_isEmpty_equiv_evenIrrepFamily (m : ℕ) [NeZero m] :
    Pairwise fun i j : Fin 4 ⊕ Fin (m - 1) ↦
      IsEmpty ((evenIrrepFamily m i).toRepresentation.Equiv
        (evenIrrepFamily m j).toRepresentation) := by
  intro i j hij
  rcases i with a | j₁ <;> rcases j with b | j₂
  · exact pairwise_isEmpty_equiv_oneDimFamily m fun h ↦ hij (congrArg Sum.inl h)
  · refine ⟨fun e ↦ ?_⟩
    have hch := congrFun (Representation.char_iso e) 1
    simp at hch
  · refine ⟨fun e ↦ ?_⟩
    have hch := congrFun (Representation.char_iso e) 1
    simp at hch
  · refine ⟨fun e ↦ ?_⟩
    have hne : j₁.val ≠ j₂.val := fun h ↦ hij (congrArg Sum.inr (Fin.ext h))
    have hval1 : (1 : ZMod (2 * m)).val = 1 := ZMod.val_one'' (by omega)
    have hch := congrFun (Representation.char_iso e) (r 1)
    simp only [evenIrrepFamily, character_twoDimUnitaryRep_r, hval1] at hch
    have hr := Complex.ofReal_injective hch
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
    have hangle (j : Fin (m - 1)) :
        2 * Real.pi * ((j.val + 1 : ℕ) : ℝ) * (1 : ℕ) / ((2 * m : ℕ) : ℝ) =
          Real.pi * ((j.val + 1 : ℕ) : ℝ) / (m : ℝ) := by
      push_cast
      field_simp
    rw [hangle j₁, hangle j₂] at hr
    have hcos : Real.cos (Real.pi * ((j₁.val + 1 : ℕ) : ℝ) / m) =
        Real.cos (Real.pi * ((j₂.val + 1 : ℕ) : ℝ) / m) := by linarith
    have hmem (j : Fin (m - 1)) :
        Real.pi * ((j.val + 1 : ℕ) : ℝ) / (m : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi := by
      refine ⟨by positivity, (div_le_iff₀ hm_pos).mpr ?_⟩
      have hle : ((j.val + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : j.val + 1 ≤ m)
      nlinarith [Real.pi_pos]
    have hinj := Real.strictAntiOn_cos.injOn (hmem j₁) (hmem j₂) hcos
    have h1 : ((j₁.val + 1 : ℕ) : ℝ) = ((j₂.val + 1 : ℕ) : ℝ) :=
      mul_right_cancel₀ (div_ne_zero Real.pi_ne_zero hm_pos.ne') (by linear_combination hinj :
        ((j₁.val + 1 : ℕ) : ℝ) * (Real.pi / m) = ((j₂.val + 1 : ℕ) : ℝ) * (Real.pi / m))
    push_cast at h1
    exact hne (by exact_mod_cast (by linarith : (j₁.val : ℝ) = j₂.val))

/-- Completeness: every irreducible complex representation of `DihedralGroup (2 * m)` (`0 < m`)
is equivalent to a unique member of `evenIrrepFamily m`. -/
theorem existsUnique_nonempty_equiv_evenIrrepFamily {m : ℕ} [NeZero m] {W : Type*}
    [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ (DihedralGroup (2 * m)) W)
    [σ.IsIrreducible] :
    ∃! i : Fin 4 ⊕ Fin (m - 1),
      Nonempty (σ.Equiv (evenIrrepFamily m i).toRepresentation) := by
  let _ : Invertible (Nat.card (DihedralGroup (2 * m)) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr (by rw [DihedralGroup.nat_card]; exact NeZero.ne _))
  have _ : ∀ i, (evenIrrepFamily m i).toRepresentation.IsIrreducible :=
    isIrreducible_evenIrrepFamily m
  have hm1 : 1 ≤ m := NeZero.pos m
  have hcard : Nat.card (Fin 4 ⊕ Fin (m - 1)) = Nat.card (ConjClasses (DihedralGroup (2 * m))) := by
    rw [card_conjClasses_even (by omega), Nat.card_sum, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin]
    omega
  obtain ⟨i, hi⟩ := TauCeti.ClassFunction.exists_nonempty_equiv
    (fun i ↦ (evenIrrepFamily m i).toRepresentation)
    (pairwise_isEmpty_equiv_evenIrrepFamily m) hcard σ
  refine ⟨i, hi, fun j hj ↦ ?_⟩
  by_contra hji
  exact (pairwise_isEmpty_equiv_evenIrrepFamily m hji).elim' (hj.some.symm.trans hi.some)

/-- Explicit 5-way classification of every complex irreducible representation of `DihedralGroup
(2 * m)` (`0 < m`). -/
theorem exists_nonempty_equiv_even_irrep {m : ℕ} [NeZero m] {W : Type*} [AddCommGroup W]
    [Module ℂ W] (σ : Representation ℂ (DihedralGroup (2 * m)) W) [σ.IsIrreducible] :
    Nonempty (σ.Equiv (oneDimTriv m).toRepresentation) ∨
      Nonempty (σ.Equiv (oneDimRot m).toRepresentation) ∨
      Nonempty (σ.Equiv (oneDimEven₀ m).toRepresentation) ∨
      Nonempty (σ.Equiv (oneDimEven₁ m).toRepresentation) ∨
      ∃ k : ℕ, 1 ≤ k ∧ k < m ∧
        Nonempty (σ.Equiv (twoDimUnitaryRep (2 * m) k).toRepresentation) := by
  obtain ⟨i, hi, -⟩ := existsUnique_nonempty_equiv_evenIrrepFamily σ
  rcases i with a | j
  · fin_cases a <;> [exact Or.inl hi; exact Or.inr (Or.inl hi);
      exact Or.inr (Or.inr (Or.inl hi)); exact Or.inr (Or.inr (Or.inr (Or.inl hi)))]
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j.val + 1, Nat.succ_pos _, by omega, hi⟩)))

/-- Every complex irreducible representation of `DihedralGroup (2 * m)` (`0 < m`) has dimension
`1` or `2`. -/
theorem finrank_eq_one_or_two_of_isIrreducible_even {m : ℕ} [NeZero m] {W : Type*}
    [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ (DihedralGroup (2 * m)) W)
    [σ.IsIrreducible] : Module.finrank ℂ W = 1 ∨ Module.finrank ℂ W = 2 := by
  obtain ⟨i, ⟨e⟩, -⟩ := existsUnique_nonempty_equiv_evenIrrepFamily σ
  rw [e.toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]
  rcases i with _ | _ <;> [exact Or.inl rfl; exact Or.inr rfl]

/-! #### Concrete Witnesses on `D_4` (`m = 2`) and `D_6` (`m = 3`) -/

private lemma dihedralAngle_one_eq {n k : ℕ} (hn : 1 < n) :
    2 * Real.pi * (k : ℝ) * (((1 : ZMod n).val : ℕ) : ℝ) / (n : ℕ) =
      2 * Real.pi * (k : ℝ) / n := by
  rw [ZMod.val_one'' (by omega), Nat.cast_one, mul_one]

/-- `DihedralGroup 4` has `5` conjugacy classes. -/
theorem card_conjClasses_dihedralGroup_four_eq :
    Nat.card (ConjClasses (DihedralGroup 4)) = 5 := card_conjClasses_even (m := 2) (by decide)

/-- `twoDimUnitaryRep 4 1` is irreducible. -/
theorem isIrreducible_twoDimUnitaryRep_four_one :
    (twoDimUnitaryRep 4 1).toRepresentation.IsIrreducible :=
  (isIrreducible_twoDimUnitaryRep_iff 4 1).mpr (by decide)

/-- `twoDimUnitaryRep 4 1` is faithful. -/
theorem injective_twoDimUnitaryRep_four_one : Function.Injective (twoDimUnitaryRep 4 1) :=
  (injective_twoDimUnitaryRep_iff 4 1).mpr (by decide)

/-- Explicit `π/2`-rotation matrix `[[0, -1], [1, 0]]` of `twoDimRealMatrixHom 4 1 (r 1)`. -/
theorem twoDimRealMatrixHom_four_one_r_one :
    twoDimRealMatrixHom 4 1 (r 1) = Matrix.of fun a b : Fin 2 ↦
      match a, b with
      | 0, 0 => 0
      | 0, 1 => -1
      | 1, 0 => 1
      | 1, 1 => 0 := by
  have hang : 2 * Real.pi * ((1 : ℕ) : ℝ) * (((1 : ZMod 4).val : ℕ) : ℝ) / (4 : ℕ) =
      Real.pi / 2 := by
    rw [dihedralAngle_one_eq (by decide)]
    push_cast
    ring
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp only [twoDimRealMatrixHom_r, Matrix.of_apply, hang, Real.cos_pi_div_two,
      Real.sin_pi_div_two]

/-- Character values of `twoDimUnitaryRep 4 1` on `(1, r 1, r 2, sr 0, sr 1)` equal
`(2, 0, -2, 0, 0)`. -/
theorem character_twoDimUnitaryRep_four_one_values :
    (twoDimUnitaryRep 4 1).toRepresentation.character 1 = 2 ∧
      (twoDimUnitaryRep 4 1).toRepresentation.character (r 1) = 0 ∧
      (twoDimUnitaryRep 4 1).toRepresentation.character (r 2) = -2 ∧
      (twoDimUnitaryRep 4 1).toRepresentation.character (sr 0) = 0 ∧
      (twoDimUnitaryRep 4 1).toRepresentation.character (sr 1) = 0 := by
  have hr1 : 2 * Real.pi * ((1 : ℕ) : ℝ) * (((1 : ZMod 4).val : ℕ) : ℝ) / (4 : ℕ) =
      Real.pi / 2 := by
    rw [dihedralAngle_one_eq (by decide)]
    push_cast
    ring
  have hr2 : 2 * Real.pi * ((1 : ℕ) : ℝ) * (((2 : ZMod 4).val : ℕ) : ℝ) / (4 : ℕ) = Real.pi := by
    rw [show (2 : ZMod 4).val = 2 from rfl]
    push_cast
    ring
  refine ⟨by rw [Representation.char_one, finrank_euclideanSpace_fin]; norm_num,
    by rw [character_twoDimUnitaryRep_r, hr1, Real.cos_pi_div_two]; simp,
    by rw [character_twoDimUnitaryRep_r, hr2, Real.cos_pi]; norm_num,
    character_twoDimUnitaryRep_sr 4 1 0, character_twoDimUnitaryRep_sr 4 1 1⟩

/-- Every complex irrep of `DihedralGroup 4` is equivalent to one of the 4 linear irreps or
`twoDimUnitaryRep 4 1`. -/
theorem exists_nonempty_equiv_dihedralGroup_four {W : Type*} [AddCommGroup W] [Module ℂ W]
    (σ : Representation ℂ (DihedralGroup 4) W) [σ.IsIrreducible] :
    Nonempty (σ.Equiv (oneDimTriv 2).toRepresentation) ∨
      Nonempty (σ.Equiv (oneDimRot 2).toRepresentation) ∨
      Nonempty (σ.Equiv (oneDimEven₀ 2).toRepresentation) ∨
      Nonempty (σ.Equiv (oneDimEven₁ 2).toRepresentation) ∨
      Nonempty (σ.Equiv (twoDimUnitaryRep 4 1).toRepresentation) := by
  rcases exists_nonempty_equiv_even_irrep (m := 2) σ with h | h | h | h | ⟨k, _, _, hk⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · obtain rfl : k = 1 := by omega
    have h2 : twoDimUnitaryRep (2 * 2) 1 = twoDimUnitaryRep 4 1 := by congr 1
    exact Or.inr (Or.inr (Or.inr (Or.inr (h2 ▸ hk))))

/-- `DihedralGroup 6` has `6` conjugacy classes. -/
theorem card_conjClasses_dihedralGroup_six :
    Nat.card (ConjClasses (DihedralGroup 6)) = 6 := card_conjClasses_even (m := 3) (by decide)

/-- `twoDimUnitaryRep 6 1` is irreducible. -/
theorem isIrreducible_twoDimUnitaryRep_six_one :
    (twoDimUnitaryRep 6 1).toRepresentation.IsIrreducible :=
  (isIrreducible_twoDimUnitaryRep_iff 6 1).mpr (by decide)

/-- `twoDimUnitaryRep 6 2` is irreducible. -/
theorem isIrreducible_twoDimUnitaryRep_six_two :
    (twoDimUnitaryRep 6 2).toRepresentation.IsIrreducible :=
  (isIrreducible_twoDimUnitaryRep_iff 6 2).mpr (by decide)

/-- `twoDimUnitaryRep 6 1` and `twoDimUnitaryRep 6 2` are inequivalent. -/
theorem isEmpty_equiv_twoDimUnitaryRep_six_one_two :
    IsEmpty ((twoDimUnitaryRep 6 1).toRepresentation.Equiv
      (twoDimUnitaryRep 6 2).toRepresentation) :=
  pairwise_isEmpty_equiv_evenIrrepFamily 3
    (by decide : (Sum.inr ⟨0, by omega⟩ : Fin 4 ⊕ Fin 2) ≠ Sum.inr ⟨1, by omega⟩)

/-- `twoDimUnitaryRep 6 1` is faithful. -/
theorem injective_twoDimUnitaryRep_six_one : Function.Injective (twoDimUnitaryRep 6 1) :=
  (injective_twoDimUnitaryRep_iff 6 1).mpr (by decide)

/-- `twoDimUnitaryRep 6 2` is not injective. -/
theorem not_injective_twoDimUnitaryRep_six_two : ¬ Function.Injective (twoDimUnitaryRep 6 2) := by
  rw [injective_twoDimUnitaryRep_iff]
  decide

/-- Explicit matrix of `twoDimRealMatrixHom 6 1 (r 1)` with entries `1/2` and `±√3/2`. -/
theorem twoDimRealMatrixHom_six_one_r_one :
    twoDimRealMatrixHom 6 1 (r 1) = Matrix.of fun a b : Fin 2 ↦
      match a, b with
      | 0, 0 => 1 / 2
      | 0, 1 => -(√3 / 2)
      | 1, 0 => √3 / 2
      | 1, 1 => 1 / 2 := by
  have hang : 2 * Real.pi * ((1 : ℕ) : ℝ) * (((1 : ZMod 6).val : ℕ) : ℝ) / (6 : ℕ) =
      Real.pi / 3 := by
    rw [dihedralAngle_one_eq (by decide)]
    push_cast
    ring
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp only [twoDimRealMatrixHom_r, Matrix.of_apply, hang, Real.cos_pi_div_three,
      Real.sin_pi_div_three]

/-- Character value of `twoDimUnitaryRep 6 1` at `r 1` equals `1`. -/
theorem character_twoDimUnitaryRep_six_one_r_one :
    (twoDimUnitaryRep 6 1).toRepresentation.character (r 1) = 1 := by
  have hang : 2 * Real.pi * ((1 : ℕ) : ℝ) * (((1 : ZMod 6).val : ℕ) : ℝ) / (6 : ℕ) =
      Real.pi / 3 := by
    rw [dihedralAngle_one_eq (by decide)]
    push_cast
    ring
  rw [character_twoDimUnitaryRep_r, hang, Real.cos_pi_div_three]
  norm_num

/-- Character value of `twoDimUnitaryRep 6 2` at `r 1` equals `-1`. -/
theorem character_twoDimUnitaryRep_six_two_r_one :
    (twoDimUnitaryRep 6 2).toRepresentation.character (r 1) = -1 := by
  have hang : 2 * Real.pi * ((2 : ℕ) : ℝ) * (((1 : ZMod 6).val : ℕ) : ℝ) / (6 : ℕ) =
      Real.pi - Real.pi / 3 := by
    rw [dihedralAngle_one_eq (by decide)]
    push_cast
    ring
  rw [character_twoDimUnitaryRep_r, hang, Real.cos_pi_sub, Real.cos_pi_div_three]
  norm_num

/-- Every complex irrep of `DihedralGroup 6` is equivalent to one of the 4 linear irreps,
`twoDimUnitaryRep 6 1`, or `twoDimUnitaryRep 6 2`. -/
theorem exists_nonempty_equiv_dihedralGroup_six {W : Type*} [AddCommGroup W] [Module ℂ W]
    (σ : Representation ℂ (DihedralGroup 6) W) [σ.IsIrreducible] :
    Nonempty (σ.Equiv (oneDimTriv 3).toRepresentation) ∨
      Nonempty (σ.Equiv (oneDimRot 3).toRepresentation) ∨
      Nonempty (σ.Equiv (oneDimEven₀ 3).toRepresentation) ∨
      Nonempty (σ.Equiv (oneDimEven₁ 3).toRepresentation) ∨
      Nonempty (σ.Equiv (twoDimUnitaryRep 6 1).toRepresentation) ∨
      Nonempty (σ.Equiv (twoDimUnitaryRep 6 2).toRepresentation) := by
  rcases exists_nonempty_equiv_even_irrep (m := 3) σ with h | h | h | h | ⟨k, _, _, hk⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · have h2 : twoDimUnitaryRep (2 * 3) k = twoDimUnitaryRep 6 k := by congr 1
    rw [h2] at hk
    rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hk))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hk))))

end CompletenessAndWitnesses

end DihedralGroup
