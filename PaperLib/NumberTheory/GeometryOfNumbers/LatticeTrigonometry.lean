module

public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Planar Lattice Trigonometry: Determinants, Integer Lengths, and Integer Sines

Foundational planar lattice trigonometry over `Fin 2 → ℤ`: planar determinants, integer segment
lengths, primitive lattice vectors and primitive ray directions, exact lattice-point counts on
closed and open integer segments, rational angles, integer sines, and integer congruences.

## Main declarations

- **Planar determinant**: `ZLattice.vecDet`, `ZLattice.vecDet_def`, `ZLattice.vecDet_eq_det_ofCols`,
  `ZLattice.vecDet_mulVec`, `ZLattice.abs_vecDet_mulVec_gl`, `ZLattice.vecDet_smul_eq`.
- **Integer segment length and lattice-point counts**: `ZLattice.intLength`,
  `ZLattice.intLength_def`, `ZLattice.intLength_affineEquiv`, `ZLattice.intLength_mulVec_gl`,
  `ZLattice.closedSegmentInt`, `ZLattice.openSegmentInt`,
  `ZLattice.closedSegmentInt_eq_image_range`, `ZLattice.openSegmentInt_eq_image_Ico`,
  `ZLattice.ncard_closedSegment_int_eq_intLength_add_one`,
  `ZLattice.card_openSegment_int_eq_intLength_sub_one`.
- **Primitive lattice vectors and ray directions**: `ZLattice.IsPrimitiveVec`,
  `ZLattice.IsPrimitiveVec.exists_bezout`, `ZLattice.isPrimitiveVec_iff_exists_gl`,
  `ZLattice.IsPrimitiveVec.mulVec_gl`, `ZLattice.primitiveDir`,
  `ZLattice.intLength_smul_primitiveDir`, `ZLattice.sub_eq_intLength_smul_primitiveDir`,
  `ZLattice.isPrimitiveVec_primitiveDir`, `ZLattice.primitiveDir_smul_pos`,
  `ZLattice.primitiveDir_linearEquiv`, `ZLattice.primitiveDir_mulVec_gl`.
- **Rational angles, integer sines, and integer congruences**: `ZLattice.IsRationalAngle`,
  `ZLattice.intSine`, `ZLattice.intLength_mul_intLength_dvd_abs_vecDet`,
  `ZLattice.intSine_eq_abs_vecDet_primitiveDir`, `ZLattice.intSine_affineEquiv`,
  `ZLattice.intSine_mulVec_gl`, `ZLattice.IsIntCongruent`, `ZLattice.IsIntCongruentAngle`,
  `ZLattice.IsIntCongruentAngle.intSine_eq`.
- **Domain-authentic witnesses**: `ZLattice.intLength_and_intSine_witness`,
  `ZLattice.exists_and_not_isPrimitiveVec_witness`,
  `ZLattice.exists_and_not_isRationalAngle_witness`,
  `ZLattice.exists_and_not_isIntCongruent_witness`,
  `ZLattice.exists_and_not_isIntCongruentAngle_witness`.
-/

@[expose] public section

open scoped Affine Matrix

namespace ZLattice

/-! ### Planar Determinant -/

/-- Planar determinant `u 0 * v 1 - u 1 * v 0` of two integer vectors `u, v : Fin 2 → ℤ`. -/
def vecDet (u v : Fin 2 → ℤ) : ℤ :=
  u 0 * v 1 - u 1 * v 0

/-- Defining formula for `ZLattice.vecDet`. -/
theorem vecDet_def (u v : Fin 2 → ℤ) : vecDet u v = u 0 * v 1 - u 1 * v 0 := rfl

@[simp, grind =]
theorem vecDet_self (u : Fin 2 → ℤ) : vecDet u u = 0 := by
  simp only [vecDet]; ring

@[simp, grind =]
theorem vecDet_zero_left (v : Fin 2 → ℤ) : vecDet 0 v = 0 := by
  simp [vecDet]

@[simp, grind =]
theorem vecDet_zero_right (u : Fin 2 → ℤ) : vecDet u 0 = 0 := by
  simp [vecDet]

theorem vecDet_swap (u v : Fin 2 → ℤ) : vecDet v u = -vecDet u v := by
  simp only [vecDet]; ring

@[simp, grind =]
theorem vecDet_neg_left (u v : Fin 2 → ℤ) : vecDet (-u) v = -vecDet u v := by
  simp only [vecDet, Pi.neg_apply]; ring

@[simp, grind =]
theorem vecDet_neg_right (u v : Fin 2 → ℤ) : vecDet u (-v) = -vecDet u v := by
  simp only [vecDet, Pi.neg_apply]; ring

@[simp, grind =]
theorem vecDet_add_left (u₁ u₂ v : Fin 2 → ℤ) :
    vecDet (u₁ + u₂) v = vecDet u₁ v + vecDet u₂ v := by
  simp only [vecDet, Pi.add_apply]; ring

@[simp, grind =]
theorem vecDet_add_right (u v₁ v₂ : Fin 2 → ℤ) :
    vecDet u (v₁ + v₂) = vecDet u v₁ + vecDet u v₂ := by
  simp only [vecDet, Pi.add_apply]; ring

@[simp, grind =]
theorem vecDet_sub_left (u₁ u₂ v : Fin 2 → ℤ) :
    vecDet (u₁ - u₂) v = vecDet u₁ v - vecDet u₂ v := by
  simp only [vecDet, Pi.sub_apply]; ring

@[simp, grind =]
theorem vecDet_sub_right (u v₁ v₂ : Fin 2 → ℤ) :
    vecDet u (v₁ - v₂) = vecDet u v₁ - vecDet u v₂ := by
  simp only [vecDet, Pi.sub_apply]; ring

@[grind =]
theorem vecDet_smul_left (c : ℤ) (u v : Fin 2 → ℤ) :
    vecDet (c • u) v = c * vecDet u v := by
  simp only [vecDet, Pi.smul_apply, smul_eq_mul]; ring

@[grind =]
theorem vecDet_smul_right (c : ℤ) (u v : Fin 2 → ℤ) :
    vecDet u (c • v) = c * vecDet u v := by
  simp only [vecDet, Pi.smul_apply, smul_eq_mul]; ring

/-- `vecDet u v` coincides with the determinant of the `2 × 2` matrix with columns `u` and `v`. -/
theorem vecDet_eq_det_ofCols (u v : Fin 2 → ℤ) :
    vecDet u v = (Matrix.of fun i j : Fin 2 ↦ if j = 0 then u i else v i).det := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [Matrix.det_fin_two]
  simp only [vecDet, Matrix.of_apply, ↓reduceIte, h10]
  ring

/-- Matrix-vector multiplication scales `vecDet` by `M.det`. -/
theorem vecDet_mulVec (M : Matrix (Fin 2) (Fin 2) ℤ) (u v : Fin 2 → ℤ) :
    vecDet (M *ᵥ u) (M *ᵥ v) = M.det * vecDet u v := by
  rw [Matrix.det_fin_two]
  simp only [vecDet, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

private lemma abs_det_gl_eq_one (C : GL (Fin 2) ℤ) :
    |(C : Matrix (Fin 2) (Fin 2) ℤ).det| = 1 :=
  Int.isUnit_iff_abs_eq.mp C.det.isUnit

/-- Any unimodular matrix `C : GL (Fin 2) ℤ` preserves `|vecDet u v|`. -/
@[simp]
theorem abs_vecDet_mulVec_gl (C : GL (Fin 2) ℤ) (u v : Fin 2 → ℤ) :
    |vecDet ((C : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ u) ((C : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v)| =
      |vecDet u v| := by
  rw [vecDet_mulVec, abs_mul, abs_det_gl_eq_one, one_mul]

/-- Cramer's expansion of an arbitrary planar vector `P` along two vectors `u, v`. -/
theorem vecDet_smul_eq (u v P : Fin 2 → ℤ) :
    vecDet u v • P = vecDet P v • u + vecDet u P • v := by
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, vecDet, Pi.smul_apply, Pi.add_apply, smul_eq_mul] <;>
    ring

/-! ### Integer Segment Length and Lattice-Point Characterization -/

/-- The **integer length** `lℓ(AB)` of a planar integer segment `[A, B]`, defined as
`Int.gcd (B 0 - A 0) (B 1 - A 1)`. -/
def intLength (A B : Fin 2 → ℤ) : ℕ :=
  Int.gcd (B 0 - A 0) (B 1 - A 1)

/-- Defining formula for `ZLattice.intLength`. -/
theorem intLength_def (A B : Fin 2 → ℤ) :
    intLength A B = Int.gcd (B 0 - A 0) (B 1 - A 1) := rfl

@[simp, grind =]
theorem intLength_self (A : Fin 2 → ℤ) : intLength A A = 0 := by
  simp [intLength]

@[simp, grind =]
theorem intLength_sub_zero (v : Fin 2 → ℤ) : intLength 0 v = Int.gcd (v 0) (v 1) := by
  simp [intLength]

theorem intLength_eq_intLength_zero_sub (A B : Fin 2 → ℤ) :
    intLength A B = intLength 0 (B - A) := by
  simp [intLength]

theorem intLength_comm (A B : Fin 2 → ℤ) : intLength A B = intLength B A := by
  have h0 : A 0 - B 0 = -(B 0 - A 0) := by ring
  have h1 : A 1 - B 1 = -(B 1 - A 1) := by ring
  rw [intLength_def, intLength_def, h0, h1, Int.neg_gcd, Int.gcd_neg]

@[simp, grind =]
theorem intLength_eq_zero_iff {A B : Fin 2 → ℤ} : intLength A B = 0 ↔ A = B := by
  rw [intLength_def, Int.gcd_eq_zero_iff]
  refine ⟨fun ⟨h0, h1⟩ ↦ ?_, fun h ↦ by subst h; simp⟩
  ext i
  fin_cases i
  · change A 0 = B 0; omega
  · change A 1 = B 1; omega

theorem intLength_pos_of_ne {A B : Fin 2 → ℤ} (h : A ≠ B) : 0 < intLength A B :=
  Nat.pos_of_ne_zero (mt intLength_eq_zero_iff.mp h)

private lemma natCast_dvd_coords_iff_exists_smul (v : Fin 2 → ℤ) (d : ℕ) :
    ((d : ℤ) ∣ v 0 ∧ (d : ℤ) ∣ v 1) ↔ ∃ w : Fin 2 → ℤ, v = (d : ℤ) • w := by
  refine ⟨fun ⟨⟨w0, hw0⟩, ⟨w1, hw1⟩⟩ ↦ ⟨![w0, w1], ?_⟩, fun ⟨w, hw⟩ ↦ ?_⟩
  · ext i
    fin_cases i
    · simpa [smul_eq_mul] using hw0
    · simpa [smul_eq_mul] using hw1
  · subst hw
    exact ⟨⟨w 0, by simp⟩, ⟨w 1, by simp⟩⟩

private lemma int_gcd_linearEquiv_le (e : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ)) (v : Fin 2 → ℤ) :
    Int.gcd (e v 0) (e v 1) ∣ Int.gcd (v 0) (v 1) := by
  rw [← Int.natCast_dvd_natCast, Int.dvd_coe_gcd_iff, natCast_dvd_coords_iff_exists_smul]
  have hev : (Int.gcd (e v 0) (e v 1) : ℤ) ∣ e v 0 ∧
      (Int.gcd (e v 0) (e v 1) : ℤ) ∣ e v 1 :=
    ⟨Int.gcd_dvd_left _ _, Int.gcd_dvd_right _ _⟩
  obtain ⟨w, hw⟩ := (natCast_dvd_coords_iff_exists_smul (e v) _).mp hev
  exact ⟨e.symm w, by rw [← map_smul, ← hw, e.symm_apply_apply]⟩

private lemma int_gcd_linearEquiv (e : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ)) (v : Fin 2 → ℤ) :
    Int.gcd (e v 0) (e v 1) = Int.gcd (v 0) (v 1) :=
  Nat.dvd_antisymm (int_gcd_linearEquiv_le e v)
    (by simpa using int_gcd_linearEquiv_le e.symm (e v))

/-- Integer affine equivalences `(Fin 2 → ℤ) ≃ᵃ[ℤ] (Fin 2 → ℤ)` preserve `intLength`. -/
@[simp]
theorem intLength_affineEquiv (f : (Fin 2 → ℤ) ≃ᵃ[ℤ] (Fin 2 → ℤ)) (A B : Fin 2 → ℤ) :
    intLength (f A) (f B) = intLength A B := by
  have hsub : f B - f A = f.linear (B - A) := by
    simpa [vsub_eq_sub] using (f.toAffineMap.linear_apply_vsub B A).symm
  calc intLength (f A) (f B)
      = Int.gcd ((f B - f A) 0) ((f B - f A) 1) := rfl
    _ = Int.gcd (f.linear (B - A) 0) (f.linear (B - A) 1) := by rw [hsub]
    _ = Int.gcd ((B - A) 0) ((B - A) 1) := int_gcd_linearEquiv f.linear (B - A)
    _ = intLength A B := rfl

/-- Unimodular matrices `C : GL (Fin 2) ℤ` preserve `intLength`. -/
@[simp]
theorem intLength_mulVec_gl (C : GL (Fin 2) ℤ) (A B : Fin 2 → ℤ) :
    intLength ((C : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ A) ((C : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ B) =
      intLength A B := by
  let e : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ) := (Matrix.GeneralLinearGroup.toLin C).toLinearEquiv
  simpa [e] using intLength_affineEquiv e.toAffineEquiv A B

/-! ### Primitive Lattice Vectors and Primitive Ray Directions -/

/-- A planar integer vector `v : Fin 2 → ℤ` is **primitive** if its coordinates are coprime
(`Int.gcd (v 0) (v 1) = 1`). -/
def IsPrimitiveVec (v : Fin 2 → ℤ) : Prop :=
  Int.gcd (v 0) (v 1) = 1

/-- Defining equation for `ZLattice.IsPrimitiveVec`. -/
theorem isPrimitiveVec_def (v : Fin 2 → ℤ) :
    IsPrimitiveVec v = (Int.gcd (v 0) (v 1) = 1) := rfl

@[simp, grind =]
theorem isPrimitiveVec_iff {v : Fin 2 → ℤ} :
    IsPrimitiveVec v ↔ Int.gcd (v 0) (v 1) = 1 := Iff.rfl

theorem isPrimitiveVec_iff_intLength_zero {v : Fin 2 → ℤ} :
    IsPrimitiveVec v ↔ intLength 0 v = 1 := by
  simp [IsPrimitiveVec]

theorem IsPrimitiveVec.ne_zero {v : Fin 2 → ℤ} (hv : IsPrimitiveVec v) : v ≠ 0 := by
  intro h
  subst h
  simp [IsPrimitiveVec] at hv

/-- Every primitive integer vector `v` admits a Bézout partner `w` with `vecDet v w = 1`. -/
theorem IsPrimitiveVec.exists_bezout {v : Fin 2 → ℤ} (hv : IsPrimitiveVec v) :
    ∃ w : Fin 2 → ℤ, vecDet v w = 1 := by
  have hbez := Int.gcd_eq_gcd_ab (v 0) (v 1)
  rw [hv, Nat.cast_one] at hbez
  refine ⟨![-Int.gcdB (v 0) (v 1), Int.gcdA (v 0) (v 1)], ?_⟩
  simp only [vecDet, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linarith

/-- A planar integer vector `v` is primitive if and only if it is the image of `![1, 0]` under some
`C : GL (Fin 2) ℤ` (in fact with `det C = 1`). -/
theorem isPrimitiveVec_iff_exists_gl {v : Fin 2 → ℤ} :
    IsPrimitiveVec v ↔
      ∃ C : GL (Fin 2) ℤ, (C : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![1, 0] = v := by
  refine ⟨fun hv ↦ ?_, fun ⟨C, hC⟩ ↦ ?_⟩
  · obtain ⟨w, hw⟩ := hv.exists_bezout
    let M : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if j = 0 then v i else w i
    have hdet : M.det = 1 := by
      rw [← vecDet_eq_det_ofCols, hw]
    let C : GL (Fin 2) ℤ := Matrix.GeneralLinearGroup.mk'' M (by rw [hdet]; exact isUnit_one)
    refine ⟨C, ?_⟩
    ext i
    fin_cases i <;> simp [C, M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [← hC, isPrimitiveVec_iff_intLength_zero]
    have h0 : ((C : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ (0 : Fin 2 → ℤ)) = 0 := Matrix.mulVec_zero _
    rw [← h0, intLength_mulVec_gl]
    simp [intLength]

/-- Unimodular matrices preserve primitivity of planar integer vectors. -/
theorem IsPrimitiveVec.mulVec_gl {v : Fin 2 → ℤ} (hv : IsPrimitiveVec v) (C : GL (Fin 2) ℤ) :
    IsPrimitiveVec ((C : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v) := by
  rw [isPrimitiveVec_iff] at hv ⊢
  let e : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ) := (Matrix.GeneralLinearGroup.toLin C).toLinearEquiv
  simpa [e] using (int_gcd_linearEquiv e v).trans hv

theorem isPrimitiveVec_mulVec_gl_iff (C : GL (Fin 2) ℤ) (v : Fin 2 → ℤ) :
    IsPrimitiveVec ((C : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v) ↔ IsPrimitiveVec v := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mulVec_gl C⟩
  have hinv := h.mulVec_gl C⁻¹
  simpa [Matrix.mulVec_mulVec] using hinv

/-- The **primitive direction** `v / gcd(v₀, v₁)` of an integer vector `v : Fin 2 → ℤ`
(evaluating to `0` at `v = 0`). -/
def primitiveDir (v : Fin 2 → ℤ) : Fin 2 → ℤ :=
  fun i ↦ v i / (Int.gcd (v 0) (v 1) : ℤ)

/-- Defining formula for `ZLattice.primitiveDir`. -/
theorem primitiveDir_def (v : Fin 2 → ℤ) :
    primitiveDir v = fun i ↦ v i / (Int.gcd (v 0) (v 1) : ℤ) := rfl

@[simp, grind =]
theorem primitiveDir_apply (v : Fin 2 → ℤ) (i : Fin 2) :
    primitiveDir v i = v i / (Int.gcd (v 0) (v 1) : ℤ) := rfl

@[simp, grind =]
theorem primitiveDir_zero : primitiveDir 0 = 0 := by
  ext i; simp [primitiveDir]

/-- Every vector `v : Fin 2 → ℤ` factors as `gcd(v₀, v₁) • primitiveDir v`. -/
theorem intLength_smul_primitiveDir (v : Fin 2 → ℤ) :
    (Int.gcd (v 0) (v 1) : ℤ) • primitiveDir v = v := by
  ext i
  simp only [Pi.smul_apply, primitiveDir_apply, smul_eq_mul]
  fin_cases i
  · exact Int.mul_ediv_cancel' (Int.gcd_dvd_left (v 0) (v 1))
  · exact Int.mul_ediv_cancel' (Int.gcd_dvd_right (v 0) (v 1))

@[simp, grind =]
theorem primitiveDir_neg (v : Fin 2 → ℤ) : primitiveDir (-v) = -primitiveDir v := by
  by_cases hv : v = 0
  · subst hv; simp
  · have hgcd_pos : 0 < Int.gcd (v 0) (v 1) := by
      have h0 : 0 < intLength 0 v := intLength_pos_of_ne (Ne.symm hv)
      rwa [intLength_sub_zero] at h0
    have hpos : ((Int.gcd (v 0) (v 1) : ℤ)) ≠ 0 := by positivity
    have hsmul : (Int.gcd (v 0) (v 1) : ℤ) • primitiveDir (-v) =
        (Int.gcd (v 0) (v 1) : ℤ) • (-primitiveDir v) := by
      have hgcd_neg : Int.gcd ((-v) 0) ((-v) 1) = Int.gcd (v 0) (v 1) := by
        simp [Int.neg_gcd, Int.gcd_neg]
      rw [← hgcd_neg, intLength_smul_primitiveDir (-v), hgcd_neg, smul_neg,
        intLength_smul_primitiveDir]
    ext i
    have hi := congr_fun hsmul i
    simp only [Pi.smul_apply, smul_eq_mul] at hi
    exact mul_left_cancel₀ hpos hi

/-- Segment displacement factorization `B - A = intLength A B • primitiveDir (B - A)`. -/
theorem sub_eq_intLength_smul_primitiveDir (A B : Fin 2 → ℤ) :
    (intLength A B : ℤ) • primitiveDir (B - A) = B - A :=
  intLength_smul_primitiveDir (B - A)

/-- For any nonzero integer vector `v ≠ 0`, `primitiveDir v` is primitive. -/
theorem isPrimitiveVec_primitiveDir {v : Fin 2 → ℤ} (hv : v ≠ 0) :
    IsPrimitiveVec (primitiveDir v) := by
  rw [isPrimitiveVec_iff]
  set d := Int.gcd (v 0) (v 1)
  have hd_pos : 0 < d := by
    have h0 : 0 < intLength 0 v := intLength_pos_of_ne (Ne.symm hv)
    rwa [intLength_sub_zero] at h0
  have hfact := intLength_smul_primitiveDir v
  have h0 : v 0 = (d : ℤ) * primitiveDir v 0 := by
    simpa [d, smul_eq_mul] using (congr_fun hfact 0).symm
  have h1 : v 1 = (d : ℤ) * primitiveDir v 1 := by
    simpa [d, smul_eq_mul] using (congr_fun hfact 1).symm
  have hmul : d = d * Int.gcd (primitiveDir v 0) (primitiveDir v 1) := by
    calc d = Int.gcd (v 0) (v 1) := rfl
      _ = Int.gcd ((d : ℤ) * primitiveDir v 0) ((d : ℤ) * primitiveDir v 1) := by rw [h0, h1]
      _ = d * Int.gcd (primitiveDir v 0) (primitiveDir v 1) := by
          rw [Int.gcd_mul_left, Int.natAbs_natCast]
  exact Nat.eq_of_mul_eq_mul_left hd_pos (hmul.symm.trans (mul_one d).symm)

theorem primitiveDir_eq_self_of_isPrimitiveVec {v : Fin 2 → ℤ} (hv : IsPrimitiveVec v) :
    primitiveDir v = v := by
  ext i
  rw [primitiveDir_apply, isPrimitiveVec_iff.mp hv]
  simp

/-- Positive integer scaling leaves `primitiveDir` invariant. -/
theorem primitiveDir_smul_pos {c : ℤ} (hc : 0 < c) (v : Fin 2 → ℤ) :
    primitiveDir (c • v) = primitiveDir v := by
  ext i
  simp only [primitiveDir_apply, Pi.smul_apply, smul_eq_mul, Int.gcd_mul_left]
  have hc_abs : (c.natAbs : ℤ) = c := Int.natAbs_of_nonneg hc.le
  rw [Nat.cast_mul, hc_abs, Int.mul_ediv_mul_of_pos _ _ hc]

/-- Every `ℤ`-linear equivalence commutes with `primitiveDir`. -/
theorem primitiveDir_linearEquiv (e : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ)) (v : Fin 2 → ℤ) :
    primitiveDir (e v) = e (primitiveDir v) := by
  by_cases hv : v = 0
  · subst hv; simp
  · have hgcd_pos : 0 < Int.gcd (v 0) (v 1) := by
      have h0 : 0 < intLength 0 v := intLength_pos_of_ne (Ne.symm hv)
      rwa [intLength_sub_zero] at h0
    have hpos : ((Int.gcd (v 0) (v 1) : ℤ)) ≠ 0 := by positivity
    have hsmul : (Int.gcd (v 0) (v 1) : ℤ) • primitiveDir (e v) =
        (Int.gcd (v 0) (v 1) : ℤ) • e (primitiveDir v) := by
      calc (Int.gcd (v 0) (v 1) : ℤ) • primitiveDir (e v)
          = (Int.gcd (e v 0) (e v 1) : ℤ) • primitiveDir (e v) := by rw [int_gcd_linearEquiv]
        _ = e v := intLength_smul_primitiveDir (e v)
        _ = e ((Int.gcd (v 0) (v 1) : ℤ) • primitiveDir v) := by rw [intLength_smul_primitiveDir]
        _ = (Int.gcd (v 0) (v 1) : ℤ) • e (primitiveDir v) := map_smul e _ _
    ext i
    have hi := congr_fun hsmul i
    simp only [Pi.smul_apply, smul_eq_mul] at hi
    exact mul_left_cancel₀ hpos hi

/-- Unimodular matrix multiplication commutes with `primitiveDir`. -/
@[simp]
theorem primitiveDir_mulVec_gl (C : GL (Fin 2) ℤ) (v : Fin 2 → ℤ) :
    primitiveDir ((C : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v) =
      (C : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ primitiveDir v := by
  let e : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ) := (Matrix.GeneralLinearGroup.toLin C).toLinearEquiv
  simpa [e] using primitiveDir_linearEquiv e v

/-! ### Geometric Lattice-Point Characterization of `intLength` -/

/-- The set of planar integer points lying on the rational closed segment `[A, B]`. -/
def closedSegmentInt (A B : Fin 2 → ℤ) : Set (Fin 2 → ℤ) :=
  {P : Fin 2 → ℤ | ∃ t : ℚ, 0 ≤ t ∧ t ≤ 1 ∧
    (P 0 : ℚ) = A 0 + t * (B 0 - A 0) ∧ (P 1 : ℚ) = A 1 + t * (B 1 - A 1)}

/-- Defining formula for `ZLattice.closedSegmentInt`. -/
theorem closedSegmentInt_def (A B : Fin 2 → ℤ) :
    closedSegmentInt A B =
      {P : Fin 2 → ℤ | ∃ t : ℚ, 0 ≤ t ∧ t ≤ 1 ∧
        (P 0 : ℚ) = A 0 + t * (B 0 - A 0) ∧ (P 1 : ℚ) = A 1 + t * (B 1 - A 1)} := rfl

@[simp, grind =]
theorem mem_closedSegmentInt_iff {A B P : Fin 2 → ℤ} :
    P ∈ closedSegmentInt A B ↔ ∃ t : ℚ, 0 ≤ t ∧ t ≤ 1 ∧
      (P 0 : ℚ) = A 0 + t * (B 0 - A 0) ∧ (P 1 : ℚ) = A 1 + t * (B 1 - A 1) := Iff.rfl

/-- The set of planar integer points lying in the strict rational interior `(A, B)`. -/
def openSegmentInt (A B : Fin 2 → ℤ) : Set (Fin 2 → ℤ) :=
  {P : Fin 2 → ℤ | ∃ t : ℚ, 0 < t ∧ t < 1 ∧
    (P 0 : ℚ) = A 0 + t * (B 0 - A 0) ∧ (P 1 : ℚ) = A 1 + t * (B 1 - A 1)}

/-- Defining formula for `ZLattice.openSegmentInt`. -/
theorem openSegmentInt_def (A B : Fin 2 → ℤ) :
    openSegmentInt A B =
      {P : Fin 2 → ℤ | ∃ t : ℚ, 0 < t ∧ t < 1 ∧
        (P 0 : ℚ) = A 0 + t * (B 0 - A 0) ∧ (P 1 : ℚ) = A 1 + t * (B 1 - A 1)} := rfl

@[simp, grind =]
theorem mem_openSegmentInt_iff {A B P : Fin 2 → ℤ} :
    P ∈ openSegmentInt A B ↔ ∃ t : ℚ, 0 < t ∧ t < 1 ∧
      (P 0 : ℚ) = A 0 + t * (B 0 - A 0) ∧ (P 1 : ℚ) = A 1 + t * (B 1 - A 1) := Iff.rfl

private lemma segment_param_aux {A B P : Fin 2 → ℤ} {t : ℚ} (hAB : A ≠ B)
    (hp0 : (P 0 : ℚ) = A 0 + t * (B 0 - A 0)) (hp1 : (P 1 : ℚ) = A 1 + t * (B 1 - A 1)) :
    ∃ m : ℤ, (m : ℚ) = t * (intLength A B : ℚ) ∧
      P = A + m • primitiveDir (B - A) := by
  have hsub_ne : B - A ≠ 0 := sub_ne_zero.mpr hAB.symm
  obtain ⟨u, hu⟩ := (isPrimitiveVec_primitiveDir hsub_ne).exists_bezout
  have hfact := sub_eq_intLength_smul_primitiveDir A B
  have hf0 : (B 0 : ℚ) - A 0 = (intLength A B : ℚ) * (primitiveDir (B - A) 0 : ℚ) := by
    have h0 := congr_fun hfact 0
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at h0
    exact_mod_cast h0.symm
  have hf1 : (B 1 : ℚ) - A 1 = (intLength A B : ℚ) * (primitiveDir (B - A) 1 : ℚ) := by
    have h1 := congr_fun hfact 1
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at h1
    exact_mod_cast h1.symm
  set m : ℤ := vecDet (P - A) u
  have hm_q : (m : ℚ) = t * (intLength A B : ℚ) := by
    have hu_q : (primitiveDir (B - A) 0 : ℚ) * u 1 -
        (primitiveDir (B - A) 1 : ℚ) * u 0 = 1 := by exact_mod_cast hu
    calc (m : ℚ)
        = ((P 0 : ℚ) - A 0) * u 1 - ((P 1 : ℚ) - A 1) * u 0 := by
            simp only [m, vecDet, Pi.sub_apply, Int.cast_sub, Int.cast_mul]
      _ = t * ((intLength A B : ℚ) *
            ((primitiveDir (B - A) 0 : ℚ) * u 1 - (primitiveDir (B - A) 1 : ℚ) * u 0)) := by
            rw [hp0, hp1, hf0, hf1]; ring
      _ = t * (intLength A B : ℚ) := by rw [hu_q, mul_one]
  refine ⟨m, hm_q, ?_⟩
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hq : (P 0 : ℚ) = (A 0 : ℚ) + (m : ℚ) * (primitiveDir (B - A) 0 : ℚ) := by
      rw [hp0, hf0, hm_q]; ring
    exact_mod_cast hq
  · simp only [Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hq : (P 1 : ℚ) = (A 1 : ℚ) + (m : ℚ) * (primitiveDir (B - A) 1 : ℚ) := by
      rw [hp1, hf1, hm_q]; ring
    exact_mod_cast hq

private lemma segment_coord_of_add_smul (A B : Fin 2 → ℤ) (hAB : A ≠ B) (k : ℕ) (i : Fin 2) :
    ((A + (k : ℤ) • primitiveDir (B - A)) i : ℚ) =
      A i + ((k : ℚ) / (intLength A B : ℚ)) * (B i - A i) := by
  have hd_ne : (intLength A B : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (intLength_pos_of_ne hAB).ne'
  have hi := congr_fun (sub_eq_intLength_smul_primitiveDir A B) i
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hi
  have hi_q : (B i : ℚ) - A i = (intLength A B : ℚ) * (primitiveDir (B - A) i : ℚ) := by
    exact_mod_cast hi.symm
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul,
    Int.cast_natCast]
  rw [hi_q, ← mul_assoc, div_mul_cancel₀ _ hd_ne]

/-- Parametrization of all integer points on `[A, B]` as `A + k • primitiveDir (B - A)` for
`0 ≤ k ≤ intLength A B`. -/
theorem closedSegmentInt_eq_image_range {A B : Fin 2 → ℤ} (hAB : A ≠ B) :
    closedSegmentInt A B =
      (fun k : ℕ ↦ A + (k : ℤ) • primitiveDir (B - A)) ''
        (Finset.range (intLength A B + 1) : Set ℕ) := by
  have hd_q : (0 : ℚ) < (intLength A B : ℚ) := Nat.cast_pos.mpr (intLength_pos_of_ne hAB)
  ext P
  simp only [mem_closedSegmentInt_iff, Set.mem_image, Finset.mem_coe, Finset.mem_range]
  refine ⟨fun ⟨t, ht0, ht1, hp0, hp1⟩ ↦ ?_, fun ⟨k, hk, hP⟩ ↦ ?_⟩
  · obtain ⟨m, hm_q, rfl⟩ := segment_param_aux hAB hp0 hp1
    have hm_nonneg : 0 ≤ m := by
      have hq : (0 : ℚ) ≤ (m : ℚ) := by rw [hm_q]; positivity
      exact_mod_cast hq
    have hm_le : m ≤ (intLength A B : ℤ) := by
      have hq : (m : ℚ) ≤ (intLength A B : ℚ) := by
        rw [hm_q]; exact mul_le_of_le_one_left hd_q.le ht1
      exact_mod_cast hq
    exact ⟨m.toNat, by omega, by rw [Int.toNat_of_nonneg hm_nonneg]⟩
  · subst hP
    have hk_le : (k : ℚ) ≤ (intLength A B : ℚ) := by exact_mod_cast Nat.lt_succ_iff.mp hk
    exact ⟨(k : ℚ) / (intLength A B : ℚ), by positivity, (div_le_one hd_q).mpr hk_le,
      segment_coord_of_add_smul A B hAB k 0, segment_coord_of_add_smul A B hAB k 1⟩

/-- Parametrization of strictly interior integer points on `(A, B)` as
`A + k • primitiveDir (B - A)` for `1 ≤ k < intLength A B`. -/
theorem openSegmentInt_eq_image_Ico {A B : Fin 2 → ℤ} (hAB : A ≠ B) :
    openSegmentInt A B =
      (fun k : ℕ ↦ A + (k : ℤ) • primitiveDir (B - A)) ''
        (Finset.Ico 1 (intLength A B) : Set ℕ) := by
  have hd_q : (0 : ℚ) < (intLength A B : ℚ) := Nat.cast_pos.mpr (intLength_pos_of_ne hAB)
  ext P
  simp only [mem_openSegmentInt_iff, Set.mem_image, Finset.mem_coe, Finset.mem_Ico]
  refine ⟨fun ⟨t, ht0, ht1, hp0, hp1⟩ ↦ ?_, fun ⟨k, ⟨hk1, hkd⟩, hP⟩ ↦ ?_⟩
  · obtain ⟨m, hm_q, rfl⟩ := segment_param_aux hAB hp0 hp1
    have hm_pos : 0 < m := by
      have hq : (0 : ℚ) < (m : ℚ) := by rw [hm_q]; positivity
      exact_mod_cast hq
    have hm_lt : m < (intLength A B : ℤ) := by
      have hq : (m : ℚ) < (intLength A B : ℚ) := by
        rw [hm_q]; exact mul_lt_of_lt_one_left hd_q ht1
      exact_mod_cast hq
    exact ⟨m.toNat, ⟨by omega, by omega⟩, by rw [Int.toNat_of_nonneg hm_pos.le]⟩
  · subst hP
    have hk_pos : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hk1
    have hk_lt : (k : ℚ) < (intLength A B : ℚ) := Nat.cast_lt.mpr hkd
    exact ⟨(k : ℚ) / (intLength A B : ℚ), div_pos hk_pos hd_q, (div_lt_one hd_q).mpr hk_lt,
      segment_coord_of_add_smul A B hAB k 0, segment_coord_of_add_smul A B hAB k 1⟩

private lemma injective_add_smul_primitiveDir {A B : Fin 2 → ℤ} (hAB : A ≠ B) :
    Function.Injective (fun k : ℕ ↦ A + (k : ℤ) • primitiveDir (B - A)) := by
  have hp_ne : primitiveDir (B - A) ≠ 0 :=
    (isPrimitiveVec_primitiveDir (sub_ne_zero.mpr hAB.symm)).ne_zero
  intro k₁ k₂ hk
  have hsub : ((k₁ : ℤ) - (k₂ : ℤ)) • primitiveDir (B - A) = 0 := by
    rw [sub_smul]
    exact sub_eq_zero.mpr (add_left_cancel hk)
  have h01 : primitiveDir (B - A) 0 ≠ 0 ∨ primitiveDir (B - A) 1 ≠ 0 := by
    by_contra! h
    apply hp_ne
    ext i; fin_cases i <;> [exact h.1; exact h.2]
  rcases h01 with h0 | h1
  · have hc := congr_fun hsub 0
    simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_eq_zero] at hc
    have hkeq : (k₁ : ℤ) - (k₂ : ℤ) = 0 := hc.resolve_right h0
    omega
  · have hc := congr_fun hsub 1
    simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_eq_zero] at hc
    have hkeq : (k₁ : ℤ) - (k₂ : ℤ) = 0 := hc.resolve_right h1
    omega

/-- **Geometric lattice-point characterization of `intLength` (closed segment)**: for distinct
planar integer points `A ≠ B`, the closed segment `[A, B]` contains `intLength A B + 1` integer
points. -/
theorem ncard_closedSegment_int_eq_intLength_add_one {A B : Fin 2 → ℤ} (hAB : A ≠ B) :
    (closedSegmentInt A B).ncard = intLength A B + 1 := by
  rw [closedSegmentInt_eq_image_range hAB,
    Set.ncard_image_of_injective _ (injective_add_smul_primitiveDir hAB),
    Set.ncard_coe_finset, Finset.card_range]

/-- **Geometric lattice-point characterization of `intLength` (open segment)**: for distinct
planar integer points `A ≠ B`, the open segment `(A, B)` contains `intLength A B - 1` integer
points (matching Karpenkov's definition `lℓ(AB) = #(interior integer points) + 1`). -/
theorem card_openSegment_int_eq_intLength_sub_one {A B : Fin 2 → ℤ} (hAB : A ≠ B) :
    (openSegmentInt A B).ncard = intLength A B - 1 := by
  rw [openSegmentInt_eq_image_Ico hAB,
    Set.ncard_image_of_injective _ (injective_add_smul_primitiveDir hAB),
    Set.ncard_coe_finset, Nat.card_Ico]

/-! ### Rational Angles, Integer Sine, and Integer Congruence -/

/-- A planar integer angle `∠ ABC` is **rational** (non-degenerate) if both ray endpoints `A` and
`C` are distinct from the vertex `B`. -/
def IsRationalAngle (A B C : Fin 2 → ℤ) : Prop :=
  A ≠ B ∧ C ≠ B

/-- Defining equation for `ZLattice.IsRationalAngle`. -/
theorem isRationalAngle_def (A B C : Fin 2 → ℤ) :
    IsRationalAngle A B C = (A ≠ B ∧ C ≠ B) := rfl

@[simp, grind =]
theorem isRationalAngle_iff {A B C : Fin 2 → ℤ} :
    IsRationalAngle A B C ↔ A ≠ B ∧ C ≠ B := Iff.rfl

theorem IsRationalAngle.symm {A B C : Fin 2 → ℤ} (h : IsRationalAngle A B C) :
    IsRationalAngle C B A :=
  ⟨h.2, h.1⟩

theorem isRationalAngle_affineEquiv (f : (Fin 2 → ℤ) ≃ᵃ[ℤ] (Fin 2 → ℤ)) (A B C : Fin 2 → ℤ) :
    IsRationalAngle (f A) (f B) (f C) ↔ IsRationalAngle A B C := by
  simp [IsRationalAngle, f.injective.ne_iff]

/-- The **integer sine** `lsin ∠ ABC` of a planar integer angle `∠ ABC`, defined as
`|vecDet (A - B) (C - B)|.toNat / (intLength B A * intLength B C)` (evaluating to `0` at
degenerate angles where `A = B` or `C = B`). -/
def intSine (A B C : Fin 2 → ℤ) : ℕ :=
  |vecDet (A - B) (C - B)|.toNat / (intLength B A * intLength B C)

/-- Defining formula for `ZLattice.intSine`. -/
theorem intSine_def (A B C : Fin 2 → ℤ) :
    intSine A B C = |vecDet (A - B) (C - B)|.toNat / (intLength B A * intLength B C) := rfl

private lemma abs_vecDet_sub_eq_mul_primitiveDir (A B C : Fin 2 → ℤ) :
    |vecDet (A - B) (C - B)|.toNat =
      (intLength B A * intLength B C) *
        |vecDet (primitiveDir (A - B)) (primitiveDir (C - B))|.toNat := by
  have h1 := sub_eq_intLength_smul_primitiveDir B A
  have h2 := sub_eq_intLength_smul_primitiveDir B C
  have hdet : vecDet (A - B) (C - B) =
      (intLength B A : ℤ) * (intLength B C : ℤ) *
        vecDet (primitiveDir (A - B)) (primitiveDir (C - B)) := by
    conv_lhs => rw [← h1, ← h2]
    rw [vecDet_smul_left, vecDet_smul_right]
    ring
  have hlen_nonneg : (0 : ℤ) ≤ (intLength B A : ℤ) * (intLength B C : ℤ) := by positivity
  have habs : |vecDet (A - B) (C - B)| =
      ((intLength B A * intLength B C : ℕ) : ℤ) *
        |vecDet (primitiveDir (A - B)) (primitiveDir (C - B))| := by
    rw [hdet, abs_mul, abs_of_nonneg hlen_nonneg, Nat.cast_mul]
  rw [habs, Int.toNat_mul (by positivity) (abs_nonneg _), Int.toNat_natCast]

/-- Exact divisibility of `|vecDet (A - B) (C - B)|` by `intLength B A * intLength B C`. -/
theorem intLength_mul_intLength_dvd_abs_vecDet (A B C : Fin 2 → ℤ) :
    intLength B A * intLength B C ∣ |vecDet (A - B) (C - B)|.toNat :=
  ⟨|vecDet (primitiveDir (A - B)) (primitiveDir (C - B))|.toNat,
    abs_vecDet_sub_eq_mul_primitiveDir A B C⟩

/-- On any rational angle (`A ≠ B` and `C ≠ B`), `intSine A B C` equals the absolute determinant of
the primitive ray directions from `B` to `A` and `C`. -/
theorem intSine_eq_abs_vecDet_primitiveDir {A B C : Fin 2 → ℤ} (hAB : A ≠ B) (hCB : C ≠ B) :
    intSine A B C = |vecDet (primitiveDir (A - B)) (primitiveDir (C - B))|.toNat := by
  have hpos : 0 < intLength B A * intLength B C :=
    Nat.mul_pos (intLength_pos_of_ne hAB.symm) (intLength_pos_of_ne hCB.symm)
  rw [intSine_def, abs_vecDet_sub_eq_mul_primitiveDir, Nat.mul_div_right _ hpos]

theorem intSine_comm (A B C : Fin 2 → ℤ) : intSine A B C = intSine C B A := by
  rw [intSine_def, intSine_def, vecDet_swap (A - B) (C - B), abs_neg, mul_comm (intLength B A)]

@[simp]
theorem intSine_eq_zero_iff_vecDet_eq_zero {A B C : Fin 2 → ℤ} (hAB : A ≠ B) (hCB : C ≠ B) :
    intSine A B C = 0 ↔ vecDet (A - B) (C - B) = 0 := by
  rw [intSine_eq_abs_vecDet_primitiveDir hAB hCB]
  have hlen_ne : ((intLength B A : ℤ) * (intLength B C : ℤ)) ≠ 0 := by
    have hpos : 0 < intLength B A * intLength B C :=
      Nat.mul_pos (intLength_pos_of_ne hAB.symm) (intLength_pos_of_ne hCB.symm)
    exact_mod_cast hpos.ne'
  have hdet : vecDet (A - B) (C - B) =
      (intLength B A : ℤ) * (intLength B C : ℤ) *
        vecDet (primitiveDir (A - B)) (primitiveDir (C - B)) := by
    conv_lhs =>
      rw [← sub_eq_intLength_smul_primitiveDir B A, ← sub_eq_intLength_smul_primitiveDir B C]
    rw [vecDet_smul_left, vecDet_smul_right]
    ring
  rw [hdet, mul_eq_zero, or_iff_right hlen_ne, Int.toNat_eq_zero]
  refine ⟨fun h ↦ abs_eq_zero.mp (le_antisymm h (abs_nonneg _)), fun h ↦ by simp [h]⟩

theorem intSine_pos_of_vecDet_ne_zero {A B C : Fin 2 → ℤ}
    (h : vecDet (A - B) (C - B) ≠ 0) : 0 < intSine A B C := by
  have hAB : A ≠ B := by
    intro heq; subst heq; simp at h
  have hCB : C ≠ B := by
    intro heq; subst heq; simp at h
  exact Nat.pos_of_ne_zero (mt (intSine_eq_zero_iff_vecDet_eq_zero hAB hCB).mp h)

private lemma abs_vecDet_linearEquiv (e : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ)) (u v : Fin 2 → ℤ) :
    |vecDet (e u) (e v)| = |vecDet u v| := by
  let g := LinearMap.GeneralLinearGroup.ofLinearEquiv e
  let C : GL (Fin 2) ℤ := Matrix.GeneralLinearGroup.toLin.symm g
  have he : ∀ x, e x = (C : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ x := fun x ↦ by
    have hx := LinearMap.congr_fun
      (congr_arg Units.val (Matrix.GeneralLinearGroup.toLin.apply_symm_apply g)) x
    exact hx.symm
  rw [he u, he v, abs_vecDet_mulVec_gl]

/-- Integer affine equivalences `(Fin 2 → ℤ) ≃ᵃ[ℤ] (Fin 2 → ℤ)` preserve `intSine`. -/
@[simp]
theorem intSine_affineEquiv (f : (Fin 2 → ℤ) ≃ᵃ[ℤ] (Fin 2 → ℤ)) (A B C : Fin 2 → ℤ) :
    intSine (f A) (f B) (f C) = intSine A B C := by
  have hAB : f A - f B = f.linear (A - B) := by
    simpa [vsub_eq_sub] using (f.toAffineMap.linear_apply_vsub A B).symm
  have hCB : f C - f B = f.linear (C - B) := by
    simpa [vsub_eq_sub] using (f.toAffineMap.linear_apply_vsub C B).symm
  rw [intSine_def, intSine_def, hAB, hCB, abs_vecDet_linearEquiv, intLength_affineEquiv,
    intLength_affineEquiv]

/-- Unimodular matrices `C : GL (Fin 2) ℤ` preserve `intSine`. -/
@[simp]
theorem intSine_mulVec_gl (C : GL (Fin 2) ℤ) (A B C' : Fin 2 → ℤ) :
    intSine ((C : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ A)
      ((C : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ B)
      ((C : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ C') = intSine A B C' := by
  let e : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ) := (Matrix.GeneralLinearGroup.toLin C).toLinearEquiv
  simpa [e] using intSine_affineEquiv e.toAffineEquiv A B C'

/-- Two planar point sets `S₁, S₂ : Set (Fin 2 → ℤ)` are **integer congruent** if some integer
affine equivalence `f : (Fin 2 → ℤ) ≃ᵃ[ℤ] (Fin 2 → ℤ)` maps `S₁` onto `S₂`. -/
def IsIntCongruent (S₁ S₂ : Set (Fin 2 → ℤ)) : Prop :=
  ∃ f : (Fin 2 → ℤ) ≃ᵃ[ℤ] (Fin 2 → ℤ), f '' S₁ = S₂

/-- Defining equation for `ZLattice.IsIntCongruent`. -/
theorem isIntCongruent_def (S₁ S₂ : Set (Fin 2 → ℤ)) :
    IsIntCongruent S₁ S₂ = (∃ f : (Fin 2 → ℤ) ≃ᵃ[ℤ] (Fin 2 → ℤ), f '' S₁ = S₂) := rfl

@[simp, grind =]
theorem isIntCongruent_iff {S₁ S₂ : Set (Fin 2 → ℤ)} :
    IsIntCongruent S₁ S₂ ↔ ∃ f : (Fin 2 → ℤ) ≃ᵃ[ℤ] (Fin 2 → ℤ), f '' S₁ = S₂ := Iff.rfl

@[refl]
theorem IsIntCongruent.refl (S : Set (Fin 2 → ℤ)) : IsIntCongruent S S :=
  ⟨AffineEquiv.refl ℤ (Fin 2 → ℤ), by simp⟩

@[symm]
theorem IsIntCongruent.symm {S₁ S₂ : Set (Fin 2 → ℤ)} (h : IsIntCongruent S₁ S₂) :
    IsIntCongruent S₂ S₁ := by
  obtain ⟨f, rfl⟩ := h
  exact ⟨f.symm, by ext x; simp⟩

@[trans]
theorem IsIntCongruent.trans {S₁ S₂ S₃ : Set (Fin 2 → ℤ)}
    (h₁₂ : IsIntCongruent S₁ S₂) (h₂₃ : IsIntCongruent S₂ S₃) :
    IsIntCongruent S₁ S₃ := by
  obtain ⟨f₁, rfl⟩ := h₁₂
  obtain ⟨f₂, rfl⟩ := h₂₃
  exact ⟨f₁.trans f₂, by rw [← Set.image_comp]; rfl⟩

/-- Two planar integer angles `∠ A₁B₁C₁` and `∠ A₂B₂C₂` are **integer congruent** if an integer
affine equivalence maps `B₁` to `B₂` and sends the pair of primitive ray directions from `B₁` onto
those from `B₂` (up to ray order). -/
def IsIntCongruentAngle (A₁ B₁ C₁ A₂ B₂ C₂ : Fin 2 → ℤ) : Prop :=
  ∃ f : (Fin 2 → ℤ) ≃ᵃ[ℤ] (Fin 2 → ℤ), f B₁ = B₂ ∧
    ((primitiveDir (f A₁ - B₂) = primitiveDir (A₂ - B₂) ∧
        primitiveDir (f C₁ - B₂) = primitiveDir (C₂ - B₂)) ∨
      (primitiveDir (f A₁ - B₂) = primitiveDir (C₂ - B₂) ∧
        primitiveDir (f C₁ - B₂) = primitiveDir (A₂ - B₂)))

/-- Defining equation for `ZLattice.IsIntCongruentAngle`. -/
theorem isIntCongruentAngle_def (A₁ B₁ C₁ A₂ B₂ C₂ : Fin 2 → ℤ) :
    IsIntCongruentAngle A₁ B₁ C₁ A₂ B₂ C₂ =
      (∃ f : (Fin 2 → ℤ) ≃ᵃ[ℤ] (Fin 2 → ℤ), f B₁ = B₂ ∧
        ((primitiveDir (f A₁ - B₂) = primitiveDir (A₂ - B₂) ∧
            primitiveDir (f C₁ - B₂) = primitiveDir (C₂ - B₂)) ∨
          (primitiveDir (f A₁ - B₂) = primitiveDir (C₂ - B₂) ∧
            primitiveDir (f C₁ - B₂) = primitiveDir (A₂ - B₂)))) := rfl

@[simp, grind =]
theorem isIntCongruentAngle_iff {A₁ B₁ C₁ A₂ B₂ C₂ : Fin 2 → ℤ} :
    IsIntCongruentAngle A₁ B₁ C₁ A₂ B₂ C₂ ↔
      ∃ f : (Fin 2 → ℤ) ≃ᵃ[ℤ] (Fin 2 → ℤ), f B₁ = B₂ ∧
        ((primitiveDir (f A₁ - B₂) = primitiveDir (A₂ - B₂) ∧
            primitiveDir (f C₁ - B₂) = primitiveDir (C₂ - B₂)) ∨
          (primitiveDir (f A₁ - B₂) = primitiveDir (C₂ - B₂) ∧
            primitiveDir (f C₁ - B₂) = primitiveDir (A₂ - B₂))) := Iff.rfl

private lemma primitiveDir_affineEquiv_sub (f : (Fin 2 → ℤ) ≃ᵃ[ℤ] (Fin 2 → ℤ))
    (P Q : Fin 2 → ℤ) :
    primitiveDir (f P - f Q) = f.linear (primitiveDir (P - Q)) := by
  have hsub : f P - f Q = f.linear (P - Q) := by
    simpa [vsub_eq_sub] using (f.toAffineMap.linear_apply_vsub P Q).symm
  rw [hsub, primitiveDir_linearEquiv]

theorem IsIntCongruentAngle.refl (A B C : Fin 2 → ℤ) :
    IsIntCongruentAngle A B C A B C :=
  ⟨AffineEquiv.refl ℤ (Fin 2 → ℤ), rfl, Or.inl ⟨rfl, rfl⟩⟩

theorem IsIntCongruentAngle.symm {A₁ B₁ C₁ A₂ B₂ C₂ : Fin 2 → ℤ}
    (h : IsIntCongruentAngle A₁ B₁ C₁ A₂ B₂ C₂) :
    IsIntCongruentAngle A₂ B₂ C₂ A₁ B₁ C₁ := by
  obtain ⟨f, rfl, hdirs⟩ := h
  refine ⟨f.symm, f.symm_apply_apply B₁, ?_⟩
  have hA₂ : primitiveDir (f.symm A₂ - B₁) = f.linear.symm (primitiveDir (A₂ - f B₁)) := by
    conv_lhs => rw [← f.symm_apply_apply B₁]
    exact primitiveDir_affineEquiv_sub f.symm A₂ (f B₁)
  have hC₂ : primitiveDir (f.symm C₂ - B₁) = f.linear.symm (primitiveDir (C₂ - f B₁)) := by
    conv_lhs => rw [← f.symm_apply_apply B₁]
    exact primitiveDir_affineEquiv_sub f.symm C₂ (f B₁)
  rw [hA₂, hC₂]
  rcases hdirs with ⟨hA, hC⟩ | ⟨hA, hC⟩
  · left
    rw [← hA, ← hC, primitiveDir_affineEquiv_sub f, primitiveDir_affineEquiv_sub f]
    exact ⟨f.linear.symm_apply_apply _, f.linear.symm_apply_apply _⟩
  · right
    rw [← hC, ← hA, primitiveDir_affineEquiv_sub f, primitiveDir_affineEquiv_sub f]
    exact ⟨f.linear.symm_apply_apply _, f.linear.symm_apply_apply _⟩

theorem IsIntCongruentAngle.trans {A₁ B₁ C₁ A₂ B₂ C₂ A₃ B₃ C₃ : Fin 2 → ℤ}
    (h₁₂ : IsIntCongruentAngle A₁ B₁ C₁ A₂ B₂ C₂)
    (h₂₃ : IsIntCongruentAngle A₂ B₂ C₂ A₃ B₃ C₃) :
    IsIntCongruentAngle A₁ B₁ C₁ A₃ B₃ C₃ := by
  obtain ⟨f₁, rfl, hd₁⟩ := h₁₂
  obtain ⟨f₂, rfl, hd₂⟩ := h₂₃
  refine ⟨f₁.trans f₂, rfl, ?_⟩
  have hA₁ : primitiveDir ((f₁.trans f₂) A₁ - f₂ (f₁ B₁)) =
      f₂.linear (primitiveDir (f₁ A₁ - f₁ B₁)) :=
    primitiveDir_affineEquiv_sub f₂ (f₁ A₁) (f₁ B₁)
  have hC₁ : primitiveDir ((f₁.trans f₂) C₁ - f₂ (f₁ B₁)) =
      f₂.linear (primitiveDir (f₁ C₁ - f₁ B₁)) :=
    primitiveDir_affineEquiv_sub f₂ (f₁ C₁) (f₁ B₁)
  rw [hA₁, hC₁]
  rcases hd₁ with ⟨hA1, hC1⟩ | ⟨hA1, hC1⟩ <;> rcases hd₂ with ⟨hA2, hC2⟩ | ⟨hA2, hC2⟩
  · left
    rw [hA1, hC1, ← primitiveDir_affineEquiv_sub f₂, ← primitiveDir_affineEquiv_sub f₂]
    exact ⟨hA2, hC2⟩
  · right
    rw [hA1, hC1, ← primitiveDir_affineEquiv_sub f₂, ← primitiveDir_affineEquiv_sub f₂]
    exact ⟨hA2, hC2⟩
  · right
    rw [hA1, hC1, ← primitiveDir_affineEquiv_sub f₂, ← primitiveDir_affineEquiv_sub f₂]
    exact ⟨hC2, hA2⟩
  · left
    rw [hA1, hC1, ← primitiveDir_affineEquiv_sub f₂, ← primitiveDir_affineEquiv_sub f₂]
    exact ⟨hC2, hA2⟩

/-- Integer-congruent rational angles have equal `intSine`. -/
theorem IsIntCongruentAngle.intSine_eq {A₁ B₁ C₁ A₂ B₂ C₂ : Fin 2 → ℤ}
    (hcong : IsIntCongruentAngle A₁ B₁ C₁ A₂ B₂ C₂)
    (hrat₁ : IsRationalAngle A₁ B₁ C₁) (hrat₂ : IsRationalAngle A₂ B₂ C₂) :
    intSine A₁ B₁ C₁ = intSine A₂ B₂ C₂ := by
  obtain ⟨f, rfl, hdirs⟩ := hcong
  have hrat_f : IsRationalAngle (f A₁) (f B₁) (f C₁) :=
    (isRationalAngle_affineEquiv f A₁ B₁ C₁).mpr hrat₁
  rw [← intSine_affineEquiv f A₁ B₁ C₁,
    intSine_eq_abs_vecDet_primitiveDir hrat_f.1 hrat_f.2,
    intSine_eq_abs_vecDet_primitiveDir hrat₂.1 hrat₂.2]
  rcases hdirs with ⟨hA, hC⟩ | ⟨hA, hC⟩
  · rw [hA, hC]
  · rw [hA, hC, vecDet_swap, abs_neg]

/-! ### Concrete Domain-Authentic Witnesses -/

/-- Concrete evaluation of `intLength`, `intSine`, and affine translation invariance on
`Fin 2 → ℤ`. -/
theorem intLength_and_intSine_witness :
    intLength ![1, 1] ![7, 5] = 2 ∧
      intSine ![3, 1] ![1, 1] ![1, 4] = 1 ∧
      intSine ![5, 1] ![1, 1] ![3, 7] = 3 ∧
      ∀ t : Fin 2 → ℤ,
        intSine (AffineEquiv.constVAdd ℤ (Fin 2 → ℤ) t ![5, 1])
          (AffineEquiv.constVAdd ℤ (Fin 2 → ℤ) t ![1, 1])
          (AffineEquiv.constVAdd ℤ (Fin 2 → ℤ) t ![3, 7]) = 3 := by
  refine ⟨by decide, by decide, by decide, fun t ↦ ?_⟩
  rw [intSine_affineEquiv]
  decide

/-- Positive and negative witnesses for `IsPrimitiveVec` on `Fin 2 → ℤ`. -/
theorem exists_and_not_isPrimitiveVec_witness :
    IsPrimitiveVec ![3, 5] ∧ ¬ IsPrimitiveVec ![2, 4] := by
  rw [isPrimitiveVec_iff, isPrimitiveVec_iff]
  decide

/-- Positive and negative witnesses for `IsRationalAngle` on `Fin 2 → ℤ`. -/
theorem exists_and_not_isRationalAngle_witness :
    IsRationalAngle ![1, 0] ![0, 0] ![0, 1] ∧ ¬ IsRationalAngle ![0, 0] ![0, 0] ![0, 1] := by
  refine ⟨⟨fun heq ↦ ?_, fun heq ↦ ?_⟩, fun h ↦ h.1 rfl⟩
  · have h0 := congr_fun heq 0; norm_num at h0
  · have h1 := congr_fun heq 1; norm_num at h1

/-- Positive and negative witnesses for `IsIntCongruent` on `Fin 2 → ℤ`. -/
theorem exists_and_not_isIntCongruent_witness :
    IsIntCongruent ({![0, 0], ![1, 0]} : Set (Fin 2 → ℤ)) {![2, 3], ![3, 3]} ∧
      ¬ IsIntCongruent ({![0, 0], ![1, 0]} : Set (Fin 2 → ℤ)) {![0, 0], ![2, 0]} := by
  refine ⟨⟨AffineEquiv.constVAdd ℤ (Fin 2 → ℤ) ![2, 3], ?_⟩, fun ⟨f, hf⟩ ↦ ?_⟩
  · ext P
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff,
      AffineEquiv.constVAdd_apply, vadd_eq_add]
    constructor
    · rintro ⟨Q, rfl | rfl, rfl⟩
      · left; ext i; fin_cases i <;> decide
      · right; ext i; fin_cases i <;> decide
    · rintro (rfl | rfl)
      · exact ⟨![0, 0], Or.inl rfl, by ext i; fin_cases i <;> decide⟩
      · exact ⟨![1, 0], Or.inr rfl, by ext i; fin_cases i <;> decide⟩
  · have hmem0 : f ![0, 0] ∈ ({![0, 0], ![2, 0]} : Set (Fin 2 → ℤ)) := by
      rw [← hf]; exact ⟨![0, 0], Or.inl rfl, rfl⟩
    have hmem1 : f ![1, 0] ∈ ({![0, 0], ![2, 0]} : Set (Fin 2 → ℤ)) := by
      rw [← hf]; exact ⟨![1, 0], Or.inr rfl, rfl⟩
    have hne : f ![0, 0] ≠ f ![1, 0] := by
      intro h
      have h01 : (![0, 0] : Fin 2 → ℤ) = ![1, 0] := f.injective h
      have h0 := congr_fun h01 0
      norm_num at h0
    have hlen : intLength (f ![0, 0]) (f ![1, 0]) = 1 := by
      rw [intLength_affineEquiv]; decide
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem0 hmem1
    rcases hmem0 with h0 | h0 <;> rcases hmem1 with h1 | h1
    · exact hne (h0.trans h1.symm)
    · rw [h0, h1] at hlen; exact absurd hlen (by decide)
    · rw [h0, h1] at hlen; exact absurd hlen (by decide)
    · exact hne (h0.trans h1.symm)

/-- Positive and negative witnesses for `IsIntCongruentAngle` on `Fin 2 → ℤ`. -/
theorem exists_and_not_isIntCongruentAngle_witness :
    IsIntCongruentAngle ![1, 0] ![0, 0] ![0, 1] ![3, 4] ![2, 4] ![2, 5] ∧
      ¬ IsIntCongruentAngle ![1, 0] ![0, 0] ![0, 1] ![1, 0] ![0, 0] ![1, 2] := by
  refine ⟨⟨AffineEquiv.constVAdd ℤ (Fin 2 → ℤ) ![2, 4], ?_, Or.inl ⟨?_, ?_⟩⟩, fun h ↦ ?_⟩
  · ext i; fin_cases i <;> decide
  · ext i; fin_cases i <;> decide
  · ext i; fin_cases i <;> decide
  · have hsine := h.intSine_eq
      ⟨by intro heq; have h0 := congr_fun heq 0; norm_num at h0,
       by intro heq; have h1 := congr_fun heq 1; norm_num at h1⟩
      ⟨by intro heq; have h0 := congr_fun heq 0; norm_num at h0,
       by intro heq; have h0 := congr_fun heq 0; norm_num at h0⟩
    exact absurd hsine (by decide)

end ZLattice
