module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import PaperLib.Dynamics.Amenable.BorelFlagManifold
public import PaperLib.Dynamics.Amenable.StoneCechBoundary

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.CrossProduct
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# Flag Boundary Piece and Equivariant Flag Map for `SL(3, ℤ)`

This module develops the boundary geometry of `Ultrafilter.Boundary (SpecialLinearGroup (Fin 3) ℤ)`
under the two-sided action of `SL(3, ℤ) × SL(3, ℤ)`, establishes the singular value decomposition
and Frobenius-normalized ultrafilter limits on `SL(3, ℤ)`, characterizes the closed
`(SL(3, ℤ) × SL(3, ℤ))`-invariant boundary piece `flagBoundaryPiece` in terms of rank-one limits,
constructs the continuous `(SL(3, ℤ) × SL(3, ℤ))`-equivariant map
`flagBoundaryMap : C(flagBoundaryPiece, BorelFlagManifold)` into the full flag manifold, and
provides an involution-set criterion together with a nonemptiness witness under standard Lean
axioms.
-/

public section

noncomputable section

open Filter Finset Function Set
open scoped ENNReal Pointwise Topology

namespace Matrix.SpecialLinearGroup

private abbrev SL3R := SpecialLinearGroup (Fin 3) ℝ

private abbrev SL3Z := SpecialLinearGroup (Fin 3) ℤ

private abbrev M3R := Matrix (Fin 3) (Fin 3) ℝ

private abbrev castR : SL3Z →* SL3R := SpecialLinearGroup.map (Int.castRingHom ℝ)

/-! ### 1. Two-sided actions on groups and Stone–Čech boundaries -/

section TwoSidedAction

/-- Two-sided left-right action map `(g₁, g₂) • x = g₁ * x * g₂⁻¹` on a group `G`. -/
def twoSidedSMul {G : Type*} [Group G] (p : G × G) (x : G) : G := p.1 * x * p.2⁻¹

/-- Definitional unfolding of `Matrix.SpecialLinearGroup.twoSidedSMul`. -/
theorem twoSidedSMul_def {G : Type*} [Group G] (p : G × G) (x : G) :
    twoSidedSMul p x = p.1 * x * p.2⁻¹ := (rfl)

private lemma twoSidedSMul_injective {G : Type*} [Group G] (p : G × G) :
    Function.Injective (twoSidedSMul p) := fun _ _ h ↦ mul_left_cancel (mul_right_cancel h)

/-- The two-sided `MulAction (G × G) G` given by `(g₁, g₂) • x = g₁ * x * g₂⁻¹`. -/
@[instance_reducible]
def twoSidedMulAction (G : Type*) [Group G] : MulAction (G × G) G where
  smul := twoSidedSMul
  one_smul x := by change (1 : G) * x * (1 : G)⁻¹ = x; simp
  mul_smul p q x := by
    change (p.1 * q.1) * x * (p.2 * q.2)⁻¹ = p.1 * (q.1 * x * q.2⁻¹) * p.2⁻¹; group

/-- Scalar evaluation of `Matrix.SpecialLinearGroup.twoSidedMulAction`. -/
@[simp, grind =] theorem twoSidedMulAction_smul {G : Type*} [Group G] (p : G × G) (x : G) :
    (let _ := twoSidedMulAction G; p • x) = p.1 * x * p.2⁻¹ := (rfl)

/-- Induced two-sided action of `G × G` on `Ultrafilter.Boundary G`. -/
def twoSidedBoundarySMul {G : Type*} [Group G] (p : G × G) (ω : Ultrafilter.Boundary G) :
    Ultrafilter.Boundary G :=
  Ultrafilter.Boundary.map (twoSidedSMul p) (fun _ ↦ Set.Subsingleton.finite fun _ h₁ _ h₂ ↦
    twoSidedSMul_injective p (h₁.trans h₂.symm)) ω

/-- Underlying ultrafilter of `twoSidedBoundarySMul p ω`. -/
@[simp, grind =] theorem coe_twoSidedBoundarySMul {G : Type*} [Group G] (p : G × G)
    (ω : Ultrafilter.Boundary G) :
    ((twoSidedBoundarySMul p ω : Ultrafilter.Boundary G) : Ultrafilter G) =
      ω.1.map (twoSidedSMul p) := Ultrafilter.Boundary.coe_map_apply (twoSidedSMul p) _ ω

private lemma tendsto_twoSidedBoundary {G : Type*} [Group G] (p : G × G)
    (ω : Ultrafilter.Boundary G) :
    Filter.Tendsto (twoSidedSMul p) ω.1 (twoSidedBoundarySMul p ω).1 := by
  rw [coe_twoSidedBoundarySMul]; exact Filter.tendsto_map

/-- Set membership in `twoSidedBoundarySMul p ω`. -/
theorem mem_twoSidedBoundarySMul_iff {G : Type*} [Group G] (p : G × G)
    (ω : Ultrafilter.Boundary G) (s : Set G) :
    s ∈ (twoSidedBoundarySMul p ω).1 ↔ twoSidedSMul p ⁻¹' s ∈ ω.1 :=
  Ultrafilter.Boundary.mem_map_apply_iff (twoSidedSMul p) _ ω s

/-- Two-sided `MulAction (G × G) (Ultrafilter.Boundary G)` induced by `twoSidedMulAction G`. -/
@[instance_reducible]
def twoSidedBoundaryMulAction (G : Type*) [Group G] :
    MulAction (G × G) (Ultrafilter.Boundary G) :=
  let _ : MulAction (G × G) G := twoSidedMulAction G; Ultrafilter.instMulActionBoundary

/-- Scalar evaluation of `twoSidedBoundaryMulAction`. -/
@[simp, grind =] theorem twoSidedBoundaryMulAction_smul {G : Type*} [Group G] (p : G × G)
    (ω : Ultrafilter.Boundary G) :
    (let _ := twoSidedBoundaryMulAction G; p • ω) = twoSidedBoundarySMul p ω := by
  let _ : MulAction (G × G) G := twoSidedMulAction G; apply Subtype.ext
  rw [Ultrafilter.coe_smul_boundary, Ultrafilter.smulUltrafilter_def, coe_twoSidedBoundarySMul]; rfl

/-- Continuity of `twoSidedBoundarySMul p` on `Ultrafilter.Boundary G`. -/
@[continuity, fun_prop] theorem continuous_twoSidedBoundarySMul {G : Type*} [Group G] (p : G × G) :
    Continuous (twoSidedBoundarySMul p : Ultrafilter.Boundary G → Ultrafilter.Boundary G) :=
  (Ultrafilter.Boundary.map (twoSidedSMul p) _).continuous

/-- Continuous constant scalar multiplication for `twoSidedBoundaryMulAction`. -/
theorem twoSidedBoundaryContinuousConstSMul (G : Type*) [Group G] :
    @ContinuousConstSMul (G × G) (Ultrafilter.Boundary G) _
      (twoSidedBoundaryMulAction G).toSMul :=
  let _ : SMul (G × G) (Ultrafilter.Boundary G) := (twoSidedBoundaryMulAction G).toSMul
  ⟨fun p ↦ (continuous_twoSidedBoundarySMul p).congr fun ω ↦
    (twoSidedBoundaryMulAction_smul p ω).symm⟩

end TwoSidedAction

/-! ### 2. Frobenius norm, inverse-transpose symmetry, and Stone–Čech extensions -/

section FrobeniusAndNormalized

/-- Frobenius (Hilbert–Schmidt) norm `√(∑ i j, (A i j)^2)` on `3 × 3` real matrices. -/
def frobNorm (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin 3, ∑ j : Fin 3, (A i j) ^ 2)

/-- Definitional unfolding of `Matrix.SpecialLinearGroup.frobNorm`. -/
theorem frobNorm_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    frobNorm A = Real.sqrt (∑ i : Fin 3, ∑ j : Fin 3, (A i j) ^ 2) := (rfl)

/-- `frobNorm A` is always nonnegative. -/
theorem frobNorm_nonneg (A : Matrix (Fin 3) (Fin 3) ℝ) : 0 ≤ frobNorm A := Real.sqrt_nonneg _

/-- Squared Frobenius norm as the sum of squared entries. -/
theorem frobNorm_sq (A : Matrix (Fin 3) (Fin 3) ℝ) :
    frobNorm A ^ 2 = ∑ i : Fin 3, ∑ j : Fin 3, (A i j) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Squared Frobenius norm as `(Aᵀ * A).trace`. -/
theorem frobNorm_sq_eq_trace (A : Matrix (Fin 3) (Fin 3) ℝ) : frobNorm A ^ 2 = (Aᵀ * A).trace := by
  rw [frobNorm_sq, Matrix.trace, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.transpose_apply, sq]

/-- `frobNorm` is invariant under matrix transpose. -/
@[simp] theorem frobNorm_transpose (A : Matrix (Fin 3) (Fin 3) ℝ) : frobNorm Aᵀ = frobNorm A := by
  rw [frobNorm_def, frobNorm_def, Finset.sum_comm]; simp [Matrix.transpose_apply]

/-- Scaling law `frobNorm (c • A) = |c| * frobNorm A`. -/
@[simp] theorem frobNorm_smul (c : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    frobNorm (c • A) = |c| * frobNorm A := by
  have hs : (∑ i : Fin 3, ∑ j : Fin 3, ((c • A) i j) ^ 2) =
      c ^ 2 * ∑ i : Fin 3, ∑ j : Fin 3, (A i j) ^ 2 := by simp [mul_pow, Finset.mul_sum]
  rw [frobNorm_def, hs, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, frobNorm_def]

/-- Negation invariance of `frobNorm`. -/
@[simp] theorem frobNorm_neg (A : Matrix (Fin 3) (Fin 3) ℝ) : frobNorm (-A) = frobNorm A := by
  simpa using frobNorm_smul (-1) A

/-- Submultiplicativity of `frobNorm` on `3 × 3` real matrices. -/
theorem frobNorm_mul_le (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    frobNorm (A * B) ≤ frobNorm A * frobNorm B := by
  rw [frobNorm_def (A * B)]
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B), ?_⟩
  rw [mul_pow, frobNorm_sq A, frobNorm_sq B]
  calc ∑ i : Fin 3, ∑ j : Fin 3, ((A * B) i j) ^ 2
      ≤ ∑ i : Fin 3, ∑ j : Fin 3, (∑ k : Fin 3, (A i k) ^ 2) * (∑ k : Fin 3, (B k j) ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
          rw [Matrix.mul_apply]; exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = (∑ i : Fin 3, ∑ k : Fin 3, (A i k) ^ 2) * (∑ k : Fin 3, ∑ j : Fin 3, (B k j) ^ 2) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun j k ↦ (B k j) ^ 2)]

private lemma frobNorm_mul3_le (A B C : M3R) : frobNorm (A * B * C) ≤
    frobNorm A * frobNorm B * frobNorm C := le_trans (frobNorm_mul_le _ _)
  (mul_le_mul_of_nonneg_right (frobNorm_mul_le _ _) (frobNorm_nonneg _))

/-- Every matrix entry is bounded in absolute value by `frobNorm A`. -/
theorem abs_entry_le_frobNorm (A : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    |A i j| ≤ frobNorm A := by
  rw [frobNorm_def, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt <| le_trans
    (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))
    (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))

/-- `frobNorm A = 0 ↔ A = 0`. -/
@[simp] theorem frobNorm_eq_zero_iff {A : Matrix (Fin 3) (Fin 3) ℝ} : frobNorm A = 0 ↔ A = 0 :=
  ⟨fun h ↦ by ext i j; exact abs_nonpos_iff.mp (h ▸ abs_entry_le_frobNorm A i j),
   fun h ↦ by simp [h, frobNorm_def]⟩

/-- Every nonzero matrix has strictly positive `frobNorm`. -/
theorem frobNorm_pos_of_ne_zero {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A ≠ 0) : 0 < frobNorm A :=
  lt_of_le_of_ne (frobNorm_nonneg A) (Ne.symm (frobNorm_eq_zero_iff.not.mpr hA))

/-- Continuity of `frobNorm`. -/
@[continuity, fun_prop] theorem continuous_frobNorm : Continuous frobNorm :=
  Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ ↦
    continuous_finsetSum _ fun j _ ↦ ((continuous_id.matrix_elem i j).pow 2))

private lemma coe_inv_eq_transpose {g : SL3R} (hg : (g : M3R)ᵀ * (g : M3R) = 1) :
    ((g⁻¹ : SL3R) : M3R) = (g : M3R)ᵀ := by
  rw [← mul_one ((g⁻¹ : SL3R) : M3R), ← mul_eq_one_comm.mpr hg, ← Matrix.mul_assoc, ← coe_mul,
    inv_mul_cancel, coe_one, one_mul]

/-- Left `SO(3, ℝ)`-invariance of `frobNorm`. -/
theorem frobNorm_specialOrthogonal_mul (k : specialOrthogonalSubgroup)
    (A : Matrix (Fin 3) (Fin 3) ℝ) :
    frobNorm ((k.1 : Matrix (Fin 3) (Fin 3) ℝ) * A) = frobNorm A := by
  have hsq : frobNorm ((k.1 : M3R) * A) ^ 2 = frobNorm A ^ 2 := by
    rw [frobNorm_sq_eq_trace, frobNorm_sq_eq_trace, Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (k.1 : M3R)ᵀ, mem_specialOrthogonalSubgroup_iff.mp k.2, one_mul]
  rw [← Real.sqrt_sq (frobNorm_nonneg _), ← Real.sqrt_sq (frobNorm_nonneg A), hsq]

/-- Right `SO(3, ℝ)`-invariance of `frobNorm`. -/
theorem frobNorm_mul_specialOrthogonal (A : Matrix (Fin 3) (Fin 3) ℝ)
    (k : specialOrthogonalSubgroup) :
    frobNorm (A * (k.1 : Matrix (Fin 3) (Fin 3) ℝ)) = frobNorm A := by
  have hkT : ((k⁻¹ : specialOrthogonalSubgroup).1 : M3R) = (k.1 : M3R)ᵀ :=
    coe_inv_eq_transpose (mem_specialOrthogonalSubgroup_iff.mp k.2)
  rw [← frobNorm_transpose (A * (k.1 : M3R)), Matrix.transpose_mul, ← hkT,
    frobNorm_specialOrthogonal_mul k⁻¹ Aᵀ, frobNorm_transpose]

/-- Inverse-transpose automorphism `g ↦ (g⁻¹)ᵀ` on `SL(3, ℝ)`. -/
def invTranspose (g : SpecialLinearGroup (Fin 3) ℝ) : SpecialLinearGroup (Fin 3) ℝ :=
  ⟨((g⁻¹ : SL3R) : M3R)ᵀ, by rw [Matrix.det_transpose, (g⁻¹).2]⟩

/-- Matrix coercion of `invTranspose g`. -/
@[simp, grind =] theorem coe_invTranspose (g : SpecialLinearGroup (Fin 3) ℝ) :
    (invTranspose g : Matrix (Fin 3) (Fin 3) ℝ) =
      ((g⁻¹ : SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)ᵀ := (rfl)

/-- `invTranspose` preserves `1`. -/
@[simp] theorem invTranspose_one : invTranspose (1 : SpecialLinearGroup (Fin 3) ℝ) = 1 := by
  ext i j; rw [coe_invTranspose, inv_one, coe_one, Matrix.transpose_one]

/-- `invTranspose` is multiplicative. -/
@[simp] theorem invTranspose_mul (g h : SpecialLinearGroup (Fin 3) ℝ) :
    invTranspose (g * h) = invTranspose g * invTranspose h := by
  ext i j; have hmul : (g * h)⁻¹ = h⁻¹ * g⁻¹ := by group
  rw [coe_invTranspose (g * h), hmul, coe_mul, Matrix.transpose_mul, coe_mul,
    coe_invTranspose, coe_invTranspose]

/-- `invTranspose` commutes with inversion. -/
@[simp] theorem invTranspose_inv (g : SpecialLinearGroup (Fin 3) ℝ) :
    invTranspose g⁻¹ = (invTranspose g)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← invTranspose_mul, inv_mul_cancel, invTranspose_one])

/-- `invTranspose` is an involution. -/
@[simp] theorem invTranspose_invTranspose (g : SpecialLinearGroup (Fin 3) ℝ) :
    invTranspose (invTranspose g) = g := by
  ext i j
  have hmul : (invTranspose g : M3R) * (g : M3R)ᵀ = 1 := by
    rw [coe_invTranspose, ← Matrix.transpose_mul, ← coe_mul, mul_inv_cancel, coe_one,
      Matrix.transpose_one]
  rw [coe_invTranspose, ← mul_one (((invTranspose g)⁻¹ : SL3R) : M3R), ← hmul,
    ← Matrix.mul_assoc, ← coe_mul, inv_mul_cancel, coe_one, one_mul, Matrix.transpose_transpose]

/-- Inverse-transpose automorphism `γ ↦ (γ⁻¹)ᵀ` on `SL(3, ℤ)`. -/
def invTransposeInt (γ : SpecialLinearGroup (Fin 3) ℤ) : SpecialLinearGroup (Fin 3) ℤ :=
  ⟨((γ⁻¹ : SL3Z) : Matrix (Fin 3) (Fin 3) ℤ)ᵀ, by rw [Matrix.det_transpose, (γ⁻¹).2]⟩

/-- Matrix coercion of `invTransposeInt γ`. -/
@[simp, grind =] theorem coe_invTransposeInt (γ : SpecialLinearGroup (Fin 3) ℤ) :
    (invTransposeInt γ : Matrix (Fin 3) (Fin 3) ℤ) =
      ((γ⁻¹ : SpecialLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ)ᵀ := (rfl)

/-- Casting `invTransposeInt γ` to `SL(3, ℝ)` equals `invTranspose` of the cast. -/
@[simp] theorem map_invTransposeInt (γ : SpecialLinearGroup (Fin 3) ℤ) :
    SpecialLinearGroup.map (Int.castRingHom ℝ) (invTransposeInt γ) =
      invTranspose (SpecialLinearGroup.map (Int.castRingHom ℝ) γ) := by
  ext i j
  change ((invTransposeInt γ : Matrix (Fin 3) (Fin 3) ℤ) i j : ℝ) = (((castR γ)⁻¹ : SL3R) : M3R) j i
  rw [coe_invTransposeInt, Matrix.transpose_apply, ← map_inv castR γ]; rfl

private lemma castR_injective : Function.Injective castR := fun _ _ h ↦ by
  ext i j; exact Int.cast_inj.mp (congrFun (congrFun (congrArg (fun x : SL3R ↦ (x : M3R)) h) i) j)

private lemma invTransposeInt_mul (γ₁ γ₂ : SL3Z) :
    invTransposeInt (γ₁ * γ₂) = invTransposeInt γ₁ * invTransposeInt γ₂ :=
  castR_injective (by simp only [map_invTransposeInt, map_mul, invTranspose_mul])

/-- `invTransposeInt` is an involution on `SL(3, ℤ)`. -/
@[simp] theorem invTransposeInt_invTransposeInt (γ : SpecialLinearGroup (Fin 3) ℤ) :
    invTransposeInt (invTransposeInt γ) = γ :=
  castR_injective (by simp only [map_invTransposeInt, invTranspose_invTranspose])

private lemma invTransposeInt_injective : Function.Injective invTransposeInt := fun _ _ h ↦ by
  have h' := congrArg invTransposeInt h
  rwa [invTransposeInt_invTransposeInt, invTransposeInt_invTransposeInt] at h'

/-- Continuous boundary involution induced by `invTransposeInt`. -/
def invTransposeBoundary : C(Ultrafilter.Boundary (SpecialLinearGroup (Fin 3) ℤ),
    Ultrafilter.Boundary (SpecialLinearGroup (Fin 3) ℤ)) :=
  Ultrafilter.Boundary.map invTransposeInt (fun _ ↦ Set.Subsingleton.finite fun _ hx₁ _ hx₂ ↦
    invTransposeInt_injective (hx₁.trans hx₂.symm))

/-- Underlying ultrafilter of `invTransposeBoundary ω`. -/
@[simp, grind =] theorem coe_invTransposeBoundary
    (ω : Ultrafilter.Boundary (SpecialLinearGroup (Fin 3) ℤ)) :
    (invTransposeBoundary ω : Ultrafilter (SpecialLinearGroup (Fin 3) ℤ)) =
      ω.1.map invTransposeInt := Ultrafilter.Boundary.coe_map_apply invTransposeInt _ ω

private lemma tendsto_invTransposeBoundary (ω : Ultrafilter.Boundary SL3Z) :
    Filter.Tendsto invTransposeInt ω.1 (invTransposeBoundary ω).1 := by
  rw [coe_invTransposeBoundary]; exact Filter.tendsto_map

/-- Every `g : SL(3, ℝ)` has strictly positive `frobNorm`. -/
theorem frobNorm_pos (g : SpecialLinearGroup (Fin 3) ℝ) :
    0 < frobNorm (g : Matrix (Fin 3) (Fin 3) ℝ) := frobNorm_pos_of_ne_zero (coe_ne_zero g)

/-- Every `γ : SL(3, ℤ)` has `1 ≤ frobNorm (map γ)`. -/
theorem one_le_frobNorm_int (γ : SpecialLinearGroup (Fin 3) ℤ) :
    1 ≤ frobNorm (SpecialLinearGroup.map (Int.castRingHom ℝ) γ : Matrix (Fin 3) (Fin 3) ℝ) := by
  have hex : ∃ i j : Fin 3, (γ : Matrix (Fin 3) (Fin 3) ℤ) i j ≠ 0 := by
    by_contra h; push Not at h; have hdet := γ.2
    rw [show (γ : Matrix (Fin 3) (Fin 3) ℤ) = 0 from by ext i j; exact h i j,
      Matrix.det_zero] at hdet; norm_num at hdet
  obtain ⟨i, j, hij⟩ := hex
  have h1 : (1 : ℝ) ≤ |((γ : Matrix (Fin 3) (Fin 3) ℤ) i j : ℝ)| := by
    exact_mod_cast Int.one_le_abs hij
  exact le_trans h1 (abs_entry_le_frobNorm (castR γ : M3R) i j)

/-- For every `R : ℝ`, only finitely many `γ : SL(3, ℤ)` satisfy `frobNorm (map γ) ≤ R`. -/
theorem finite_frobNorm_int_le (R : ℝ) :
    {γ : SpecialLinearGroup (Fin 3) ℤ |
      frobNorm (SpecialLinearGroup.map (Int.castRingHom ℝ) γ : Matrix (Fin 3) (Fin 3) ℝ) ≤
        R}.Finite := by
  let box : Set (Matrix (Fin 3) (Fin 3) ℤ) :=
    Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Set.Icc (-⌈R⌉) ⌈R⌉
  have hsub : Subtype.val '' {γ : SL3Z | frobNorm (castR γ : M3R) ≤ R} ⊆ box := by
    rintro _ ⟨γ, hγ, rfl⟩ i _ j _
    have hle : |((γ : Matrix (Fin 3) (Fin 3) ℤ) i j : ℝ)| ≤ (⌈R⌉ : ℝ) :=
      le_trans (le_trans (abs_entry_le_frobNorm (castR γ : M3R) i j) hγ) (Int.le_ceil R)
    rw [abs_le] at hle; exact ⟨by exact_mod_cast hle.1, by exact_mod_cast hle.2⟩
  exact ((Set.Finite.pi fun _ ↦ Set.Finite.pi fun _ ↦ Set.finite_Icc _ _).subset
    hsub).of_finite_image Subtype.val_injective.injOn

/-- Along every boundary point `ω ∈ Boundary SL(3, ℤ)`, `frobNorm (map γ) → ∞`. -/
theorem tendsto_frobNorm_atTop_at_boundary
    (ω : Ultrafilter.Boundary (SpecialLinearGroup (Fin 3) ℤ)) :
    Filter.Tendsto (fun γ : SpecialLinearGroup (Fin 3) ℤ ↦
        frobNorm (SpecialLinearGroup.map (Int.castRingHom ℝ) γ : Matrix (Fin 3) (Fin 3) ℝ))
      ω.1 Filter.atTop := Filter.tendsto_atTop.mpr fun R ↦ Filter.mem_of_superset
  ((Ultrafilter.mem_boundary_iff_forall_finite.mp ω.2) _ (finite_frobNorm_int_le R))
  fun _ hγ ↦ by simpa using (not_le.mp hγ).le

/-- Frobenius unit-sphere normalization `g ↦ (frobNorm g)⁻¹ • g` on `SL(3, ℝ)`. -/
def normalizedMatrix (g : SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (frobNorm (g : Matrix (Fin 3) (Fin 3) ℝ))⁻¹ • (g : Matrix (Fin 3) (Fin 3) ℝ)

/-- Definitional unfolding of `normalizedMatrix`. -/
theorem normalizedMatrix_def (g : SpecialLinearGroup (Fin 3) ℝ) : normalizedMatrix g =
    (frobNorm (g : Matrix (Fin 3) (Fin 3) ℝ))⁻¹ • (g : Matrix (Fin 3) (Fin 3) ℝ) := (rfl)

/-- Every `normalizedMatrix g` has unit Frobenius norm. -/
@[simp] theorem frobNorm_normalizedMatrix (g : SpecialLinearGroup (Fin 3) ℝ) :
    frobNorm (normalizedMatrix g) = 1 := by
  have hpos := frobNorm_pos g
  rw [normalizedMatrix_def, frobNorm_smul, abs_of_nonneg (inv_nonneg.mpr hpos.le),
    inv_mul_cancel₀ hpos.ne']

private def frobUnitSphereSet : Set M3R := {A : M3R | frobNorm A = 1}

private lemma isCompact_frobUnitSphereSet : IsCompact frobUnitSphereSet := by
  refine (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).matrix.of_isClosed_subset
    (isClosed_eq continuous_frobNorm continuous_const) fun A hA i j ↦ ?_
  have habs := abs_entry_le_frobNorm A i j; rw [show frobNorm A = 1 from hA] at habs
  exact abs_le.mp habs

private abbrev FrobUnitSphere := ↥frobUnitSphereSet

private instance instCompactSpaceFrobUnitSphere : CompactSpace FrobUnitSphere :=
  isCompact_iff_compactSpace.mp isCompact_frobUnitSphereSet

private def normalizedSphereMap (γ : SL3Z) : FrobUnitSphere :=
  ⟨normalizedMatrix (castR γ), frobNorm_normalizedMatrix _⟩

/-- Continuous Stone–Čech extension of `γ ↦ normalizedMatrix (map γ)` to `Boundary SL(3, ℤ)`. -/
def normalizedMatrixExt :
    C(Ultrafilter.Boundary (SpecialLinearGroup (Fin 3) ℤ), Matrix (Fin 3) (Fin 3) ℝ) where
  toFun ω := (Ultrafilter.extend normalizedSphereMap ω.1).1
  continuous_toFun := continuous_subtype_val.comp
    ((continuous_ultrafilter_extend normalizedSphereMap).comp continuous_subtype_val)

/-- Continuous Stone–Čech extension of `γ ↦ normalizedMatrix (invTranspose (map γ))`. -/
def normalizedInvTransposeExt :
    C(Ultrafilter.Boundary (SpecialLinearGroup (Fin 3) ℤ), Matrix (Fin 3) (Fin 3) ℝ) :=
  normalizedMatrixExt.comp invTransposeBoundary

/-- Relation between `normalizedInvTransposeExt` and `normalizedMatrixExt`. -/
theorem normalizedInvTransposeExt_eq (ω : Ultrafilter.Boundary (SpecialLinearGroup (Fin 3) ℤ)) :
    normalizedInvTransposeExt ω = normalizedMatrixExt (invTransposeBoundary ω) := (rfl)

/-- Limit characterization of `normalizedMatrixExt` along any boundary ultrafilter. -/
theorem tendsto_normalizedMatrix_at_boundary
    (ω : Ultrafilter.Boundary (SpecialLinearGroup (Fin 3) ℤ)) :
    Filter.Tendsto (fun γ : SpecialLinearGroup (Fin 3) ℤ ↦
        normalizedMatrix (SpecialLinearGroup.map (Int.castRingHom ℝ) γ))
      ω.1 (𝓝 (normalizedMatrixExt ω)) :=
  (continuous_subtype_val.continuousAt.tendsto.comp (ultrafilter_extend_eq_iff.mp
    (rfl : Ultrafilter.extend normalizedSphereMap ω.1 = _))).congr fun _ ↦ rfl

/-- Limit characterization of `normalizedInvTransposeExt` along any boundary ultrafilter. -/
theorem tendsto_normalizedInvTranspose_at_boundary
    (ω : Ultrafilter.Boundary (SpecialLinearGroup (Fin 3) ℤ)) :
    Filter.Tendsto (fun γ : SpecialLinearGroup (Fin 3) ℤ ↦
        normalizedMatrix (invTranspose (SpecialLinearGroup.map (Int.castRingHom ℝ) γ)))
      ω.1 (𝓝 (normalizedInvTransposeExt ω)) :=
  ((tendsto_normalizedMatrix_at_boundary (invTransposeBoundary ω)).comp
    (tendsto_invTransposeBoundary ω)).congr fun γ ↦ by
      dsimp [Function.comp]; rw [map_invTransposeInt]

/-- Every boundary limit `normalizedMatrixExt ω` has Frobenius norm `1`. -/
@[simp] theorem frobNorm_normalizedMatrixExt
    (ω : Ultrafilter.Boundary (SpecialLinearGroup (Fin 3) ℤ)) :
    frobNorm (normalizedMatrixExt ω) = 1 := (Ultrafilter.extend normalizedSphereMap ω.1).2

/-- Every boundary limit `normalizedInvTransposeExt ω` has Frobenius norm `1`. -/
@[simp] theorem frobNorm_normalizedInvTransposeExt
    (ω : Ultrafilter.Boundary (SpecialLinearGroup (Fin 3) ℤ)) :
    frobNorm (normalizedInvTransposeExt ω) = 1 :=
  frobNorm_normalizedMatrixExt (invTransposeBoundary ω)

/-- Every boundary limit `normalizedMatrixExt ω` is nonzero. -/
theorem normalizedMatrixExt_ne_zero (ω : Ultrafilter.Boundary (SpecialLinearGroup (Fin 3) ℤ)) :
    normalizedMatrixExt ω ≠ 0 := fun h0 ↦ by
  have h := frobNorm_normalizedMatrixExt ω; rw [h0, frobNorm_eq_zero_iff.mpr rfl] at h
  norm_num at h

/-- Every boundary limit `normalizedInvTransposeExt ω` is nonzero. -/
theorem normalizedInvTransposeExt_ne_zero
    (ω : Ultrafilter.Boundary (SpecialLinearGroup (Fin 3) ℤ)) :
    normalizedInvTransposeExt ω ≠ 0 := normalizedMatrixExt_ne_zero (invTransposeBoundary ω)

/-- Key orthogonality relation `(normalizedInvTransposeExt ω)ᵀ * normalizedMatrixExt ω = 0`. -/
@[simp] theorem normalizedInvTransposeExt_transpose_mul_normalizedMatrixExt
    (ω : Ultrafilter.Boundary (SpecialLinearGroup (Fin 3) ℤ)) :
    (normalizedInvTransposeExt ω)ᵀ * normalizedMatrixExt ω = 0 := by
  let f : SL3Z → M3R := fun γ ↦
    (normalizedMatrix (invTranspose (castR γ)))ᵀ * normalizedMatrix (castR γ)
  have ht1 : Filter.Tendsto f ω.1 (𝓝 ((normalizedInvTransposeExt ω)ᵀ * normalizedMatrixExt ω)) :=
    ((continuous_id.matrix_transpose.tendsto _).comp
      (tendsto_normalizedInvTranspose_at_boundary ω)).mul (tendsto_normalizedMatrix_at_boundary ω)
  have hfeq (γ : SL3Z) : f γ =
      (frobNorm (invTranspose (castR γ) : M3R) * frobNorm (castR γ : M3R))⁻¹ • (1 : M3R) := by
    set g := castR γ; dsimp only [f]
    rw [normalizedMatrix_def (invTranspose g), normalizedMatrix_def g,
      Matrix.transpose_smul, smul_mul_smul_comm, mul_inv, mul_comm, coe_invTranspose g,
      Matrix.transpose_transpose, ← coe_mul, inv_mul_cancel, coe_one]
  have hprod : Filter.Tendsto
      (fun γ : SL3Z ↦ frobNorm (invTranspose (castR γ) : M3R) * frobNorm (castR γ : M3R))
      ω.1 Filter.atTop := Filter.tendsto_atTop.mpr fun R ↦ by
    filter_upwards [Filter.tendsto_atTop.mp (tendsto_frobNorm_atTop_at_boundary ω) R] with γ hγ
    have h1 : (1 : ℝ) ≤ frobNorm (invTranspose (castR γ) : M3R) := by
      simpa only [map_invTransposeInt] using one_le_frobNorm_int (invTransposeInt γ)
    nlinarith [frobNorm_nonneg (castR γ : M3R)]
  have ht0 := (tendsto_inv_atTop_zero.comp hprod).smul (tendsto_const_nhds (x := (1 : M3R)))
  rw [zero_smul] at ht0
  exact tendsto_nhds_unique ht1 (ht0.congr fun γ ↦ (hfeq γ).symm)

private lemma tendsto_normalized_mul_left_right
    {ω : Ultrafilter.Boundary SL3Z} {f : SL3Z → SL3R} {X : M3R}
    (hf : Filter.Tendsto (fun γ ↦ normalizedMatrix (f γ)) ω.1 (𝓝 X)) (A B : SL3R) :
    ∃ c : ℝ, 0 < c ∧ Filter.Tendsto (fun γ ↦ normalizedMatrix (A * f γ * B)) ω.1
      (𝓝 (c • ((A : M3R) * X * (B : M3R)))) := by
  let m : ℝ := (frobNorm (A : M3R) * frobNorm (B : M3R))⁻¹
  let M : ℝ := frobNorm ((A⁻¹ : SL3R) : M3R) * frobNorm ((B⁻¹ : SL3R) : M3R)
  let u : SL3Z → ℝ := fun γ ↦ frobNorm (f γ : M3R) / frobNorm ((A * f γ * B : SL3R) : M3R)
  have hu_mem : ∀ γ, u γ ∈ Set.Icc m M := fun γ ↦ by
    have hn2 : 0 < frobNorm ((A * f γ * B : SL3R) : M3R) := frobNorm_pos (A * f γ * B)
    refine ⟨?_, (div_le_iff₀ hn2).mpr ?_⟩
    · dsimp only [u, m]; rw [le_div_iff₀ hn2,
        inv_mul_le_iff₀ (mul_pos (frobNorm_pos A) (frobNorm_pos B)), coe_mul, coe_mul]
      exact le_trans (frobNorm_mul3_le _ _ _) (by rw [mul_right_comm])
    · rw [show (f γ : M3R) =
          ((A⁻¹ : SL3R) : M3R) * ((A * f γ * B : SL3R) : M3R) * ((B⁻¹ : SL3R) : M3R) by
        rw [← coe_mul, ← coe_mul, show A⁻¹ * (A * f γ * B) * B⁻¹ = f γ from by group]]
      exact le_trans (frobNorm_mul3_le _ _ _) (by
        rw [mul_assoc, mul_comm (frobNorm ((A * f γ * B : SL3R) : M3R)), ← mul_assoc])
  obtain ⟨c, hc_mem, hc_tend⟩ := isCompact_Icc.ultrafilter_le_nhds (ω.1.map u)
    (Filter.le_principal_iff.mpr <| Ultrafilter.mem_map.mpr (Filter.Eventually.of_forall hu_mem))
  have hc_tend' : Filter.Tendsto u ω.1 (𝓝 c) := hc_tend
  refine ⟨c, lt_of_lt_of_le (inv_pos.mpr (mul_pos (frobNorm_pos A) (frobNorm_pos B))) hc_mem.1,
    (hc_tend'.smul ((tendsto_const_nhds.mul hf).mul tendsto_const_nhds)).congr fun γ ↦ ?_⟩
  have hn1 : frobNorm (f γ : M3R) ≠ 0 := (frobNorm_pos (f γ)).ne'
  dsimp only [u]; rw [normalizedMatrix_def (f γ), normalizedMatrix_def (A * f γ * B),
    coe_mul, coe_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]; congr 1; field_simp [hn1]

/-- Left/right scaling law for `normalizedMatrixExt` under `SL(3, ℤ) × SL(3, ℤ)`. -/
theorem normalizedMatrixExt_twoSidedBoundarySMul (h₁ h₂ : SpecialLinearGroup (Fin 3) ℤ)
    (ω : Ultrafilter.Boundary (SpecialLinearGroup (Fin 3) ℤ)) :
    ∃ c : ℝ, 0 < c ∧ normalizedMatrixExt (twoSidedBoundarySMul (h₁, h₂) ω) =
      c • ((SpecialLinearGroup.map (Int.castRingHom ℝ) h₁ : Matrix (Fin 3) (Fin 3) ℝ) *
        normalizedMatrixExt ω *
        (SpecialLinearGroup.map (Int.castRingHom ℝ) h₂⁻¹ : Matrix (Fin 3) (Fin 3) ℝ)) := by
  obtain ⟨c, hc_pos, hlim⟩ := tendsto_normalized_mul_left_right
    (tendsto_normalizedMatrix_at_boundary ω) (castR h₁) (castR h₂⁻¹)
  have hlim' : Filter.Tendsto (fun γ : SL3Z ↦ normalizedMatrix (castR (twoSidedSMul (h₁, h₂) γ)))
      ω.1 (𝓝 (c • ((castR h₁ : M3R) * normalizedMatrixExt ω * (castR h₂⁻¹ : M3R)))) :=
    hlim.congr fun γ ↦ by rw [twoSidedSMul_def, map_mul, map_mul]
  exact ⟨c, hc_pos, tendsto_nhds_unique ((tendsto_normalizedMatrix_at_boundary _).comp
    (tendsto_twoSidedBoundary (h₁, h₂) ω)) hlim'⟩

/-- Left/right scaling law for `normalizedInvTransposeExt` under `SL(3, ℤ) × SL(3, ℤ)`. -/
theorem normalizedInvTransposeExt_twoSidedBoundarySMul (h₁ h₂ : SpecialLinearGroup (Fin 3) ℤ)
    (ω : Ultrafilter.Boundary (SpecialLinearGroup (Fin 3) ℤ)) :
    ∃ c : ℝ, 0 < c ∧ normalizedInvTransposeExt (twoSidedBoundarySMul (h₁, h₂) ω) =
      c • ((invTranspose (SpecialLinearGroup.map (Int.castRingHom ℝ) h₁) :
        Matrix (Fin 3) (Fin 3) ℝ) * normalizedInvTransposeExt ω *
        (SpecialLinearGroup.map (Int.castRingHom ℝ) h₂ : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) := by
  obtain ⟨c, hc_pos, hlim⟩ := tendsto_normalized_mul_left_right
    (tendsto_normalizedInvTranspose_at_boundary ω)
    (invTranspose (castR h₁)) (invTranspose (castR h₂⁻¹))
  rw [show (invTranspose (castR h₂⁻¹) : M3R) = (castR h₂ : M3R)ᵀ by
    rw [coe_invTranspose, map_inv, inv_inv]] at hlim
  have hlim' : Filter.Tendsto
      (fun γ : SL3Z ↦ normalizedMatrix (invTranspose (castR (twoSidedSMul (h₁, h₂) γ)))) ω.1
      (𝓝 (c • ((invTranspose (castR h₁) : M3R) * normalizedInvTransposeExt ω *
        (castR h₂ : M3R)ᵀ))) := hlim.congr fun γ ↦ by
    rw [twoSidedSMul_def, map_mul, map_mul, invTranspose_mul, invTranspose_mul]
  exact ⟨c, hc_pos, tendsto_nhds_unique ((tendsto_normalizedInvTranspose_at_boundary _).comp
    (tendsto_twoSidedBoundary (h₁, h₂) ω)) hlim'⟩

end FrobeniusAndNormalized

/-! ### 3. Singular values, SVD decomposition, and rank-one boundary characterization -/

section SingularValuesAndRank

private lemma dotProduct_self_pos_of_ne_zero {v : Fin 3 → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  exact Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _) ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

private lemma isPosDef_transpose_mul_self (g : SL3R) : ((g : M3R)ᵀ * (g : M3R)).PosDef := by
  let A : M3R := g
  have hHerm : (Aᵀ * A).IsHermitian := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_conjTranspose_mul_self A
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
  have hAx : A *ᵥ x ≠ 0 := fun h0 ↦ hx <| by
    rw [← Matrix.one_mulVec x, ← coe_one (n := Fin 3) (R := ℝ), ← inv_mul_cancel g, coe_mul,
      ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
  rw [show star x ⬝ᵥ ((Aᵀ * A) *ᵥ x) = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) by
    rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]]
  exact dotProduct_self_pos_of_ne_zero hAx

private lemma eigenvalues₀_eq_eigenvalues {A : M3R} (hA : A.IsHermitian) :
    ∃ e : Fin 3 ≃ Fin 3, ∀ i : Fin 3, hA.eigenvalues₀ i = hA.eigenvalues (e i) := by
  let e₀ : Fin (Fintype.card (Fin 3)) ≃ Fin 3 :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 3)))
  refine ⟨e₀, fun i ↦ ?_⟩; let j : Fin (Fintype.card (Fin 3)) := i
  change hA.eigenvalues₀ j = hA.eigenvalues (e₀ j)
  rw [Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply]

/-- Ordered singular values `s 0 ≥ s 1 ≥ s 2 > 0` of `g : SL(3, ℝ)`. -/
def singularValues (g : SpecialLinearGroup (Fin 3) ℝ) (i : Fin 3) : ℝ :=
  Real.sqrt ((isPosDef_transpose_mul_self g).1.eigenvalues₀ i)

private lemma singularValues_sq (g : SL3R) (i : Fin 3) :
    singularValues g i ^ 2 = (isPosDef_transpose_mul_self g).1.eigenvalues₀ i := by
  have hpos := isPosDef_transpose_mul_self g; obtain ⟨e, he⟩ := eigenvalues₀_eq_eigenvalues hpos.1
  rw [singularValues, Real.sq_sqrt (by rw [he i]; exact (hpos.eigenvalues_pos (e i)).le)]

/-- Every singular value of `g : SL(3, ℝ)` is strictly positive. -/
theorem singularValues_pos (g : SpecialLinearGroup (Fin 3) ℝ) (i : Fin 3) :
    0 < singularValues g i := by
  have hpos := isPosDef_transpose_mul_self g; obtain ⟨e, he⟩ := eigenvalues₀_eq_eigenvalues hpos.1
  rw [singularValues, he i]; exact Real.sqrt_pos.mpr (hpos.eigenvalues_pos (e i))

/-- Singular values of `g : SL(3, ℝ)` are nonincreasing: `s 0 ≥ s 1 ≥ s 2`. -/
theorem singularValues_antitone (g : SpecialLinearGroup (Fin 3) ℝ) :
    Antitone (singularValues g) := fun _ _ hij ↦
  Real.sqrt_le_sqrt ((isPosDef_transpose_mul_self g).1.eigenvalues₀_antitone hij)

/-- Product of singular values of `g : SL(3, ℝ)` equals `1`. -/
@[simp] theorem prod_singularValues (g : SpecialLinearGroup (Fin 3) ℝ) :
    singularValues g 0 * singularValues g 1 * singularValues g 2 = 1 := by
  have hpos := isPosDef_transpose_mul_self g; obtain ⟨e, he⟩ := eigenvalues₀_eq_eigenvalues hpos.1
  have hprod_sq : (singularValues g 0 * singularValues g 1 * singularValues g 2) ^ 2 = 1 := by
    calc (singularValues g 0 * singularValues g 1 * singularValues g 2) ^ 2
        = singularValues g 0 ^ 2 * singularValues g 1 ^ 2 * singularValues g 2 ^ 2 := by ring
      _ = ∏ i : Fin 3, hpos.1.eigenvalues (e i) := by
          simp only [Fin.prod_univ_three, singularValues_sq, he]
      _ = ∏ i : Fin 3, hpos.1.eigenvalues i := Fintype.prod_equiv e _ _ fun _ ↦ rfl
      _ = ((g : M3R)ᵀ * (g : M3R)).det := by simpa using hpos.1.det_eq_prod_eigenvalues.symm
      _ = 1 := by rw [Matrix.det_mul, Matrix.det_transpose, g.2, mul_one]
  nlinarith [mul_pos (mul_pos (singularValues_pos g 0) (singularValues_pos g 1))
    (singularValues_pos g 2)]

/-- Frobenius norm squared equals the sum of squared singular values. -/
theorem frobNorm_eq_sqrt_sum_sq_singularValues (g : SpecialLinearGroup (Fin 3) ℝ) :
    frobNorm (g : Matrix (Fin 3) (Fin 3) ℝ) =
      Real.sqrt (singularValues g 0 ^ 2 + singularValues g 1 ^ 2 + singularValues g 2 ^ 2) := by
  have hpos := isPosDef_transpose_mul_self g; obtain ⟨e, he⟩ := eigenvalues₀_eq_eigenvalues hpos.1
  have hsum : frobNorm (g : M3R) ^ 2 =
      singularValues g 0 ^ 2 + singularValues g 1 ^ 2 + singularValues g 2 ^ 2 := by
    calc frobNorm (g : M3R) ^ 2 = ((g : M3R)ᵀ * (g : M3R)).trace := frobNorm_sq_eq_trace _
      _ = ∑ i : Fin 3, hpos.1.eigenvalues i := by simpa using hpos.1.trace_eq_sum_eigenvalues
      _ = ∑ i : Fin 3, hpos.1.eigenvalues (e i) := (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm
      _ = singularValues g 0 ^ 2 + singularValues g 1 ^ 2 + singularValues g 2 ^ 2 := by
          simp only [Fin.sum_univ_three, singularValues_sq, he]
  rw [← Real.sqrt_sq (frobNorm_nonneg _), hsum]

/-- The largest singular value of `g : SL(3, ℝ)` is at least `1`. -/
theorem one_le_singularValues_zero (g : SpecialLinearGroup (Fin 3) ℝ) :
    1 ≤ singularValues g 0 := by
  by_contra hlt; push Not at hlt
  have h1 := lt_of_le_of_lt (singularValues_antitone g (by decide : (0 : Fin 3) ≤ 1)) hlt
  have h2 := lt_of_le_of_lt (singularValues_antitone g (by decide : (0 : Fin 3) ≤ 2)) hlt
  have h01 : singularValues g 0 * singularValues g 1 < 1 := by
    nlinarith [singularValues_pos g 0, singularValues_pos g 1]
  nlinarith [singularValues_pos g 2, prod_singularValues g]

/-- Every `g : SL(3, ℝ)` has `1 ≤ frobNorm g`. -/
theorem one_le_frobNorm_coe (g : SpecialLinearGroup (Fin 3) ℝ) :
    1 ≤ frobNorm (g : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [frobNorm_eq_sqrt_sum_sq_singularValues]; refine Real.le_sqrt_of_sq_le ?_
  have hs0 := one_le_singularValues_zero g
  nlinarith [sq_nonneg (singularValues g 1), sq_nonneg (singularValues g 2)]

private lemma diag_sv_inv_mul (g : SL3R) :
    Matrix.diagonal (fun i ↦ (singularValues g i)⁻¹) * Matrix.diagonal (singularValues g) = 1 ∧
      Matrix.diagonal (singularValues g) * Matrix.diagonal (fun i ↦ (singularValues g i)⁻¹) = 1 :=
  ⟨by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; ext i; simp [(singularValues_pos g i).ne'],
   by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; ext i; simp [(singularValues_pos g i).ne']⟩

/-- Singular value decomposition `g = a * diag(s₀, s₁, s₂) * b` with `a, b ∈ SO(3, ℝ)`. -/
theorem exists_svd (g : SpecialLinearGroup (Fin 3) ℝ) :
    ∃ a b : specialOrthogonalSubgroup, (g : Matrix (Fin 3) (Fin 3) ℝ) =
      (a.1 : Matrix (Fin 3) (Fin 3) ℝ) * Matrix.diagonal (singularValues g) *
        (b.1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  let A : M3R := g; have hpos := isPosDef_transpose_mul_self g
  let U : M3R := hpos.1.eigenvectorUnitary
  have hUU : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff'.mp hpos.1.eigenvectorUnitary.2
  have hspec : Uᵀ * (Aᵀ * A) * U = Matrix.diagonal hpos.1.eigenvalues := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def, RCLike.ofReal_real_eq_id]
      using hpos.1.conjStarAlgAut_star_eigenvectorUnitary
  obtain ⟨e, he⟩ := eigenvalues₀_eq_eigenvalues hpos.1
  let eig₀ : Fin 3 → ℝ := fun i ↦ hpos.1.eigenvalues₀ i
  let V₀ : M3R := Matrix.of fun i j ↦ U i (e j)
  have hV₀_orth : V₀ᵀ * V₀ = 1 := by
    ext i j; rw [show (V₀ᵀ * V₀) i j = (Uᵀ * U) (e i) (e j) by simp [Matrix.mul_apply, V₀]]
    simp [hUU, Matrix.one_apply, e.injective.eq_iff]
  have hV₀_spec : V₀ᵀ * (Aᵀ * A) * V₀ = Matrix.diagonal eig₀ := by
    ext i j; rw [show (V₀ᵀ * (Aᵀ * A) * V₀) i j = (Uᵀ * (Aᵀ * A) * U) (e i) (e j) by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, V₀, Matrix.of_apply,
        Finset.sum_mul, Finset.mul_sum], hspec]
    by_cases hij : i = j
    · subst hij; simpa only [Matrix.diagonal_apply, ↓reduceIte] using (he i).symm
    · simp only [Matrix.diagonal_apply, hij, ↓reduceIte, e.injective.ne hij]
  let b₀ : M3R := V₀ᵀ
  have hb₀_orth : b₀ᵀ * b₀ = 1 := by simpa [b₀] using mul_eq_one_comm.mpr hV₀_orth
  let D : M3R := Matrix.diagonal (singularValues g)
  let Dinv : M3R := Matrix.diagonal (fun i ↦ (singularValues g i)⁻¹)
  obtain ⟨hDinv_mul_D, hD_mul_Dinv⟩ := diag_sv_inv_mul g
  have hD_sq : D * D = Matrix.diagonal eig₀ := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; simpa [sq] using singularValues_sq g i
  let a₀ : M3R := A * b₀ᵀ * Dinv
  have ha₀_orth : a₀ᵀ * a₀ = 1 := by
    have hDT : Dinvᵀ = Dinv := Matrix.diagonal_transpose _
    rw [show a₀ᵀ * a₀ = Dinv * (V₀ᵀ * (Aᵀ * A) * V₀) * Dinv by
          simp [a₀, b₀, Matrix.transpose_mul, hDT, Matrix.mul_assoc],
      hV₀_spec, ← hD_sq, show Dinv * (D * D) * Dinv = (Dinv * D) * (D * Dinv) by
        simp [Matrix.mul_assoc], hDinv_mul_D, hD_mul_Dinv, mul_one]
  have hfact₀ : a₀ * D * b₀ = A := by
    rw [show a₀ * D * b₀ = A * b₀ᵀ * (Dinv * D) * b₀ by simp [a₀, Matrix.mul_assoc],
      hDinv_mul_D, mul_one, Matrix.mul_assoc, hb₀_orth, mul_one]
  have hdet_prod : a₀.det * b₀.det = 1 := by
    have h := congrArg Matrix.det hfact₀
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_three,
      prod_singularValues, mul_one] at h; exact h.trans g.2
  have hb₀_sq : b₀.det ^ 2 = 1 := by
    have h := congrArg Matrix.det hb₀_orth
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at h
  rcases sq_eq_one_iff.mp hb₀_sq with hb1 | hbm1
  · exact ⟨⟨⟨a₀, by nlinarith⟩, mem_specialOrthogonalSubgroup_iff.mpr ha₀_orth⟩,
      ⟨⟨b₀, hb1⟩, mem_specialOrthogonalSubgroup_iff.mpr hb₀_orth⟩, hfact₀.symm⟩
  · let J : M3R := Matrix.diagonal ![-1, 1, 1]
    have hJT : Jᵀ = J := Matrix.diagonal_transpose _
    have hJJ : J * J = 1 := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; ext i; fin_cases i <;> simp
    have hJdet : J.det = -1 := by simp [J, Matrix.det_diagonal, Fin.prod_univ_three]
    have hJDJ : J * D * J = D := by
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1; ext i; fin_cases i <;> simp
    have ha₁_orth : (a₀ * J)ᵀ * (a₀ * J) = 1 := by
      rw [show (a₀ * J)ᵀ * (a₀ * J) = J * (a₀ᵀ * a₀) * J by
        simp [Matrix.transpose_mul, hJT, Matrix.mul_assoc], ha₀_orth, mul_one, hJJ]
    have hb₁_orth : (J * b₀)ᵀ * (J * b₀) = 1 := by
      rw [show (J * b₀)ᵀ * (J * b₀) = b₀ᵀ * (J * J) * b₀ by
        simp [Matrix.transpose_mul, hJT, Matrix.mul_assoc], hJJ, mul_one, hb₀_orth]
    have ha1 : a₀.det = -1 := by nlinarith
    exact ⟨⟨⟨a₀ * J, by simp [ha1, hJdet]⟩, mem_specialOrthogonalSubgroup_iff.mpr ha₁_orth⟩,
      ⟨⟨J * b₀, by simp [hbm1, hJdet]⟩, mem_specialOrthogonalSubgroup_iff.mpr hb₁_orth⟩, by
        rw [show a₀ * J * D * (J * b₀) = a₀ * (J * D * J) * b₀ by simp [Matrix.mul_assoc],
          hJDJ, hfact₀]⟩

/-- Singular values of `invTranspose g` are `![s₂⁻¹, s₁⁻¹, s₀⁻¹]`. -/
theorem singularValues_invTranspose (g : SpecialLinearGroup (Fin 3) ℝ) :
    singularValues (invTranspose g) =
      ![(singularValues g 2)⁻¹, (singularValues g 1)⁻¹, (singularValues g 0)⁻¹] := by
  obtain ⟨a, b, hsvd⟩ := exists_svd g; let A : M3R := a.1; let B : M3R := b.1
  have hAA : Aᵀ * A = 1 := mem_specialOrthogonalSubgroup_iff.mp a.2
  have hAA' : A * Aᵀ = 1 := mul_eq_one_comm.mpr hAA
  have hBB' : B * Bᵀ = 1 := mul_eq_one_comm.mpr (mem_specialOrthogonalSubgroup_iff.mp b.2)
  let Dinv : M3R := Matrix.diagonal (fun i ↦ (singularValues g i)⁻¹)
  have hg_mul : (g : M3R) * (Bᵀ * Dinv * Aᵀ) = 1 := by
    rw [hsvd, show A * Matrix.diagonal (singularValues g) * B * (Bᵀ * Dinv * Aᵀ) =
        A * (Matrix.diagonal (singularValues g) * (B * Bᵀ) * Dinv) * Aᵀ by
      simp only [Matrix.mul_assoc], hBB', mul_one, (diag_sv_inv_mul g).2, mul_one, hAA']
  have hginv : ((g⁻¹ : SL3R) : M3R) = Bᵀ * Dinv * Aᵀ := by
    rw [← mul_one ((g⁻¹ : SL3R) : M3R), ← hg_mul, ← Matrix.mul_assoc, ← coe_mul, inv_mul_cancel,
      coe_one, one_mul]
  have hinvT : (invTranspose g : M3R) = A * Dinv * B := by
    rw [coe_invTranspose, hginv, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hgram : (invTranspose g : M3R)ᵀ * (invTranspose g : M3R) = Bᵀ * (Dinv * Dinv) * B := by
    rw [hinvT, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose]
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Aᵀ, hAA, one_mul]
  have hchar : ((invTranspose g : M3R)ᵀ * (invTranspose g : M3R)).charpoly =
      ∏ i : Fin 3, (Polynomial.X - Polynomial.C ((singularValues g i)⁻¹ ^ 2)) := by
    rw [hgram, Matrix.mul_assoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc,
      hBB', mul_one, Matrix.diagonal_mul_diagonal,
      show (fun i ↦ (singularValues g i)⁻¹ * (singularValues g i)⁻¹) =
        fun i ↦ (singularValues g i)⁻¹ ^ 2 from funext fun _ ↦ (sq _).symm,
      Matrix.charpoly_diagonal]
  have hpos := isPosDef_transpose_mul_self (invTranspose g)
  have hlist := hpos.1.sort_roots_charpoly_eq_eigenvalues₀
  let x₀ := (singularValues g 0)⁻¹ ^ 2; let x₁ := (singularValues g 1)⁻¹ ^ 2
  let x₂ := (singularValues g 2)⁻¹ ^ 2
  have hroots : (((invTranspose g : M3R)ᵀ * (invTranspose g : M3R)).charpoly.roots.map RCLike.re) =
      Multiset.ofList [x₀, x₁, x₂] := by
    rw [hchar, Polynomial.roots_prod _ _
      (by simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero])]
    simp [x₀, x₁, x₂, Fin.univ_val_map, Multiset.map_coe, RCLike.re_to_real]
  have hs01 : x₀ ≤ x₁ := pow_le_pow_left₀ (inv_nonneg.mpr (singularValues_pos g 0).le)
    (inv_anti₀ (singularValues_pos g 1) (singularValues_antitone g (by decide : (0 : Fin 3) ≤ 1))) 2
  have hs12 : x₁ ≤ x₂ := pow_le_pow_left₀ (inv_nonneg.mpr (singularValues_pos g 1).le)
    (inv_anti₀ (singularValues_pos g 2) (singularValues_antitone g (by decide : (1 : Fin 3) ≤ 2))) 2
  have hmset : Multiset.ofList [x₀, x₁, x₂] = Multiset.ofList [x₂, x₁, x₀] :=
    Multiset.coe_eq_coe.mpr ((List.Perm.swap x₁ x₀ [x₂]).trans
      ((List.Perm.cons x₁ (List.Perm.swap x₂ x₀ [])).trans (List.Perm.swap x₂ x₁ [x₀])))
  have hpair : List.Pairwise (fun a b : ℝ ↦ decide (a ≥ b) = true) [x₂, x₁, x₀] := by
    simp only [List.pairwise_cons, decide_eq_true_eq, ge_iff_le]
    exact ⟨fun b hb ↦ (List.mem_cons.mp hb).elim (· ▸ hs12)
        fun hb' ↦ (List.mem_singleton.mp hb').symm ▸ le_trans hs01 hs12,
      fun b hb ↦ (List.mem_singleton.mp hb).symm ▸ hs01,
      fun _ h ↦ (List.not_mem_nil h).elim, List.Pairwise.nil⟩
  rw [hroots] at hlist
  change (Multiset.ofList [x₀, x₁, x₂]).sort (· ≥ ·) = List.ofFn hpos.1.eigenvalues₀ at hlist
  rw [hmset, Multiset.coe_sort, List.mergeSort_of_pairwise hpair] at hlist
  have heig : (hpos.1.eigenvalues₀ : Fin 3 → ℝ) = ![x₂, x₁, x₀] :=
    List.ofFn_inj.mp (by change _ = List.ofFn ![x₂, x₁, x₀]; rw [← hlist]; simp)
  ext i; rw [singularValues, congrFun heig i]
  fin_cases i <;> exact Real.sqrt_sq (inv_nonneg.mpr (singularValues_pos g _).le)

/-- First singular-value ratio `s₀ / s₁` on `SL(3, ℝ)`. -/
def singularRatio12 (g : SpecialLinearGroup (Fin 3) ℝ) : ℝ :=
  singularValues g 0 / singularValues g 1

/-- Second singular-value ratio `s₁ / s₂` on `SL(3, ℝ)`. -/
def singularRatio23 (g : SpecialLinearGroup (Fin 3) ℝ) : ℝ :=
  singularValues g 1 / singularValues g 2

/-- `singularRatio12 (invTranspose g) = singularRatio23 g`. -/
@[simp] theorem singularRatio12_invTranspose (g : SpecialLinearGroup (Fin 3) ℝ) :
    singularRatio12 (invTranspose g) = singularRatio23 g := by
  rw [singularRatio12, singularRatio23, singularValues_invTranspose]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, inv_div_inv]

/-- `singularRatio23 (invTranspose g) = singularRatio12 g`. -/
@[simp] theorem singularRatio23_invTranspose (g : SpecialLinearGroup (Fin 3) ℝ) :
    singularRatio23 (invTranspose g) = singularRatio12 g :=
  (singularRatio12_invTranspose (invTranspose g)).symm.trans (by rw [invTranspose_invTranspose])

/-- `1 ≤ singularRatio12 g` for every `g : SL(3, ℝ)`. -/
theorem one_le_singularRatio12 (g : SpecialLinearGroup (Fin 3) ℝ) : 1 ≤ singularRatio12 g :=
  (one_le_div (singularValues_pos g 1)).mpr
    (singularValues_antitone g (by decide : (0 : Fin 3) ≤ 1))

/-- `1 ≤ singularRatio23 g` for every `g : SL(3, ℝ)`. -/
theorem one_le_singularRatio23 (g : SpecialLinearGroup (Fin 3) ℝ) : 1 ≤ singularRatio23 g :=
  (one_le_div (singularValues_pos g 2)).mpr
    (singularValues_antitone g (by decide : (1 : Fin 3) ≤ 2))

/-- Continuous Stone–Čech extension of `singularRatio12` into `ℝ≥0∞`. -/
def singularRatio12Ext :
    C(Ultrafilter.Boundary (SpecialLinearGroup (Fin 3) ℤ), ℝ≥0∞) where
  toFun ω := Ultrafilter.extend (fun γ : SL3Z ↦ ENNReal.ofReal (singularRatio12 (castR γ))) ω.1
  continuous_toFun := (continuous_ultrafilter_extend _).comp continuous_subtype_val

/-- Continuous Stone–Čech extension of `singularRatio23` into `ℝ≥0∞`. -/
def singularRatio23Ext : C(Ultrafilter.Boundary (SpecialLinearGroup (Fin 3) ℤ), ℝ≥0∞) :=
  singularRatio12Ext.comp invTransposeBoundary

/-- Relation between `singularRatio23Ext` and `singularRatio12Ext`. -/
theorem singularRatio23Ext_eq (ω : Ultrafilter.Boundary (SpecialLinearGroup (Fin 3) ℤ)) :
    singularRatio23Ext ω = singularRatio12Ext (invTransposeBoundary ω) := (rfl)

/-- Limit characterization of `singularRatio12Ext` along any boundary ultrafilter. -/
theorem tendsto_singularRatio12_at_boundary
    (ω : Ultrafilter.Boundary (SpecialLinearGroup (Fin 3) ℤ)) :
    Filter.Tendsto (fun γ : SpecialLinearGroup (Fin 3) ℤ ↦
        ENNReal.ofReal (singularRatio12 (SpecialLinearGroup.map (Int.castRingHom ℝ) γ)))
      ω.1 (𝓝 (singularRatio12Ext ω)) := ultrafilter_extend_eq_iff.mp rfl

/-- Limit characterization of `singularRatio23Ext` along any boundary ultrafilter. -/
theorem tendsto_singularRatio23_at_boundary
    (ω : Ultrafilter.Boundary (SpecialLinearGroup (Fin 3) ℤ)) :
    Filter.Tendsto (fun γ : SpecialLinearGroup (Fin 3) ℤ ↦
        ENNReal.ofReal (singularRatio23 (SpecialLinearGroup.map (Int.castRingHom ℝ) γ)))
      ω.1 (𝓝 (singularRatio23Ext ω)) :=
  ((tendsto_singularRatio12_at_boundary (invTransposeBoundary ω)).comp
    (tendsto_invTransposeBoundary ω)).congr fun γ ↦ by
      dsimp [Function.comp]; rw [map_invTransposeInt, singularRatio12_invTranspose]

/-- Characterization of `singularRatio12Ext ω = ⊤`: `s₀ / s₁ → ∞` iff
`(normalizedMatrixExt ω).rank = 1`. -/
theorem singularRatio12Ext_eq_top_iff_rank_eq_one
    (ω : Ultrafilter.Boundary (SpecialLinearGroup (Fin 3) ℤ)) :
    singularRatio12Ext ω = ⊤ ↔ (normalizedMatrixExt ω).rank = 1 := by
  let a (γ : SL3Z) := (exists_svd (castR γ)).choose
  let b (γ : SL3Z) := (exists_svd (castR γ)).choose_spec.choose
  have hsvd (γ : SL3Z) : (castR γ : M3R) =
      ((a γ).1 : M3R) * Matrix.diagonal (singularValues (castR γ)) * ((b γ).1 : M3R) :=
    (exists_svd (castR γ)).choose_spec.choose_spec
  let d : SL3Z → (Fin 3 → Set.Icc (0 : ℝ) 1) := fun γ i ↦
    ⟨singularValues (castR γ) i / frobNorm (castR γ : M3R), by
      have hn := frobNorm_pos (castR γ)
      refine ⟨div_nonneg (singularValues_pos _ _).le hn.le, (div_le_one hn).mpr ?_⟩
      rw [frobNorm_eq_sqrt_sum_sq_singularValues]; refine Real.le_sqrt_of_sq_le ?_
      fin_cases i <;> dsimp <;> nlinarith [sq_nonneg (singularValues (castR γ) 0),
        sq_nonneg (singularValues (castR γ) 1), sq_nonneg (singularValues (castR γ) 2)]⟩
  let a_inf := Ultrafilter.extend a ω.1; let b_inf := Ultrafilter.extend b ω.1
  let d_inf_sub := Ultrafilter.extend d ω.1; let d_inf : Fin 3 → ℝ := fun i ↦ (d_inf_sub i).1
  have ha_tend : Filter.Tendsto a ω.1 (𝓝 a_inf) := ultrafilter_extend_eq_iff.mp rfl
  have hb_tend : Filter.Tendsto b ω.1 (𝓝 b_inf) := ultrafilter_extend_eq_iff.mp rfl
  have hd_sub : Filter.Tendsto d ω.1 (𝓝 d_inf_sub) := ultrafilter_extend_eq_iff.mp rfl
  have hd_tend (i : Fin 3) : Filter.Tendsto (fun γ ↦ (d γ i).1) ω.1 (𝓝 (d_inf i)) :=
    continuous_subtype_val.continuousAt.tendsto.comp (tendsto_pi_nhds.mp hd_sub i)
  have hd_nonneg (i : Fin 3) : 0 ≤ d_inf i := (d_inf_sub i).2.1
  have hd_mono {i j : Fin 3} (hij : i ≤ j) : d_inf j ≤ d_inf i :=
    le_of_tendsto_of_tendsto (hd_tend j) (hd_tend i) (Filter.Eventually.of_forall fun γ ↦
      div_le_div_of_nonneg_right (singularValues_antitone _ hij) (frobNorm_pos _).le)
  have hd_sum_sq : d_inf 0 ^ 2 + d_inf 1 ^ 2 + d_inf 2 ^ 2 = 1 := by
    refine tendsto_nhds_unique (((hd_tend 0).pow 2).add ((hd_tend 1).pow 2) |>.add
      ((hd_tend 2).pow 2)) (tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun γ ↦ ?_))
    have hsq : frobNorm (castR γ : M3R) ^ 2 = singularValues (castR γ) 0 ^ 2 +
        singularValues (castR γ) 1 ^ 2 + singularValues (castR γ) 2 ^ 2 := by
      rw [frobNorm_eq_sqrt_sum_sq_singularValues, Real.sq_sqrt]; positivity
    dsimp only [d]; rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, ← hsq,
      div_self (pow_ne_zero 2 (frobNorm_pos _).ne')]
  have hd0_pos : 0 < d_inf 0 := by
    by_contra hle; push Not at hle
    have h0 := le_antisymm hle (hd_nonneg 0)
    have h1 := le_antisymm (h0 ▸ hd_mono (by decide)) (hd_nonneg 1)
    have h2 := le_antisymm (h1 ▸ hd_mono (by decide)) (hd_nonneg 2)
    rw [h0, h1, h2] at hd_sum_sq; norm_num at hd_sum_sq
  have hnorm_lim : normalizedMatrixExt ω =
      ((a_inf.1 : M3R) * Matrix.diagonal d_inf * (b_inf.1 : M3R)) := by
    have hcoeSO : Continuous (fun k : specialOrthogonalSubgroup ↦ (k.1 : M3R)) :=
      (continuous_subtype_val : Continuous (fun g : SL3R ↦ (g : M3R))).comp continuous_subtype_val
    have haM : Filter.Tendsto (fun γ ↦ ((a γ).1 : M3R)) ω.1 (𝓝 (a_inf.1 : M3R)) :=
      hcoeSO.continuousAt.tendsto.comp ha_tend
    have hbM : Filter.Tendsto (fun γ ↦ ((b γ).1 : M3R)) ω.1 (𝓝 (b_inf.1 : M3R)) :=
      hcoeSO.continuousAt.tendsto.comp hb_tend
    have hdM : Filter.Tendsto (fun γ ↦ Matrix.diagonal (fun i ↦ (d γ i).1)) ω.1
        (𝓝 (Matrix.diagonal d_inf)) := ((continuous_pi fun i ↦ continuous_subtype_val.comp
      (continuous_pi_iff.mp continuous_id i)).matrix_diagonal).continuousAt.tendsto.comp hd_sub
    refine tendsto_nhds_unique (tendsto_normalizedMatrix_at_boundary ω)
      (((haM.mul hdM).mul hbM).congr fun γ ↦ ?_)
    rw [show Matrix.diagonal (fun i ↦ (d γ i).1) =
        (frobNorm (castR γ : M3R))⁻¹ • Matrix.diagonal (singularValues (castR γ)) by
      ext i j; simp [d, Matrix.diagonal_apply, div_eq_inv_mul],
      Matrix.mul_smul, Matrix.smul_mul, ← hsvd γ, normalizedMatrix_def]
  have hrank_iff : (normalizedMatrixExt ω).rank = 1 ↔ d_inf 1 = 0 := by
    rw [hnorm_lim,
      Matrix.rank_mul_eq_left_of_det_ne_zero _ _ (by rw [b_inf.1.2]; exact one_ne_zero),
      Matrix.rank_mul_eq_right_of_det_ne_zero _ _ (by rw [a_inf.1.2]; exact one_ne_zero),
      Matrix.rank_diagonal]
    refine ⟨fun hcard ↦ by by_contra h1; exact absurd hcard (ne_of_gt <|
        Fintype.one_lt_card_iff.mpr ⟨⟨0, hd0_pos.ne'⟩, ⟨1, h1⟩, fun h ↦ by cases h⟩), fun h1 ↦ ?_⟩
    have h2 : d_inf 2 = 0 := le_antisymm (h1 ▸ hd_mono (by decide)) (hd_nonneg 2)
    rw [Fintype.card_eq_one_iff]; refine ⟨⟨0, hd0_pos.ne'⟩, fun ⟨i, hi⟩ ↦ Subtype.ext ?_⟩
    fin_cases i <;> first | rfl | exact absurd h1 hi | exact absurd h2 hi
  rw [hrank_iff]; refine ⟨fun htop ↦ by_contra fun h1 ↦ ?_, fun h1 ↦ ?_⟩
  · have hratio :
        Filter.Tendsto (fun γ ↦ singularRatio12 (castR γ)) ω.1 (𝓝 (d_inf 0 / d_inf 1)) :=
      (((hd_tend 0).div (hd_tend 1) (lt_of_le_of_ne (hd_nonneg 1) (Ne.symm h1)).ne').congr
        fun γ ↦ div_div_div_cancel_right₀ (frobNorm_pos (castR γ)).ne' _ _)
    exact ENNReal.top_ne_ofReal (htop ▸ tendsto_nhds_unique
      (tendsto_singularRatio12_at_boundary ω) (ENNReal.tendsto_ofReal hratio))
  · refine ultrafilter_extend_eq_iff.mpr (ENNReal.tendsto_nhds_top fun N ↦ ?_)
    have hev0 := (hd_tend 0).eventually (Ioi_mem_nhds (half_lt_self hd0_pos))
    have hlim1 : Filter.Tendsto (fun γ ↦ ((N + 1 : ℕ) : ℝ) * (d γ 1).1) ω.1 (𝓝 0) := by
      simpa [h1] using (tendsto_const_nhds (x := ((N + 1 : ℕ) : ℝ))).mul (hd_tend 1)
    filter_upwards [hev0, hlim1.eventually (Iio_mem_nhds (half_pos hd0_pos))] with γ hγ0 hγ1
    have hd1_pos : 0 < (d γ 1).1 := div_pos (singularValues_pos _ 1) (frobNorm_pos _)
    have hgt : (N : ℝ) < singularRatio12 (castR γ) := by
      change (N : ℝ) < singularValues (castR γ) 0 / singularValues (castR γ) 1
      rw [← div_div_div_cancel_right₀ (frobNorm_pos (castR γ)).ne' _ _, lt_div_iff₀ hd1_pos]
      have hN : (N : ℝ) < ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self N
      nlinarith
    exact (ENNReal.ofReal_natCast N).symm ▸
      (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (Nat.cast_nonneg N) hgt)).mpr hgt

/-- Characterization of `singularRatio23Ext ω = ⊤`: `s₁ / s₂ → ∞` iff
`(normalizedInvTransposeExt ω).rank = 1`. -/
theorem singularRatio23Ext_eq_top_iff_rank_eq_one
    (ω : Ultrafilter.Boundary (SpecialLinearGroup (Fin 3) ℤ)) :
    singularRatio23Ext ω = ⊤ ↔ (normalizedInvTransposeExt ω).rank = 1 :=
  singularRatio12Ext_eq_top_iff_rank_eq_one (invTransposeBoundary ω)

/-- Nilpotent rank lemma: every nonzero `3 × 3` matrix `A` with `A * A = 0` has rank `1`. -/
theorem rank_eq_one_of_sq_eq_zero {A : Matrix (Fin 3) (Fin 3) ℝ} (hne : A ≠ 0) (hsq : A * A = 0) :
    A.rank = 1 := by
  have hle2 := Matrix.rank_add_rank_le_card_of_mul_eq_zero hsq; rw [Fintype.card_fin] at hle2
  have hpos : 0 < A.rank := by
    by_contra hz; have hr0 : A.rank = 0 := by omega
    rw [Matrix.rank_eq_finrank_span_cols, Submodule.finrank_eq_zero] at hr0
    apply hne; ext i j
    have hcol : A.col j ∈ (⊥ : Submodule ℝ (Fin 3 → ℝ)) := hr0 ▸ Submodule.subset_span ⟨j, rfl⟩
    exact congrFun ((Submodule.mem_bot ℝ).mp hcol) i
  omega

end SingularValuesAndRank

/-! ### 4. The BIP boundary piece and continuous equivariant flag map -/

section FlagBoundaryMap

/-- The closed `(SL(3, ℤ) × SL(3, ℤ))`-invariant flag boundary piece `∂₀ SL(3, ℤ)` where both
singular-value ratios diverge to `⊤`. -/
def flagBoundaryPiece : Set (Ultrafilter.Boundary (SpecialLinearGroup (Fin 3) ℤ)) :=
  {ω | singularRatio12Ext ω = ⊤ ∧ singularRatio23Ext ω = ⊤}

/-- Definitional unfolding of `flagBoundaryPiece`. -/
theorem flagBoundaryPiece_def : flagBoundaryPiece =
    {ω : Ultrafilter.Boundary (SpecialLinearGroup (Fin 3) ℤ) |
      singularRatio12Ext ω = ⊤ ∧ singularRatio23Ext ω = ⊤} := (rfl)

/-- Membership characterization for `flagBoundaryPiece`. -/
@[simp, grind =] theorem mem_flagBoundaryPiece_iff
    {ω : Ultrafilter.Boundary (SpecialLinearGroup (Fin 3) ℤ)} :
    ω ∈ flagBoundaryPiece ↔ singularRatio12Ext ω = ⊤ ∧ singularRatio23Ext ω = ⊤ := Iff.rfl

/-- `flagBoundaryPiece` is a closed subset of `Ultrafilter.Boundary (SL(3, ℤ))`. -/
theorem isClosed_flagBoundaryPiece : IsClosed flagBoundaryPiece :=
  (isClosed_eq singularRatio12Ext.continuous continuous_const).inter
    (isClosed_eq singularRatio23Ext.continuous continuous_const)

instance instCompactSpaceFlagBoundaryPiece : CompactSpace ↥flagBoundaryPiece :=
  isCompact_iff_compactSpace.mp isClosed_flagBoundaryPiece.isCompact

/-- Two-sided invariance of `flagBoundaryPiece` under `SL(3, ℤ) × SL(3, ℤ)`. -/
theorem twoSided_mem_flagBoundaryPiece
    (p : SpecialLinearGroup (Fin 3) ℤ × SpecialLinearGroup (Fin 3) ℤ)
    {ω : Ultrafilter.Boundary (SpecialLinearGroup (Fin 3) ℤ)} (hω : ω ∈ flagBoundaryPiece) :
    twoSidedBoundarySMul p ω ∈ flagBoundaryPiece := by
  rw [mem_flagBoundaryPiece_iff] at hω ⊢
  obtain ⟨c₁, hc₁, hmat1⟩ := normalizedMatrixExt_twoSidedBoundarySMul p.1 p.2 ω
  obtain ⟨c₂, hc₂, hmat2⟩ := normalizedInvTransposeExt_twoSidedBoundarySMul p.1 p.2 ω
  refine ⟨(singularRatio12Ext_eq_top_iff_rank_eq_one _).mpr ?_,
    (singularRatio23Ext_eq_top_iff_rank_eq_one _).mpr ?_⟩
  · rw [hmat1, Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hc₁.ne'),
      Matrix.rank_mul_eq_left_of_det_ne_zero _ _ (by rw [(castR p.2⁻¹).2]; exact one_ne_zero),
      Matrix.rank_mul_eq_right_of_det_ne_zero _ _ (by rw [(castR p.1).2]; exact one_ne_zero),
      (singularRatio12Ext_eq_top_iff_rank_eq_one ω).mp hω.1]
  · rw [hmat2, Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hc₂.ne'),
      Matrix.rank_mul_eq_left_of_det_ne_zero _ _
        (by rw [Matrix.det_transpose, (castR p.2).2]; exact one_ne_zero),
      Matrix.rank_mul_eq_right_of_det_ne_zero _ _
        (by rw [(invTranspose (castR p.1)).2]; exact one_ne_zero),
      (singularRatio23Ext_eq_top_iff_rank_eq_one ω).mp hω.2]

/-- Restricted two-sided scalar action of `SL(3, ℤ) × SL(3, ℤ)` on `flagBoundaryPiece`. -/
def twoSidedFlagBoundarySMul (p : SpecialLinearGroup (Fin 3) ℤ × SpecialLinearGroup (Fin 3) ℤ)
    (ω : ↥flagBoundaryPiece) : ↥flagBoundaryPiece :=
  ⟨twoSidedBoundarySMul p ω.1, twoSided_mem_flagBoundaryPiece p ω.2⟩

/-- Coercion compatibility for `twoSidedFlagBoundarySMul`. -/
@[simp, grind =] theorem coe_twoSidedFlagBoundarySMul
    (p : SpecialLinearGroup (Fin 3) ℤ × SpecialLinearGroup (Fin 3) ℤ)
    (ω : ↥flagBoundaryPiece) :
    (twoSidedFlagBoundarySMul p ω : Ultrafilter.Boundary (SpecialLinearGroup (Fin 3) ℤ)) =
      twoSidedBoundarySMul p ω.1 := (rfl)

/-- Restricted `MulAction` of `SL(3, ℤ) × SL(3, ℤ)` on `flagBoundaryPiece`. -/
@[instance_reducible]
def twoSidedFlagBoundaryMulAction :
    MulAction (SpecialLinearGroup (Fin 3) ℤ × SpecialLinearGroup (Fin 3) ℤ) ↥flagBoundaryPiece where
  smul := twoSidedFlagBoundarySMul
  one_smul ω := Subtype.ext <| (twoSidedBoundaryMulAction_smul 1 ω.1).symm.trans
    ((twoSidedBoundaryMulAction SL3Z).one_smul ω.1)
  mul_smul p q ω := Subtype.ext <| by
    have h := (twoSidedBoundaryMulAction SL3Z).mul_smul p q ω.1
    change (let _ := twoSidedBoundaryMulAction SL3Z; (p * q) • ω.1) =
        (let _ := twoSidedBoundaryMulAction SL3Z;
          p • (let _ := twoSidedBoundaryMulAction SL3Z; q • ω.1)) at h
    rwa [twoSidedBoundaryMulAction_smul, twoSidedBoundaryMulAction_smul,
      twoSidedBoundaryMulAction_smul] at h

/-- Scalar evaluation of `twoSidedFlagBoundaryMulAction`. -/
@[simp, grind =] theorem twoSidedFlagBoundaryMulAction_smul
    (p : SpecialLinearGroup (Fin 3) ℤ × SpecialLinearGroup (Fin 3) ℤ)
    (ω : ↥flagBoundaryPiece) :
    (let _ := twoSidedFlagBoundaryMulAction; p • ω) = twoSidedFlagBoundarySMul p ω := (rfl)

/-- Continuity of `twoSidedFlagBoundarySMul p` on `flagBoundaryPiece`. -/
@[continuity, fun_prop] theorem continuous_twoSidedFlagBoundarySMul
    (p : SpecialLinearGroup (Fin 3) ℤ × SpecialLinearGroup (Fin 3) ℤ) :
    Continuous (twoSidedFlagBoundarySMul p) :=
  ((continuous_twoSidedBoundarySMul p).comp continuous_subtype_val).subtype_mk _

/-- Continuous constant scalar multiplication for `twoSidedFlagBoundaryMulAction`. -/
theorem twoSidedFlagBoundaryContinuousConstSMul : @ContinuousConstSMul
      (SpecialLinearGroup (Fin 3) ℤ × SpecialLinearGroup (Fin 3) ℤ)
      ↥flagBoundaryPiece _ twoSidedFlagBoundaryMulAction.toSMul :=
  let _ : SMul (SL3Z × SL3Z) ↥flagBoundaryPiece := twoSidedFlagBoundaryMulAction.toSMul
  ⟨fun p ↦ (continuous_twoSidedFlagBoundarySMul p).congr fun ω ↦
    (twoSidedFlagBoundaryMulAction_smul p ω).symm⟩

private def vecNorm (v : Fin 3 → ℝ) : ℝ := Real.sqrt (v ⬝ᵥ v)

private lemma vecNorm_pos_of_ne_zero {v : Fin 3 → ℝ} (hv : v ≠ 0) : 0 < vecNorm v :=
  Real.sqrt_pos.mpr (dotProduct_self_pos_of_ne_zero hv)

private def unitVec (v : Fin 3 → ℝ) : Fin 3 → ℝ := (vecNorm v)⁻¹ • v

private lemma unitVec_dot_unitVec {v : Fin 3 → ℝ} (hv : v ≠ 0) : unitVec v ⬝ᵥ unitVec v = 1 := by
  have hpos := dotProduct_self_pos_of_ne_zero hv
  rw [unitVec, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq,
    inv_pow, vecNorm, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

private lemma unitVec_smul_unit {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1) {α : ℝ} (hα : α ≠ 0) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ unitVec (α • u) = ε • u := by
  have hnorm : vecNorm (α • u) = |α| := by
    rw [vecNorm, smul_dotProduct, dotProduct_smul, hu, smul_eq_mul, smul_eq_mul, mul_one, ← sq,
      Real.sqrt_sq_eq_abs]
  rcases lt_or_gt_of_ne hα with h | h
  · exact ⟨-1, Or.inr rfl, by
      rw [unitVec, hnorm, abs_of_neg h, smul_smul]; congr 1; field_simp [h.ne]⟩
  · exact ⟨1, Or.inl rfl, by
      rw [unitVec, hnorm, abs_of_pos h, smul_smul]; congr 1; field_simp [h.ne']⟩

private def colMat (u₀ u₁ u₂ : Fin 3 → ℝ) : M3R := Matrix.of fun i j ↦ ![u₀, u₁, u₂] j i

private noncomputable def frameOfCols {A B : M3R} {j k : Fin 3} (hA : A.col j ≠ 0)
    (hB : B.col k ≠ 0) (hperp : Bᵀ * A = 0) : specialOrthogonalSubgroup := by
  let u₁ := unitVec (A.col j); let u₃ := unitVec (B.col k); let u₂ := u₃ ⨯₃ u₁
  have h11 : u₁ ⬝ᵥ u₁ = 1 := unitVec_dot_unitVec hA
  have h33 : u₃ ⬝ᵥ u₃ = 1 := unitVec_dot_unitVec hB
  have h31 : u₃ ⬝ᵥ u₁ = 0 := by
    have hBA : B.col k ⬝ᵥ A.col j = 0 := by
      simpa [Matrix.mul_apply, Matrix.col, dotProduct] using congrFun (congrFun hperp k) j
    change unitVec (B.col k) ⬝ᵥ unitVec (A.col j) = 0
    rw [unitVec, unitVec, smul_dotProduct, dotProduct_smul, hBA, smul_zero, smul_zero]
  have h22 : u₂ ⬝ᵥ u₂ = 1 := by
    rw [cross_dot_cross, h33, h11, h31, dotProduct_comm u₁ u₃, h31]; ring
  have h21 : u₂ ⬝ᵥ u₁ = 0 := (dotProduct_comm _ _).trans (dot_cross_self u₃ u₁)
  have h32 : u₃ ⬝ᵥ u₂ = 0 := dot_self_cross u₃ u₁
  have hdet : (colMat u₁ u₂ u₃).det = 1 := by
    rw [← Matrix.det_transpose, show (colMat u₁ u₂ u₃)ᵀ = Matrix.of ![u₁, u₂, u₃] from rfl]
    change Matrix.det ![u₁, u₃ ⨯₃ u₁, u₃] = 1
    rw [← triple_product_eq_det, triple_product_permutation, h22]
  refine ⟨⟨colMat u₁ u₂ u₃, hdet⟩, mem_specialOrthogonalSubgroup_iff.mpr ?_⟩
  ext i l; rw [show ((colMat u₁ u₂ u₃)ᵀ * colMat u₁ u₂ u₃) i l =
    (![u₁, u₂, u₃] i) ⬝ᵥ (![u₁, u₂, u₃] l) by simp [Matrix.mul_apply, colMat, dotProduct]]
  fin_cases i <;> fin_cases l <;>
    simp [h11, h22, h33, h31, h21, h32, dotProduct_comm u₁ u₃,
      dotProduct_comm u₂ u₃, dotProduct_comm u₁ u₂]

private lemma exists_smul_eq_mulVec_of_rank_eq_one {A : M3R} (hA : A.rank = 1)
    {j : Fin 3} (hj : A.col j ≠ 0) (v : Fin 3 → ℝ) :
    ∃ α : ℝ, A *ᵥ v = α • unitVec (A.col j) := by
  have hu_ne : unitVec (A.col j) ≠ 0 := fun h0 ↦ by
    have hdot := unitVec_dot_unitVec hj; rw [h0, zero_dotProduct] at hdot; norm_num at hdot
  have hspan : Submodule.span ℝ {unitVec (A.col j)} = Submodule.span ℝ (Set.range A.col) :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        (by rw [unitVec]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))))
      (by rw [finrank_span_singleton hu_ne, ← Matrix.rank_eq_finrank_span_cols, hA])
  have hmulVec : A *ᵥ v = ∑ k : Fin 3, v k • A.col k := by
    ext i; simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.col_apply]; exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hmem : A *ᵥ v ∈ Submodule.span ℝ {unitVec (A.col j)} := by
    rw [hmulVec, hspan]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp hmem; exact ⟨α, hα.symm⟩

private lemma frameOfCols_quotient_eq {A B : M3R} (hAr : A.rank = 1) (hBr : B.rank = 1)
    (hperp : Bᵀ * A = 0) {j j' k k' : Fin 3} (hj : A.col j ≠ 0) (hj' : A.col j' ≠ 0)
    (hk : B.col k ≠ 0) (hk' : B.col k' ≠ 0) :
    QuotientGroup.mk (s := borelSubgroup) (frameOfCols hj hk hperp).1 =
      QuotientGroup.mk (s := borelSubgroup) (frameOfCols hj' hk' hperp).1 := by
  rw [QuotientGroup.eq]
  let K := frameOfCols hj hk hperp; let K' := frameOfCols hj' hk' hperp
  obtain ⟨α, hα⟩ := exists_smul_eq_mulVec_of_rank_eq_one hAr hj (Pi.single j' 1)
  have hα' : A.col j' = α • unitVec (A.col j) := by rw [← Matrix.mulVec_single_one, hα]
  obtain ⟨ε₁, _, hu₁⟩ := unitVec_smul_unit (unitVec_dot_unitVec hj)
    fun (h0 : α = 0) ↦ hj' (by rw [hα', h0, zero_smul])
  obtain ⟨β, hβ⟩ := exists_smul_eq_mulVec_of_rank_eq_one hBr hk (Pi.single k' 1)
  have hβ' : B.col k' = β • unitVec (B.col k) := by rw [← Matrix.mulVec_single_one, hβ]
  obtain ⟨ε₃, _, hu₃⟩ := unitVec_smul_unit (unitVec_dot_unitVec hk)
    fun (h0 : β = 0) ↦ hk' (by rw [hβ', h0, zero_smul])
  have hu₁' : unitVec (A.col j') = ε₁ • unitVec (A.col j) := hα' ▸ hu₁
  have hu₃' : unitVec (B.col k') = ε₃ • unitVec (B.col k) := hβ' ▸ hu₃
  have hu₂' : unitVec (B.col k') ⨯₃ unitVec (A.col j') =
      (ε₁ * ε₃) • (unitVec (B.col k) ⨯₃ unitVec (A.col j)) := by
    rw [hu₃', hu₁']; ext i; fin_cases i <;> simp [cross_apply] <;> ring
  have hK'eq : (K'.1 : M3R) = (K.1 : M3R) * Matrix.diagonal ![ε₁, ε₁ * ε₃, ε₃] := by
    ext i l; rw [Matrix.mul_diagonal]
    change colMat (unitVec (A.col j')) (unitVec (B.col k') ⨯₃ unitVec (A.col j'))
        (unitVec (B.col k')) i l = colMat (unitVec (A.col j))
        (unitVec (B.col k) ⨯₃ unitVec (A.col j)) (unitVec (B.col k)) i l * ![ε₁, ε₁ * ε₃, ε₃] l
    fin_cases l
    · simp [colMat, congrFun hu₁' i, mul_comm]
    · simp [colMat, congrFun hu₂' i, mul_comm]
    · simp [colMat, congrFun hu₃' i, mul_comm]
  rw [mem_borelSubgroup_iff]; intro r c hrc
  rw [coe_mul, hK'eq, ← Matrix.mul_assoc, ← coe_mul, inv_mul_cancel, coe_one, one_mul]
  exact Matrix.diagonal_apply_ne _ (ne_of_gt hrc)

private lemma exists_col_ne_zero {A : M3R} (hA : A ≠ 0) : ∃ j : Fin 3, A.col j ≠ 0 := by
  by_contra h; push Not at h; exact hA (by ext i j; exact congrFun (h j) i)

private lemma isOpen_col_ne_zero (f : C(Ultrafilter.Boundary SL3Z, M3R)) (j : Fin 3) :
    IsOpen {ω : ↥flagBoundaryPiece | (f ω.1).col j ≠ 0} := by
  rw [show {ω : ↥flagBoundaryPiece | (f ω.1).col j ≠ 0} =
      ⋃ i : Fin 3, {ω : ↥flagBoundaryPiece | f ω.1 i j ≠ 0} by
    ext ω; simp only [Set.mem_ofPred, Set.mem_iUnion, ne_eq]
    exact ⟨fun hc ↦ by by_contra h; push Not at h; exact hc (funext h),
      fun ⟨i, hi⟩ h0 ↦ hi (congrFun h0 i)⟩]
  exact isOpen_iUnion fun i ↦ isOpen_compl_singleton.preimage
    ((continuous_id.matrix_elem i j).comp (f.continuous.comp continuous_subtype_val))

private lemma continuous_unitCol {f : C(Ultrafilter.Boundary SL3Z, M3R)}
    {S : Set ↥flagBoundaryPiece} (j : Fin 3) (hS : ∀ ω : ↥S, (f ω.1.1).col j ≠ 0) :
    Continuous (fun ω : ↥S ↦ unitVec ((f ω.1.1).col j)) := by
  have hc : Continuous (fun ω : ↥S ↦ (f ω.1.1).col j) := continuous_pi fun i ↦
    (continuous_id.matrix_elem i j).comp
      (f.continuous.comp (continuous_subtype_val.comp continuous_subtype_val))
  exact ((Real.continuous_sqrt.comp (hc.dotProduct hc)).inv₀
    fun ω ↦ (vecNorm_pos_of_ne_zero (hS ω)).ne').smul hc

private def flagBoundaryFun (ω : ↥flagBoundaryPiece) : BorelFlagManifold :=
  let hj := (exists_col_ne_zero (normalizedMatrixExt_ne_zero ω.1)).choose_spec
  let hk := (exists_col_ne_zero (normalizedInvTransposeExt_ne_zero ω.1)).choose_spec
  borelFlagManifoldHomeomorph.symm (QuotientGroup.mk (s := borelSubgroup)
    (frameOfCols hj hk (normalizedInvTransposeExt_transpose_mul_normalizedMatrixExt ω.1)).1)

/-- The continuous `(SL(3, ℤ) × SL(3, ℤ))`-equivariant map
`flagBoundaryPiece → BorelFlagManifold`. -/
def flagBoundaryMap : C(↥flagBoundaryPiece, BorelFlagManifold) where
  toFun := flagBoundaryFun
  continuous_toFun := by
    rw [continuous_iff_continuousAt]; intro ω₀
    let U (j k : Fin 3) : Set ↥flagBoundaryPiece :=
      {ω | (normalizedMatrixExt ω.1).col j ≠ 0 ∧ (normalizedInvTransposeExt ω.1).col k ≠ 0}
    obtain ⟨j₀, hj₀⟩ := exists_col_ne_zero (normalizedMatrixExt_ne_zero ω₀.1)
    obtain ⟨k₀, hk₀⟩ := exists_col_ne_zero (normalizedInvTransposeExt_ne_zero ω₀.1)
    have hu1 := continuous_unitCol (S := U j₀ k₀) j₀ fun ω ↦ ω.2.1
    have hu3 := continuous_unitCol (S := U j₀ k₀) k₀ fun ω ↦ ω.2.2
    have hu2 : Continuous (fun ω : ↥(U j₀ k₀) ↦
        unitVec ((normalizedInvTransposeExt ω.1.1).col k₀) ⨯₃
          unitVec ((normalizedMatrixExt ω.1.1).col j₀)) :=
      continuous_pi fun i ↦ by fin_cases i <;> simp only [cross_apply] <;> fun_prop
    have hKmap : Continuous (fun ω : ↥(U j₀ k₀) ↦ (frameOfCols ω.2.1 ω.2.2
        (normalizedInvTransposeExt_transpose_mul_normalizedMatrixExt ω.1.1)).1) :=
      Continuous.subtype_mk (continuous_matrix fun i l ↦ by
        fin_cases l <;> dsimp [colMat]
        · exact (continuous_pi_iff.mp hu1) i
        · exact (continuous_pi_iff.mp hu2) i
        · exact (continuous_pi_iff.mp hu3) i) _
    have hcont : ContinuousOn flagBoundaryFun (U j₀ k₀) := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine (borelFlagManifoldHomeomorph.symm.continuous.comp
        (QuotientGroup.continuous_mk.comp hKmap)).congr fun ω ↦ ?_
      have hmem := mem_flagBoundaryPiece_iff.mp ω.1.2
      exact congrArg borelFlagManifoldHomeomorph.symm (frameOfCols_quotient_eq
        ((singularRatio12Ext_eq_top_iff_rank_eq_one ω.1.1).mp hmem.1)
        ((singularRatio23Ext_eq_top_iff_rank_eq_one ω.1.1).mp hmem.2)
        (normalizedInvTransposeExt_transpose_mul_normalizedMatrixExt ω.1.1) ω.2.1 _ ω.2.2 _)
    exact hcont.continuousAt (((isOpen_col_ne_zero normalizedMatrixExt j₀).inter
      (isOpen_col_ne_zero normalizedInvTransposeExt k₀)).mem_nhds ⟨hj₀, hk₀⟩)

private lemma flagBoundaryMap_eq_frameOfCols (ω : ↥flagBoundaryPiece) {j k : Fin 3}
    (hj : (normalizedMatrixExt ω.1).col j ≠ 0)
    (hk : (normalizedInvTransposeExt ω.1).col k ≠ 0) :
    flagBoundaryMap ω = borelFlagManifoldHomeomorph.symm (QuotientGroup.mk (s := borelSubgroup)
      (frameOfCols hj hk (normalizedInvTransposeExt_transpose_mul_normalizedMatrixExt ω.1)).1) :=
  let hmem := mem_flagBoundaryPiece_iff.mp ω.2
  congrArg borelFlagManifoldHomeomorph.symm (frameOfCols_quotient_eq
    ((singularRatio12Ext_eq_top_iff_rank_eq_one ω.1).mp hmem.1)
    ((singularRatio23Ext_eq_top_iff_rank_eq_one ω.1).mp hmem.2)
    (normalizedInvTransposeExt_transpose_mul_normalizedMatrixExt ω.1) _ hj _ hk)

/-- Explicit column-frame evaluation of `flagBoundaryMap` for any nonzero columns `j, k`. -/
theorem flagBoundaryMap_eq_of_col_ne_zero (ω : ↥flagBoundaryPiece) {j k : Fin 3}
    (hj : (normalizedMatrixExt ω.1).col j ≠ 0)
    (hk : (normalizedInvTransposeExt ω.1).col k ≠ 0) :
    ∃ K : specialOrthogonalSubgroup,
      flagBoundaryMap ω = borelFlagManifoldHomeomorph.symm (QuotientGroup.mk K.1) ∧
      (∀ i, (K.1 : Matrix (Fin 3) (Fin 3) ℝ) i 0 =
        ((Real.sqrt ((normalizedMatrixExt ω.1).col j ⬝ᵥ (normalizedMatrixExt ω.1).col j))⁻¹ *
          (normalizedMatrixExt ω.1) i j)) ∧
      (∀ i, (K.1 : Matrix (Fin 3) (Fin 3) ℝ) i 2 =
        ((Real.sqrt ((normalizedInvTransposeExt ω.1).col k ⬝ᵥ
          (normalizedInvTransposeExt ω.1).col k))⁻¹ *
          (normalizedInvTransposeExt ω.1) i k)) :=
  ⟨frameOfCols hj hk (normalizedInvTransposeExt_transpose_mul_normalizedMatrixExt ω.1),
    flagBoundaryMap_eq_frameOfCols ω hj hk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Characterization of `flagBoundaryMap ω` as a coset of `K ∈ SO(3, ℝ)` aligning column `0`
with the column space of `normalizedMatrixExt ω` and column `2` with the column space of
`normalizedInvTransposeExt ω`. -/
theorem exists_specialOrthogonal_flagBoundaryMap (ω : ↥flagBoundaryPiece) :
    ∃ K : specialOrthogonalSubgroup,
      flagBoundaryMap ω = borelFlagManifoldHomeomorph.symm (QuotientGroup.mk K.1) ∧
      (∀ v : Fin 3 → ℝ, (normalizedMatrixExt ω.1) *ᵥ v ∈
        Submodule.span ℝ {fun i ↦ (K.1 : Matrix (Fin 3) (Fin 3) ℝ) i 0}) ∧
      (∀ v : Fin 3 → ℝ, (normalizedInvTransposeExt ω.1) *ᵥ v ∈
        Submodule.span ℝ {fun i ↦ (K.1 : Matrix (Fin 3) (Fin 3) ℝ) i 2}) := by
  obtain ⟨j, hj⟩ := exists_col_ne_zero (normalizedMatrixExt_ne_zero ω.1)
  obtain ⟨k, hk⟩ := exists_col_ne_zero (normalizedInvTransposeExt_ne_zero ω.1)
  let K := frameOfCols hj hk (normalizedInvTransposeExt_transpose_mul_normalizedMatrixExt ω.1)
  have hmem := mem_flagBoundaryPiece_iff.mp ω.2
  refine ⟨K, flagBoundaryMap_eq_frameOfCols ω hj hk, fun v ↦ ?_, fun v ↦ ?_⟩
  · obtain ⟨α, hα⟩ := exists_smul_eq_mulVec_of_rank_eq_one
      ((singularRatio12Ext_eq_top_iff_rank_eq_one ω.1).mp hmem.1) hj v
    rw [show (fun i ↦ (K.1 : M3R) i 0) = unitVec ((normalizedMatrixExt ω.1).col j) from rfl, hα]
    exact Submodule.smul_mem _ α (Submodule.subset_span rfl)
  · obtain ⟨β, hβ⟩ := exists_smul_eq_mulVec_of_rank_eq_one
      ((singularRatio23Ext_eq_top_iff_rank_eq_one ω.1).mp hmem.2) hk v
    rw [show (fun i ↦ (K.1 : M3R) i 2) = unitVec ((normalizedInvTransposeExt ω.1).col k) from rfl,
      hβ]
    exact Submodule.smul_mem _ β (Submodule.subset_span rfl)

/-- **Full `(SL(3, ℤ) × SL(3, ℤ))`-equivariance of `flagBoundaryMap`**: the left `SL(3, ℤ)`
factor acts on `BorelFlagManifold` while the right `SL(3, ℤ)` factor acts trivially. -/
theorem flagBoundaryMap_twoSidedSMul (g₁ g₂ : SpecialLinearGroup (Fin 3) ℤ)
    (ω : ↥flagBoundaryPiece) :
    flagBoundaryMap (twoSidedFlagBoundarySMul (g₁, g₂) ω) = g₁ • flagBoundaryMap ω := by
  let ω' := twoSidedFlagBoundarySMul (g₁, g₂) ω
  let A := normalizedMatrixExt ω.1; let B := normalizedInvTransposeExt ω.1
  let A' := normalizedMatrixExt ω'.1; let B' := normalizedInvTransposeExt ω'.1
  obtain ⟨j, hj⟩ := exists_col_ne_zero (normalizedMatrixExt_ne_zero ω.1)
  obtain ⟨k, hk⟩ := exists_col_ne_zero (normalizedInvTransposeExt_ne_zero ω.1)
  obtain ⟨j', hj'⟩ := exists_col_ne_zero (normalizedMatrixExt_ne_zero ω'.1)
  obtain ⟨k', hk'⟩ := exists_col_ne_zero (normalizedInvTransposeExt_ne_zero ω'.1)
  let K := frameOfCols hj hk (normalizedInvTransposeExt_transpose_mul_normalizedMatrixExt ω.1)
  let K' := frameOfCols hj' hk' (normalizedInvTransposeExt_transpose_mul_normalizedMatrixExt ω'.1)
  have hmem := mem_flagBoundaryPiece_iff.mp ω.2
  change flagBoundaryMap ω' = g₁ • flagBoundaryMap ω
  rw [flagBoundaryMap_eq_frameOfCols ω' hj' hk', flagBoundaryMap_eq_frameOfCols ω hj hk,
    int_smul_borelFlagManifold_eq_map_smul, ← borelFlagManifoldHomeomorph_symm_smul_real]
  congr 1; change QuotientGroup.mk (s := borelSubgroup) K'.1 =
    QuotientGroup.mk (s := borelSubgroup) (castR g₁ * K.1)
  rw [eq_comm, QuotientGroup.eq]
  let H₁ := castR g₁; let H₂ := castR g₂
  let u₁ := unitVec (A.col j); let u₃ := unitVec (B.col k); let u₂ := u₃ ⨯₃ u₁
  let u₁' := unitVec (A'.col j'); let u₃' := unitVec (B'.col k'); let u₂' := u₃' ⨯₃ u₁'
  have hKorth := mem_specialOrthogonalSubgroup_iff.mp K.2
  have hdot (p q : Fin 3) : (K.1 : M3R).col p ⬝ᵥ (K.1 : M3R).col q = if p = q then 1 else 0 := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.col_apply, dotProduct,
      Matrix.one_apply] using congrFun (congrFun hKorth p) q
  obtain ⟨c₁, _, hmat1⟩ := normalizedMatrixExt_twoSidedBoundarySMul g₁ g₂ ω.1
  obtain ⟨c₂, _, hmat2⟩ := normalizedInvTransposeExt_twoSidedBoundarySMul g₁ g₂ ω.1
  obtain ⟨α, hα⟩ := exists_smul_eq_mulVec_of_rank_eq_one
    ((singularRatio12Ext_eq_top_iff_rank_eq_one ω.1).mp hmem.1) hj
    (((H₂⁻¹ : SL3R) : M3R) *ᵥ Pi.single j' 1)
  have hcol1_rel : ((H₁⁻¹ : SL3R) : M3R) *ᵥ u₁' = ((vecNorm (A'.col j'))⁻¹ * (c₁ * α)) • u₁ := by
    have hA'c : A'.col j' = (c₁ * α) • ((H₁ : M3R) *ᵥ u₁) := by
      have hA'eq : A' = c₁ • ((H₁ : M3R) * A * ((H₂⁻¹ : SL3R) : M3R)) := by
        simpa [A', ω', A, H₁, H₂, castR, map_inv] using hmat1
      rw [← Matrix.mulVec_single_one A' j', hA'eq, Matrix.smul_mulVec, Matrix.mul_assoc,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hα, Matrix.mulVec_smul, smul_smul]
    rw [show u₁' = (vecNorm (A'.col j'))⁻¹ • A'.col j' from rfl, hA'c, smul_smul,
      Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← coe_mul, inv_mul_cancel, coe_one,
      Matrix.one_mulVec]
  obtain ⟨β, hβ⟩ := exists_smul_eq_mulVec_of_rank_eq_one
    ((singularRatio23Ext_eq_top_iff_rank_eq_one ω.1).mp hmem.2) hk ((H₂ : M3R)ᵀ *ᵥ Pi.single k' 1)
  have hu3_rel : (((H₁⁻¹ : SL3R) : M3R)ᵀ) *ᵥ u₃ =
      ((vecNorm (B'.col k'))⁻¹ * (c₂ * β))⁻¹ • u₃' := by
    have hB'c : B'.col k' = (c₂ * β) • (((H₁⁻¹ : SL3R) : M3R)ᵀ *ᵥ u₃) := by
      have hB'eq : B' = c₂ • ((invTranspose H₁ : M3R) * B * (H₂ : M3R)ᵀ) := by
        simpa [B', ω', B, H₁, H₂, castR] using hmat2
      rw [← Matrix.mulVec_single_one B' k', hB'eq, Matrix.smul_mulVec, Matrix.mul_assoc,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hβ, Matrix.mulVec_smul, smul_smul,
        coe_invTranspose]
    have hν_ne : (vecNorm (B'.col k'))⁻¹ * (c₂ * β) ≠ 0 :=
      mul_ne_zero (inv_ne_zero (vecNorm_pos_of_ne_zero hk').ne') fun h0 ↦
        hk' (by rw [hB'c, h0, zero_smul])
    rw [show u₃' = ((vecNorm (B'.col k'))⁻¹ * (c₂ * β)) • ((((H₁⁻¹ : SL3R) : M3R)ᵀ) *ᵥ u₃) by
      rw [show u₃' = (vecNorm (B'.col k'))⁻¹ • B'.col k' from rfl, hB'c, smul_smul],
      smul_smul, inv_mul_cancel₀ hν_ne, one_smul]
  rw [mem_borelSubgroup_iff]; intro r c hrc
  rw [coe_mul, show (H₁ * K.1)⁻¹ = K.1⁻¹ * H₁⁻¹ from by group, coe_mul,
    coe_inv_eq_transpose hKorth, show ((K.1 : M3R)ᵀ * ((H₁⁻¹ : SL3R) : M3R) * (K'.1 : M3R)) r c =
      (K.1 : M3R).col r ⬝ᵥ (((H₁⁻¹ : SL3R) : M3R) *ᵥ (K'.1 : M3R).col c) by
    rw [Matrix.mul_assoc, Matrix.mul_apply]; exact Finset.sum_congr rfl fun _ _ ↦ rfl]
  fin_cases r <;> fin_cases c <;> simp at hrc <;> dsimp
  · change u₂ ⬝ᵥ (((H₁⁻¹ : SL3R) : M3R) *ᵥ u₁') = 0
    rw [hcol1_rel, dotProduct_smul, show u₂ ⬝ᵥ u₁ = 0 from hdot 1 0, smul_zero]
  · change u₃ ⬝ᵥ (((H₁⁻¹ : SL3R) : M3R) *ᵥ u₁') = 0
    rw [hcol1_rel, dotProduct_smul, show u₃ ⬝ᵥ u₁ = 0 from hdot 2 0, smul_zero]
  · change u₃ ⬝ᵥ (((H₁⁻¹ : SL3R) : M3R) *ᵥ u₂') = 0
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hu3_rel, smul_dotProduct,
      dot_self_cross u₃' u₁', smul_zero]

private lemma normalizedMatrixExt_sq_zero_of_involution_set
    (S : Set SL3Z) (hS : ∀ g ∈ S, g * g = 1) {ω : Ultrafilter.Boundary SL3Z} (hω : S ∈ ω.1) :
    normalizedMatrixExt ω * normalizedMatrixExt ω = 0 := by
  have hinv_zero : Filter.Tendsto
      (fun γ : SL3Z ↦ ((frobNorm (castR γ : M3R))⁻¹ ^ 2) • (1 : M3R)) ω.1 (𝓝 0) := by
    have h2 : Filter.Tendsto (fun γ : SL3Z ↦ ((frobNorm (castR γ : M3R))⁻¹ ^ 2) • (1 : M3R))
        ω.1 (𝓝 ((0 : ℝ) ^ 2 • (1 : M3R))) :=
      ((tendsto_inv_atTop_zero.comp (tendsto_frobNorm_atTop_at_boundary ω)).pow 2).smul
        tendsto_const_nhds
    simpa only [zero_pow (by decide : 2 ≠ 0), zero_smul] using h2
  have hev : (fun γ ↦ normalizedMatrix (castR γ) * normalizedMatrix (castR γ)) =ᶠ[ω.1]
      (fun γ ↦ ((frobNorm (castR γ : M3R))⁻¹ ^ 2) • (1 : M3R)) := by
    filter_upwards [hω] with γ hγ
    rw [normalizedMatrix_def, smul_mul_smul_comm, ← sq, ← coe_mul, ← map_mul, hS γ hγ,
      map_one, coe_one]
  exact tendsto_nhds_unique
    ((tendsto_normalizedMatrix_at_boundary ω).mul (tendsto_normalizedMatrix_at_boundary ω))
    (hinv_zero.congr' hev.symm)

/-- **Involution boundary criterion**: if `S ⊆ SL(3, ℤ)` consists of involutions
(`∀ g ∈ S, g * g = 1`), then every boundary ultrafilter `ω` concentrating on `S` (`S ∈ ω.1`)
belongs to `flagBoundaryPiece`. -/
theorem mem_flagBoundaryPiece_of_involution_set (S : Set (SpecialLinearGroup (Fin 3) ℤ))
    (hS : ∀ g ∈ S, g * g = 1) {ω : Ultrafilter.Boundary (SpecialLinearGroup (Fin 3) ℤ)}
    (hω : S ∈ ω.1) : ω ∈ flagBoundaryPiece := by
  have hS_inv : invTransposeInt '' S ∈ (invTransposeBoundary ω).1 := by
    rw [coe_invTransposeBoundary, Ultrafilter.mem_map]
    exact Filter.mem_of_superset hω fun γ hγ ↦ ⟨γ, hγ, rfl⟩
  have hsq2 : normalizedInvTransposeExt ω * normalizedInvTransposeExt ω = 0 := by
    rw [normalizedInvTransposeExt_eq]
    refine normalizedMatrixExt_sq_zero_of_involution_set (invTransposeInt '' S) ?_ hS_inv
    rintro _ ⟨γ, hγ, rfl⟩; rw [← invTransposeInt_mul, hS γ hγ]
    ext i j; rw [coe_invTransposeInt, inv_one, coe_one, Matrix.transpose_one]
  exact ⟨(singularRatio12Ext_eq_top_iff_rank_eq_one ω).mpr (rank_eq_one_of_sq_eq_zero
      (normalizedMatrixExt_ne_zero ω) (normalizedMatrixExt_sq_zero_of_involution_set S hS hω)),
    (singularRatio23Ext_eq_top_iff_rank_eq_one ω).mpr
      (rank_eq_one_of_sq_eq_zero (normalizedInvTransposeExt_ne_zero ω) hsq2)⟩

/-- Non-vacuity witness: `flagBoundaryPiece` is nonempty (realized via an infinite family of
involutions in `SL(3, ℤ)`). -/
theorem nonempty_flagBoundaryPiece : flagBoundaryPiece.Nonempty := by
  let invSeq : ℤ → SL3Z := fun n ↦
    ⟨!![1, n, 0; 0, -1, 0; 0, 0, -1], by simp [Matrix.det_fin_three]⟩
  obtain ⟨ω, hω⟩ := Ultrafilter.nonempty_basicClopen_iff.mpr
    (Set.infinite_range_of_injective fun m n (hmn : invSeq m = invSeq n) ↦ by
      simpa [invSeq] using congrFun (congrFun (congrArg Subtype.val hmn) 0) 1)
  refine ⟨ω, mem_flagBoundaryPiece_of_involution_set (Set.range invSeq) ?_
    (Ultrafilter.mem_basicClopen_iff.mp hω)⟩
  rintro _ ⟨n, rfl⟩; ext i j; rw [coe_mul, coe_one]
  fin_cases i <;> fin_cases j <;> simp [invSeq, Matrix.mul_apply, Fin.sum_univ_three]

end FlagBoundaryMap

end Matrix.SpecialLinearGroup

end
