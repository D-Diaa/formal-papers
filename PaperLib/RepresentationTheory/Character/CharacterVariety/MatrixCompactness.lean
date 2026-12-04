module

public import PaperLib.Geometry.Hyperbolic.QuaternionicHalfSpace
public import PaperLib.RepresentationTheory.Character.CharacterVariety.ParabolicIrreducibility

/-!
# Spectral Compactness, Conjugator Bounds, Common Eigenvectors, and Unipotent Normal Forms

Reusable matrix-theoretic compactness, uniform conjugacy bounds, common-eigenvector criteria, and
Jordan normal forms for `SL(2, ℂ)` representations of arbitrary groups.

## Main declarations

- **Entry-boundedness, unipotent shears, and set distance**:
  `PaperLib.Matrix.SpecialLinearGroup.maxEntryNorm`,
  `PaperLib.Matrix.SpecialLinearGroup.IsEntryBounded`,
  `PaperLib.Matrix.SpecialLinearGroup.isEntryBounded_iff_isBounded_entries`,
  `PaperLib.Matrix.SpecialLinearGroup.isEntryBounded_singleton`,
  `PaperLib.Matrix.SpecialLinearGroup.not_isEntryBounded_univ`,
  `PaperLib.Matrix.SpecialLinearGroup.unipotentNormalForm`,
  `PaperLib.Matrix.SpecialLinearGroup.setDist`,
  `PaperLib.Matrix.SpecialLinearGroup.setDist_le_norm_sub`.
- **Standard eigenvalues, triangularization, and Jordan normal forms**:
  `PaperLib.Matrix.SpecialLinearGroup.IsStandardEigenvalue`,
  `PaperLib.Matrix.SpecialLinearGroup.isStandardEigenvalue_or_inv`,
  `PaperLib.Matrix.SpecialLinearGroup.exists_conj_upperTriangular`,
  `PaperLib.Matrix.SpecialLinearGroup.exists_conj_diagSL2_of_trace_ne_two`,
  `PaperLib.Matrix.SpecialLinearGroup.exists_conj_unipotentNormalForm_of_trace_eq`,
  `PaperLib.Matrix.SpecialLinearGroup.norm_le_of_add_inv_mem`,
  `PaperLib.Matrix.SpecialLinearGroup.setDist_le_norm_sub_inv`,
  `PaperLib.Matrix.SpecialLinearGroup.one_lt_norm_of_isStandardEigenvalue_of_add_inv_not_mem_Icc`.
- **Uniform lifting & conjugator bounds**:
  `PaperLib.Matrix.SpecialLinearGroup.diagEntry_zero_eq_of_trace_mul_diagSL2`,
  `PaperLib.Matrix.SpecialLinearGroup.diagEntry_one_eq_of_trace_mul_diagSL2`,
  `PaperLib.Matrix.SpecialLinearGroup.exists_normalized_tuple_entry_le`,
  `PaperLib.Matrix.SpecialLinearGroup.exists_entryBounded_rep_set_of_trace_bounded`,
  `PaperLib.Matrix.SpecialLinearGroup.exists_bounded_conjugator_of_conj_diagSL2`,
  `PaperLib.Matrix.SpecialLinearGroup.exists_entryBounded_conjugator_set`.
- **Common eigenvectors**:
  `PaperLib.Matrix.SpecialLinearGroup.IsEigenvector`,
  `PaperLib.Matrix.SpecialLinearGroup.HasCommonEigenvector2`,
  `PaperLib.Matrix.SpecialLinearGroup.HasCommonEigenvector3`,
  `PaperLib.Matrix.SpecialLinearGroup.hasCommonEigenvector3_of_pairs`,
  `PaperLib.Matrix.SpecialLinearGroup.trace_commutator_eq_two_of_hasCommonEigenvector2`.
-/

public section

namespace PaperLib.Matrix.SpecialLinearGroup

open _root_.Matrix
open Metric.PoincareHalfSpace (diagSL2 diagSL2_one diagSL2_mul diagSL2_apply_zero_zero
  diagSL2_apply_zero_one diagSL2_apply_one_zero diagSL2_apply_one_one)

/-! ### Entry-boundedness, unipotent shears, and set distance -/

section EntryBoundedness

/-- Maximum norm among the four entries of a `2 × 2` complex matrix. -/
noncomputable def maxEntryNorm (A : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  max (max ‖A 0 0‖ ‖A 0 1‖) (max ‖A 1 0‖ ‖A 1 1‖)

lemma maxEntryNorm_def (A : Matrix (Fin 2) (Fin 2) ℂ) :
    maxEntryNorm A = max (max ‖A 0 0‖ ‖A 0 1‖) (max ‖A 1 0‖ ‖A 1 1‖) := (rfl)
/-- Every entry of a `2 × 2` complex matrix has norm at most `maxEntryNorm A`. -/
theorem norm_entry_le_maxEntryNorm (A : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    ‖A i j‖ ≤ maxEntryNorm A := by
  fin_cases i <;> fin_cases j <;> simp [maxEntryNorm_def]
/-- `maxEntryNorm A` is nonnegative. -/
theorem maxEntryNorm_nonneg (A : Matrix (Fin 2) (Fin 2) ℂ) : 0 ≤ maxEntryNorm A :=
  le_trans (norm_nonneg (A 0 0)) (norm_entry_le_maxEntryNorm A 0 0)
/-- `maxEntryNorm A ≤ B` if and only if every entry of `A` has norm at most `B`. -/
theorem maxEntryNorm_le_iff {A : Matrix (Fin 2) (Fin 2) ℂ} {B : ℝ} :
    maxEntryNorm A ≤ B ↔ ∀ i j : Fin 2, ‖A i j‖ ≤ B :=
  ⟨fun h i j ↦ le_trans (norm_entry_le_maxEntryNorm A i j) h,
    fun h ↦ max_le (max_le (h 0 0) (h 0 1)) (max_le (h 1 0) (h 1 1))⟩

/-- A subset `U ⊆ SL(2, ℂ)` is entry-bounded if all four matrix entries are uniformly bounded in
norm on `U`. -/
def IsEntryBounded (U : Set (SpecialLinearGroup (Fin 2) ℂ)) : Prop :=
  ∃ B : ℝ, ∀ A ∈ U, ∀ i j : Fin 2, ‖(A : Matrix (Fin 2) (Fin 2) ℂ) i j‖ ≤ B

@[grind =] theorem isEntryBounded_iff (U : Set (SpecialLinearGroup (Fin 2) ℂ)) :
    IsEntryBounded U ↔
      ∃ B : ℝ, ∀ A ∈ U, ∀ i j : Fin 2, ‖(A : Matrix (Fin 2) (Fin 2) ℂ) i j‖ ≤ B := (Iff.rfl)
/-- Any singleton in `SL(2, ℂ)` is entry-bounded. -/
theorem isEntryBounded_singleton (A : SpecialLinearGroup (Fin 2) ℂ) : IsEntryBounded {A} :=
  ⟨maxEntryNorm A.1, fun _ hA i j ↦ hA.symm ▸ norm_entry_le_maxEntryNorm A.1 i j⟩
/-- Monotonicity of `IsEntryBounded` under subset inclusion. -/
theorem IsEntryBounded.mono {U V : Set (SpecialLinearGroup (Fin 2) ℂ)}
    (hV : IsEntryBounded V) (hUV : U ⊆ V) : IsEntryBounded U :=
  let ⟨B, hB⟩ := hV; ⟨B, fun A hA i j ↦ hB A (hUV hA) i j⟩
/-- The union of two entry-bounded subsets of `SL(2, ℂ)` is entry-bounded. -/
theorem IsEntryBounded.union {U V : Set (SpecialLinearGroup (Fin 2) ℂ)}
    (hU : IsEntryBounded U) (hV : IsEntryBounded V) : IsEntryBounded (U ∪ V) := by
  rcases hU with ⟨B₁, hB₁⟩; rcases hV with ⟨B₂, hB₂⟩
  exact ⟨max B₁ B₂, fun A hA i j ↦ hA.elim (fun h ↦ le_trans (hB₁ A h i j) (le_max_left _ _))
    (fun h ↦ le_trans (hB₂ A h i j) (le_max_right _ _))⟩

/-- A subset `U ⊆ SL(2, ℂ)` is entry-bounded iff each coordinate entry image is bounded in `ℂ`. -/
theorem isEntryBounded_iff_isBounded_entries (U : Set (SpecialLinearGroup (Fin 2) ℂ)) :
    IsEntryBounded U ↔
      ∀ i j : Fin 2,
        Bornology.IsBounded ((fun A : SpecialLinearGroup (Fin 2) ℂ ↦ A.1 i j) '' U) := by
  constructor
  · rintro ⟨B, hB⟩ i j; rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨B, ?_⟩; rintro _ ⟨A, hA, rfl⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using hB A hA i j
  · intro h
    choose B hB using fun i j ↦ (Metric.isBounded_iff_subset_closedBall 0).mp (h i j)
    refine ⟨max (max (B 0 0) (B 0 1)) (max (B 1 0) (B 1 1)), fun A hA i j ↦ ?_⟩
    have hij : ‖A.1 i j‖ ≤ B i j := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hB i j ⟨A, hA, rfl⟩
    fin_cases i <;> fin_cases j <;> (dsimp at hij; simp [hij])

/-- Upper-triangular unipotent Jordan normal form matrix `[[s, b], [0, s]] ∈ SL(2, R)` for `s`
satisfying `s ^ 2 = 1`. -/
def unipotentNormalForm {R : Type*} [CommRing R] (s b : R) (hs : s ^ 2 = 1) :
    SpecialLinearGroup (Fin 2) R :=
  ⟨Matrix.of ![![s, b], ![0, s]], by simp [Matrix.det_fin_two, ← sq, hs]⟩

theorem coe_unipotentNormalForm {R : Type*} [CommRing R] (s b : R) (hs : s ^ 2 = 1) :
    (unipotentNormalForm s b hs : Matrix (Fin 2) (Fin 2) R) = Matrix.of ![![s, b], ![0, s]] := (rfl)
@[simp, grind =] theorem unipotentNormalForm_apply_zero_zero {R : Type*} [CommRing R]
    (s b : R) (hs : s ^ 2 = 1) : unipotentNormalForm s b hs 0 0 = s := (rfl)
@[simp, grind =] theorem unipotentNormalForm_apply_zero_one {R : Type*} [CommRing R]
    (s b : R) (hs : s ^ 2 = 1) : unipotentNormalForm s b hs 0 1 = b := (rfl)
@[simp, grind =] theorem unipotentNormalForm_apply_one_zero {R : Type*} [CommRing R]
    (s b : R) (hs : s ^ 2 = 1) : unipotentNormalForm s b hs 1 0 = 0 := (rfl)
@[simp, grind =] theorem unipotentNormalForm_apply_one_one {R : Type*} [CommRing R]
    (s b : R) (hs : s ^ 2 = 1) : unipotentNormalForm s b hs 1 1 = s := (rfl)
/-- The trace of `unipotentNormalForm s b hs` is `2 * s`. -/
@[simp] theorem trace_unipotentNormalForm {R : Type*} [CommRing R] (s b : R) (hs : s ^ 2 = 1) :
    Matrix.trace (unipotentNormalForm s b hs : Matrix (Fin 2) (Fin 2) R) = 2 * s := by
  rw [Matrix.trace_fin_two, unipotentNormalForm_apply_zero_zero,
    unipotentNormalForm_apply_one_one, two_mul]

/-- The full group `SL(2, ℂ)` is not entry-bounded (witnessed by upper-triangular shears). -/
theorem not_isEntryBounded_univ :
    ¬ IsEntryBounded (Set.univ : Set (SpecialLinearGroup (Fin 2) ℂ)) := by
  rintro ⟨B, hB⟩; let r : ℝ := max 0 B + 1; have hr : 0 ≤ r := by positivity
  have hle := hB (unipotentNormalForm 1 (r : ℂ) (one_pow 2)) (Set.mem_univ _) 0 1
  rw [unipotentNormalForm_apply_zero_one, Complex.norm_real, Real.norm_of_nonneg hr] at hle
  linarith [le_max_right 0 B]

/-- Infimal Euclidean distance between two subsets of `ℂ`. -/
noncomputable def setDist (A B : Set ℂ) : ℝ := sInf {d : ℝ | ∃ a ∈ A, ∃ b ∈ B, d = ‖a - b‖}
lemma setDist_def (A B : Set ℂ) :
    setDist A B = sInf {d : ℝ | ∃ a ∈ A, ∃ b ∈ B, d = ‖a - b‖} := (rfl)
/-- The set distance between any two subsets of `ℂ` is nonnegative. -/
theorem setDist_nonneg (A B : Set ℂ) : 0 ≤ setDist A B :=
  Real.sInf_nonneg (by rintro _ ⟨_, _, _, _, rfl⟩; exact norm_nonneg _)
/-- For `a ∈ A` and `b ∈ B`, `setDist A B ≤ ‖a - b‖`. -/
theorem setDist_le_norm_sub {A B : Set ℂ} {a b : ℂ} (ha : a ∈ A) (hb : b ∈ B) :
    setDist A B ≤ ‖a - b‖ :=
  csInf_le ⟨0, by rintro _ ⟨_, _, _, _, rfl⟩; exact norm_nonneg _⟩ ⟨a, ha, b, hb, rfl⟩

end EntryBoundedness

/-! ### Diagonal helpers, standard eigenvalue domain, triangularization, and Jordan normal forms -/

section EigenvaluesAndNormalForms

/-- The inverse of `diagSL2 u` is `diagSL2 u⁻¹`. -/
@[simp] theorem diagSL2_inv (u : ℂˣ) : (diagSL2 u)⁻¹ = diagSL2 u⁻¹ :=
  (eq_inv_of_mul_eq_one_left (by rw [← diagSL2_mul, inv_mul_cancel, diagSL2_one])).symm
/-- Any two diagonal matrices `diagSL2 u` and `diagSL2 v` commute. -/
theorem diagSL2_mul_comm (u v : ℂˣ) : diagSL2 u * diagSL2 v = diagSL2 v * diagSL2 u := by
  rw [← diagSL2_mul, mul_comm, diagSL2_mul]
/-- The trace of `diagSL2 u` equals `u + u⁻¹`. -/
@[simp] theorem trace_diagSL2 (u : ℂˣ) :
    Matrix.trace (diagSL2 u : Matrix (Fin 2) (Fin 2) ℂ) = (u : ℂ) + (u : ℂ)⁻¹ := by
  rw [Matrix.trace_fin_two, diagSL2_apply_zero_zero, diagSL2_apply_one_one,
    Units.val_inv_eq_inv_val]

private lemma trace_conj (g A : SpecialLinearGroup (Fin 2) ℂ) :
    Matrix.trace (g * A * g⁻¹).1 = Matrix.trace A.1 := by
  rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, Matrix.trace_mul_cycle,
    ← SpecialLinearGroup.coe_mul, inv_mul_cancel, SpecialLinearGroup.coe_one, Matrix.one_mul]

/-- Conjugation by `g ∈ SL(2, ℂ)` preserves traces of representations. -/
theorem trace_conjBy {π : Type*} [Group π] (g : SpecialLinearGroup (Fin 2) ℂ)
    (ρ : π →* SpecialLinearGroup (Fin 2) ℂ) (γ : π) :
    Matrix.trace (PaperLib.MonoidHom.conjBy g ρ γ).1 = Matrix.trace (ρ γ).1 := by
  rw [PaperLib.MonoidHom.conjBy_apply, trace_conj]

/-- Trace of `A * diagSL2 u` equals `u * A 0 0 + u⁻¹ * A 1 1`. -/
theorem trace_mul_diagSL2 (A : Matrix (Fin 2) (Fin 2) ℂ) (u : ℂˣ) :
    Matrix.trace (A * (diagSL2 u : Matrix (Fin 2) (Fin 2) ℂ)) =
      (u : ℂ) * A 0 0 + (u : ℂ)⁻¹ * A 1 1 := by
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
    diagSL2_apply_zero_zero, diagSL2_apply_zero_one, diagSL2_apply_one_zero,
    diagSL2_apply_one_one, Units.val_inv_eq_inv_val, mul_zero, add_zero, zero_add]; ring

/-- Conjugation of a `2 × 2` matrix by `diagSL2 u` preserves diagonal entries and scales
off-diagonal entries by `u ^ 2` and `(u ^ 2)⁻¹`. -/
theorem diagSL2_mul_mul_inv (A : Matrix (Fin 2) (Fin 2) ℂ) (u : ℂˣ) :
    (diagSL2 u).1 * A * ((diagSL2 u)⁻¹).1 =
      Matrix.of ![![A 0 0, (u : ℂ) ^ 2 * A 0 1], ![((u : ℂ) ^ 2)⁻¹ * A 1 0, A 1 1]] := by
  rw [diagSL2_inv]; ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, diagSL2_apply_zero_zero,
      diagSL2_apply_zero_one, diagSL2_apply_one_zero, diagSL2_apply_one_one,
      Units.val_inv_eq_inv_val, inv_inv, mul_zero, zero_mul, add_zero, zero_add]
  · rw [mul_right_comm, mul_inv_cancel₀ u.ne_zero, one_mul]
  · ring
  · rw [← inv_pow]; ring
  · rw [mul_right_comm, inv_mul_cancel₀ u.ne_zero, one_mul]

/-- Left multiplication of `B ∈ SL(2, ℂ)` by `diagSL2 u` scales the rows by `u` and `u⁻¹`. -/
theorem diagSL2_mul_eq (B : SpecialLinearGroup (Fin 2) ℂ) (u : ℂˣ) :
    (diagSL2 u * B).1 = Matrix.of ![![B 0 0 * (u : ℂ), B 0 1 * (u : ℂ)],
      ![B 1 0 * (u : ℂ)⁻¹, B 1 1 * (u : ℂ)⁻¹]] := by
  rw [SpecialLinearGroup.coe_mul]; ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

/-- Explicit matrix formula for `B⁻¹ * diagSL2 u * B` for `B ∈ SL(2, ℂ)`. -/
theorem conj_diagSL2_eq (B : SpecialLinearGroup (Fin 2) ℂ) (u : ℂˣ) :
    (B⁻¹ * diagSL2 u * B).1 = Matrix.of
      ![![(u : ℂ) + B 0 1 * B 1 0 * ((u : ℂ) - (u : ℂ)⁻¹),
          B 0 1 * B 1 1 * ((u : ℂ) - (u : ℂ)⁻¹)],
        ![-(B 0 0 * B 1 0 * ((u : ℂ) - (u : ℂ)⁻¹)),
          (u : ℂ)⁻¹ - B 0 1 * B 1 0 * ((u : ℂ) - (u : ℂ)⁻¹)]] := by
  have had : B 0 0 * B 1 1 = 1 + B 0 1 * B 1 0 := by
    linear_combination (Matrix.det_fin_two B.1 ▸ B.2 : B 0 0 * B 1 1 - B 0 1 * B 1 0 = 1)
  rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.adjugate_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      diagSL2_apply_zero_zero, diagSL2_apply_zero_one, diagSL2_apply_one_zero,
      diagSL2_apply_one_one, Units.val_inv_eq_inv_val, mul_zero, add_zero, zero_add]
  · linear_combination (u : ℂ) * had
  · ring
  · ring
  · linear_combination (u : ℂ)⁻¹ * had

/-- Standard fundamental eigenvalue domain
`Λ_std = {ξ ∈ ℂ : 1 < ‖ξ‖} ∪ {ξ ∈ ℂ : ‖ξ‖ = 1 ∧ 0 < arg ξ < π}`. -/
def IsStandardEigenvalue (ξ : ℂ) : Prop :=
  1 < ‖ξ‖ ∨ (‖ξ‖ = 1 ∧ 0 < Complex.arg ξ ∧ Complex.arg ξ < Real.pi)

@[grind =] theorem isStandardEigenvalue_iff (ξ : ℂ) :
    IsStandardEigenvalue ξ ↔
      1 < ‖ξ‖ ∨ (‖ξ‖ = 1 ∧ 0 < Complex.arg ξ ∧ Complex.arg ξ < Real.pi) := (Iff.rfl)
/-- Positive witness: `2` lies in the standard eigenvalue domain. -/
theorem isStandardEigenvalue_two : IsStandardEigenvalue (2 : ℂ) := Or.inl (by norm_num)
/-- Every standard eigenvalue has norm at least `1`. -/
theorem IsStandardEigenvalue.one_le_norm {ξ : ℂ} (hξ : IsStandardEigenvalue ξ) : 1 ≤ ‖ξ‖ :=
  hξ.elim le_of_lt (fun h ↦ h.1.ge)
/-- Every standard eigenvalue is nonzero. -/
theorem IsStandardEigenvalue.ne_zero {ξ : ℂ} (hξ : IsStandardEigenvalue ξ) : ξ ≠ 0 := fun h0 ↦ by
  have h1 := hξ.one_le_norm; rw [h0, norm_zero] at h1; linarith
/-- Negative witness: `0` is not a standard eigenvalue. -/
theorem not_isStandardEigenvalue_zero : ¬ IsStandardEigenvalue (0 : ℂ) := fun h ↦ h.ne_zero rfl
/-- Negative witness: `1` is not a standard eigenvalue. -/
theorem not_isStandardEigenvalue_one : ¬ IsStandardEigenvalue (1 : ℂ) := by
  rintro (hlt | ⟨_, hpos, _⟩) <;> simp [Complex.arg_one] at *

/-- Every standard eigenvalue differs from `1` and `-1`, so `ξ - ξ⁻¹ ≠ 0`. -/
theorem IsStandardEigenvalue.sub_inv_ne_zero {ξ : ℂ} (hξ : IsStandardEigenvalue ξ) :
    ξ - ξ⁻¹ ≠ 0 := fun hsub ↦ by
  have hsq : ξ ^ 2 = 1 := by
    rw [show ξ ^ 2 = ξ * (ξ - ξ⁻¹) + ξ * ξ⁻¹ by ring, hsub, mul_zero, zero_add,
      mul_inv_cancel₀ hξ.ne_zero]
  rcases sq_eq_one_iff.mp hsq with rfl | rfl
  · exact not_isStandardEigenvalue_one hξ
  · rcases hξ with hlt | ⟨_, _, hlt⟩ <;> simp [Complex.arg_neg_one] at hlt

/-- If `ξ ≠ 0` and `ξ + ξ⁻¹ ∉ {2, -2}`, then either `ξ` or `ξ⁻¹` is a standard eigenvalue. -/
theorem isStandardEigenvalue_or_inv {ξ : ℂ} (h0 : ξ ≠ 0) (h2 : ξ + ξ⁻¹ ≠ 2)
    (hm2 : ξ + ξ⁻¹ ≠ -2) : IsStandardEigenvalue ξ ∨ IsStandardEigenvalue ξ⁻¹ := by
  have h1 : ξ ≠ 1 := fun h ↦ h2 (by rw [h]; norm_num)
  have hm1 : ξ ≠ -1 := fun h ↦ hm2 (by rw [h]; norm_num)
  rcases lt_trichotomy 1 ‖ξ‖ with hgt | heq | hlt
  · exact Or.inl (Or.inl hgt)
  · have hnorm : ‖ξ‖ = 1 := heq.symm
    have hexp : Complex.exp ((Complex.arg ξ : ℂ) * Complex.I) = ξ := by
      simpa [hnorm] using Complex.norm_mul_exp_arg_mul_I ξ
    have harg0 : Complex.arg ξ ≠ 0 := fun ha ↦ h1 (by simpa [ha] using hexp.symm)
    have hargpi : Complex.arg ξ ≠ Real.pi := fun ha ↦
      hm1 (by simpa [ha, Complex.exp_pi_mul_I] using hexp.symm)
    rcases lt_trichotomy 0 (Complex.arg ξ) with hpos | hzero | hneg
    · exact Or.inl (Or.inr ⟨hnorm, hpos, lt_of_le_of_ne (Complex.arg_le_pi ξ) hargpi⟩)
    · exact absurd hzero.symm harg0
    · refine Or.inr (Or.inr ⟨by rw [norm_inv, hnorm, inv_one], ?_⟩)
      have hneg_lt : -Complex.arg ξ < Real.pi := neg_lt.mpr (Complex.neg_pi_lt_arg ξ)
      have hinv_exp : ξ⁻¹ = Complex.exp (((-Complex.arg ξ : ℝ) : ℂ) * Complex.I) := by
        conv_lhs => rw [← hexp]
        rw [← Complex.exp_neg]; congr 1; push_cast; ring
      rw [hinv_exp, Complex.exp_mul_I,
        Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], hneg_lt.le⟩]
      exact ⟨neg_pos.mpr hneg, hneg_lt⟩
  · exact Or.inr (Or.inl (by rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.mpr h0)).mpr hlt))

private lemma exists_sq_eq (c : ℂ) : ∃ μ : ℂ, μ ^ 2 = c := by
  by_cases hc : c = 0
  · exact ⟨0, by simp [hc]⟩
  · exact ⟨c ^ (1 / 2 : ℂ), by rw [sq, ← Complex.cpow_add _ _ hc]; norm_num⟩

private lemma exists_unit_sq_eq {c : ℂ} (hc : c ≠ 0) : ∃ v : ℂˣ, (v : ℂ) ^ 2 = c :=
  let ⟨μ, hμ⟩ := exists_sq_eq c
  ⟨Units.mk0 μ (fun h ↦ hc (by rw [← hμ, h, zero_pow two_ne_zero])), hμ⟩

/-- Every `t ∈ ℂ \ {2, -2}` is of the form `u + u⁻¹` for a unit `u : ℂˣ` in `Λ_std`. -/
theorem exists_isStandardEigenvalue_add_inv_eq {t : ℂ} (ht2 : t ≠ 2) (htm2 : t ≠ -2) :
    ∃ u : ℂˣ, IsStandardEigenvalue (u : ℂ) ∧ (u : ℂ) + (u : ℂ)⁻¹ = t := by
  obtain ⟨s, hs⟩ := exists_sq_eq ((t / 2) ^ 2 - 1)
  have hmul : (t / 2 + s) * (t / 2 - s) = 1 := by linear_combination -hs
  have hμ0 : t / 2 + s ≠ 0 := left_ne_zero_of_mul_eq_one hmul
  have hadd : (t / 2 + s) + (t / 2 + s)⁻¹ = t := by rw [inv_eq_of_mul_eq_one_right hmul]; ring
  rcases isStandardEigenvalue_or_inv hμ0 (hadd.symm ▸ ht2) (hadd.symm ▸ htm2) with hstd | hstd
  · exact ⟨Units.mk0 (t / 2 + s) hμ0, hstd, hadd⟩
  · exact ⟨(Units.mk0 (t / 2 + s) hμ0)⁻¹, hstd, by
      rw [Units.val_inv_eq_inv_val, Units.val_mk0, inv_inv, add_comm, hadd]⟩

/-- Norm upper bound for an eigenvalue `ξ` with `ξ + ξ⁻¹ ∈ K` when `‖t‖ ≤ M` on `K`. -/
theorem norm_le_of_add_inv_mem {K : Set ℂ} {M : ℝ} (hKM : ∀ t ∈ K, ‖t‖ ≤ M) {ξ : ℂ}
    (ht : ξ + ξ⁻¹ ∈ K) : ‖ξ‖ ≤ M + 1 := by
  have hM : 0 ≤ M := le_trans (norm_nonneg _) (hKM _ ht)
  rcases le_or_gt 1 ‖ξ‖ with hξ1 | hξlt
  · have hinv : ‖ξ⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hξ1
    have hle := norm_sub_le (ξ + ξ⁻¹) ξ⁻¹; rw [add_sub_cancel_right] at hle; linarith [hKM _ ht]
  · linarith

/-- Spectral gap lower bound: `setDist K {2, -2} ≤ ‖ξ - ξ⁻¹‖` whenever `ξ ≠ 0`, `ξ + ξ⁻¹ ∈ K`. -/
theorem setDist_le_norm_sub_inv {K : Set ℂ} {ξ : ℂ} (hξ0 : ξ ≠ 0) (ht : ξ + ξ⁻¹ ∈ K) :
    setDist K {2, -2} ≤ ‖ξ - ξ⁻¹‖ := by
  set δ := setDist K {2, -2}
  rcases le_or_gt δ 0 with hδ | hδ
  · exact le_trans hδ (norm_nonneg _)
  · have hsq_id : (ξ - ξ⁻¹) ^ 2 = (ξ + ξ⁻¹ - 2) * (ξ + ξ⁻¹ - (-2)) := by field_simp [hξ0]; ring
    have hsq : δ ^ 2 ≤ ‖ξ - ξ⁻¹‖ ^ 2 := by
      rw [sq, ← norm_pow, hsq_id, norm_mul]
      exact mul_le_mul (setDist_le_norm_sub ht (Or.inl rfl)) (setDist_le_norm_sub ht (Or.inr rfl))
        hδ.le (norm_nonneg _)
    nlinarith [norm_nonneg (ξ - ξ⁻¹)]

/-- If `ξ` is a standard eigenvalue and `ξ + ξ⁻¹ ∉ [-2, 2]`, then `1 < ‖ξ‖`. -/
theorem one_lt_norm_of_isStandardEigenvalue_of_add_inv_not_mem_Icc {ξ : ℂ}
    (hξ : IsStandardEigenvalue ξ)
    (hnot : ∀ t ∈ Set.Icc (-2 : ℝ) 2, ξ + ξ⁻¹ ≠ (t : ℂ)) : 1 < ‖ξ‖ := by
  rcases hξ with hlt | ⟨hnorm, _, _⟩
  · exact hlt
  · exfalso; set θ := Complex.arg ξ
    have hexp : Complex.exp ((θ : ℂ) * Complex.I) = ξ := by
      simpa [hnorm] using Complex.norm_mul_exp_arg_mul_I ξ
    refine hnot (2 * Real.cos θ)
      ⟨by linarith [Real.neg_one_le_cos θ], by linarith [Real.cos_le_one θ]⟩ ?_
    rw [← hexp, ← Complex.exp_neg, show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
    push_cast; rw [Complex.cos_neg, Complex.sin_neg]; ring

/-- If `ξ ∈ Λ_std`, `ξ + ξ⁻¹ ∈ A`, and `0 < setDist A [-2, 2]`, then `1 < ‖ξ‖`. -/
theorem one_lt_norm_of_isStandardEigenvalue_of_setDist_pos {ξ : ℂ} {A : Set ℂ}
    (hξ : IsStandardEigenvalue ξ) (hmem : ξ + ξ⁻¹ ∈ A)
    (hdist : 0 < setDist A ((algebraMap ℝ ℂ) '' Set.Icc (-2 : ℝ) 2)) : 1 < ‖ξ‖ := by
  refine one_lt_norm_of_isStandardEigenvalue_of_add_inv_not_mem_Icc hξ fun t ht heq ↦ ?_
  have hd := setDist_le_norm_sub hmem (Set.mem_image_of_mem (algebraMap ℝ ℂ) ht)
  rw [heq, show (algebraMap ℝ ℂ) t = (t : ℂ) from rfl, sub_self, norm_zero] at hd; linarith

/-- Every matrix `A ∈ SL(2, ℂ)` is conjugate in `SL(2, ℂ)` to an upper-triangular matrix. -/
theorem exists_conj_upperTriangular (A : SpecialLinearGroup (Fin 2) ℂ) :
    ∃ h : SpecialLinearGroup (Fin 2) ℂ, (h * A * h⁻¹) 1 0 = 0 := by
  by_cases hc : A 1 0 = 0
  · exact ⟨1, by simpa using hc⟩
  · obtain ⟨μ, hμ_sq⟩ := exists_sq_eq ((A 0 0 - A 1 1) ^ 2 + 4 * A 0 1 * A 1 0)
    set ξ := (A 0 0 + A 1 1 + μ) / 2
    have hchar : (ξ - A 0 0) * (ξ - A 1 1) = A 0 1 * A 1 0 := by
      dsimp [ξ]; linear_combination hμ_sq / 4
    let h : SpecialLinearGroup (Fin 2) ℂ :=
      ⟨Matrix.of ![![0, (A 1 0)⁻¹], ![-A 1 0, ξ - A 1 1]], by
        simp [Matrix.det_fin_two, inv_mul_cancel₀ hc]⟩
    refine ⟨h, ?_⟩
    rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv]
    simp only [h, Matrix.adjugate_fin_two, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination A 1 0 * hchar

private lemma upperTri_diag_sum_and_mul {A h : SpecialLinearGroup (Fin 2) ℂ}
    (hh : (h * A * h⁻¹) 1 0 = 0) :
    (h * A * h⁻¹) 0 0 + (h * A * h⁻¹) 1 1 = Matrix.trace A.1 ∧
      (h * A * h⁻¹) 0 0 * (h * A * h⁻¹) 1 1 = 1 := by
  refine ⟨by rw [← Matrix.trace_fin_two, trace_conj], ?_⟩
  have hd : (h * A * h⁻¹) 0 0 * (h * A * h⁻¹) 1 1 - (h * A * h⁻¹) 0 1 * (h * A * h⁻¹) 1 0 = 1 :=
    Matrix.det_fin_two (h * A * h⁻¹).1 ▸ (h * A * h⁻¹).2
  rwa [hh, mul_zero, sub_zero] at hd

private lemma exists_conj_diagSL2_of_upperTri (M : SpecialLinearGroup (Fin 2) ℂ)
    (h10 : M 1 0 = 0) {a : ℂˣ} (h00 : M 0 0 = (a : ℂ)) (ha_ne : (a : ℂ) - (a : ℂ)⁻¹ ≠ 0) :
    ∃ k : SpecialLinearGroup (Fin 2) ℂ, k * M * k⁻¹ = diagSL2 a := by
  have h11 : M 1 1 = (a : ℂ)⁻¹ := by
    have hd : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := Matrix.det_fin_two M.1 ▸ M.2
    rw [h00, h10, mul_zero, sub_zero] at hd; exact (inv_eq_of_mul_eq_one_right hd).symm
  have hdiv : ((a : ℂ) - (a : ℂ)⁻¹) * (M 0 1 / ((a : ℂ) - (a : ℂ)⁻¹)) = M 0 1 :=
    mul_div_cancel₀ _ ha_ne
  refine ⟨unipotentNormalForm 1 (M 0 1 / ((a : ℂ) - (a : ℂ)⁻¹)) (one_pow 2), ?_⟩
  rw [mul_inv_eq_iff_eq_mul]; apply Subtype.ext
  rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      unipotentNormalForm_apply_zero_zero, unipotentNormalForm_apply_zero_one,
      unipotentNormalForm_apply_one_zero, unipotentNormalForm_apply_one_one,
      diagSL2_apply_zero_zero, diagSL2_apply_zero_one, diagSL2_apply_one_zero,
      diagSL2_apply_one_one, Units.val_inv_eq_inv_val, h00, h10, h11]
  · ring
  · linear_combination -hdiv
  · ring
  · ring

/-- Any `A ∈ SL(2, ℂ)` with `trace A ∉ {2, -2}` is conjugate in `SL(2, ℂ)` to `diagSL2 u` for a
unit `u : ℂˣ` in `Λ_std` with `u + u⁻¹ = trace A`. -/
theorem exists_conj_diagSL2_of_trace_ne_two (A : SpecialLinearGroup (Fin 2) ℂ)
    (ht2 : Matrix.trace A.1 ≠ 2) (htm2 : Matrix.trace A.1 ≠ -2) :
    ∃ (C : SpecialLinearGroup (Fin 2) ℂ) (u : ℂˣ),
      IsStandardEigenvalue (u : ℂ) ∧ C * A * C⁻¹ = diagSL2 u ∧
      (u : ℂ) + (u : ℂ)⁻¹ = Matrix.trace A.1 := by
  obtain ⟨u, hu, htr⟩ := exists_isStandardEigenvalue_add_inv_eq ht2 htm2
  obtain ⟨h, hh⟩ := exists_conj_upperTriangular A
  obtain ⟨htrM, hdetM⟩ := upperTri_diag_sum_and_mul hh
  set M := h * A * h⁻¹
  have hchar : (M 0 0 - (u : ℂ)) * (M 0 0 - (u : ℂ)⁻¹) = 0 := by
    linear_combination M 0 0 * (htrM.trans htr.symm) - hdetM + mul_inv_cancel₀ u.ne_zero
  rcases mul_eq_zero.mp hchar with h0 | h0
  · obtain ⟨k, hk⟩ := exists_conj_diagSL2_of_upperTri M hh (sub_eq_zero.mp h0) hu.sub_inv_ne_zero
    exact ⟨k * h, u, hu, by rw [← hk]; dsimp [M]; group, htr⟩
  · have hdiff : ((u⁻¹ : ℂˣ) : ℂ) - ((u⁻¹ : ℂˣ) : ℂ)⁻¹ ≠ 0 := by
      simp only [Units.val_inv_eq_inv_val, inv_inv]
      exact fun heq ↦ hu.sub_inv_ne_zero (by linear_combination -heq)
    obtain ⟨k, hk⟩ :=
      exists_conj_diagSL2_of_upperTri M hh (by simpa using sub_eq_zero.mp h0) hdiff
    let w : SpecialLinearGroup (Fin 2) ℂ :=
      ⟨Matrix.of ![![0, -1], ![1, 0]], by simp [Matrix.det_fin_two]⟩
    have hw : w * diagSL2 u⁻¹ * w⁻¹ = diagSL2 u := by
      rw [mul_inv_eq_iff_eq_mul]; apply Subtype.ext
      rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul]
      ext i j; fin_cases i <;> fin_cases j <;> simp [w, Matrix.mul_apply, Fin.sum_univ_two]
    exact ⟨w * k * h, u, hu, by
      rw [show (w * k * h) * A * (w * k * h)⁻¹ = w * (k * M * k⁻¹) * w⁻¹ by dsimp [M]; group,
        hk, hw], htr⟩

/-- If `0 < setDist K {2, -2}` and `trace A ∈ K`, then `A` is conjugate in `SL(2, ℂ)` to
`diagSL2 u` with `u ∈ Λ_std` and `u + u⁻¹ ∈ K`. -/
theorem exists_conj_diagSL2_of_trace_mem {K : Set ℂ} (hdist : 0 < setDist K {2, -2})
    (A : SpecialLinearGroup (Fin 2) ℂ) (ht : Matrix.trace A.1 ∈ K) :
    ∃ (C : SpecialLinearGroup (Fin 2) ℂ) (u : ℂˣ),
      IsStandardEigenvalue (u : ℂ) ∧ C * A * C⁻¹ = diagSL2 u ∧ (u : ℂ) + (u : ℂ)⁻¹ ∈ K := by
  have hne : ∀ c ∈ ({2, -2} : Set ℂ), Matrix.trace A.1 ≠ c := fun c hc heq ↦ by
    have hd := setDist_le_norm_sub ht hc; rw [heq, sub_self, norm_zero] at hd; linarith
  obtain ⟨C, u, hu, hconj, htr⟩ :=
    exists_conj_diagSL2_of_trace_ne_two A (hne 2 (Or.inl rfl)) (hne (-2) (Or.inr rfl))
  exact ⟨C, u, hu, hconj, htr.symm ▸ ht⟩

/-- Unipotent Jordan normal form in `SL(2, ℂ)`: if `trace A = 2 * s` with `s = 1 ∨ s = -1`, then
`A` is conjugate in `SL(2, ℂ)` to `unipotentNormalForm s 0 _` or `unipotentNormalForm s 1 _`. -/
theorem exists_conj_unipotentNormalForm_of_trace_eq (A : SpecialLinearGroup (Fin 2) ℂ)
    {s : ℂ} (hs : s = 1 ∨ s = -1) (htr : Matrix.trace A.1 = 2 * s) :
    ∃ (g : SpecialLinearGroup (Fin 2) ℂ) (b : ℂ), (b = 0 ∨ b = 1) ∧
      g * A * g⁻¹ = unipotentNormalForm s b (sq_eq_one_iff.mpr hs) := by
  obtain ⟨h, hh⟩ := exists_conj_upperTriangular A
  obtain ⟨htrM, hdetM⟩ := upperTri_diag_sum_and_mul hh
  set M := h * A * h⁻¹
  have h00 : M 0 0 = s := sub_eq_zero.mp (sq_eq_zero_iff.mp
    (by linear_combination M 0 0 * (htrM.trans htr) - hdetM + sq_eq_one_iff.mpr hs))
  have h11 : M 1 1 = s := by linear_combination htrM.trans htr - h00
  by_cases h01 : M 0 1 = 0
  · refine ⟨h, 0, Or.inl rfl, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, h00, h01, hh, h11]
  · obtain ⟨v, hv_sq⟩ := exists_unit_sq_eq (inv_ne_zero h01)
    refine ⟨diagSL2 v * h, 1, Or.inr rfl, ?_⟩
    rw [show diagSL2 v * h * A * (diagSL2 v * h)⁻¹ = diagSL2 v * M * (diagSL2 v)⁻¹ by
      dsimp [M]; group]
    apply Subtype.ext
    rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, diagSL2_mul_mul_inv M.1 v]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, unipotentNormalForm_apply_zero_zero,
        unipotentNormalForm_apply_zero_one, unipotentNormalForm_apply_one_zero,
        unipotentNormalForm_apply_one_one, h00, hh, h11, mul_zero]
    rw [hv_sq, inv_mul_cancel₀ h01]

end EigenvaluesAndNormalForms

/-! ### Uniform entry-bounded lifting of trace-bounded representations -/

section TraceBoundedLifting

/-- Recovery of `A 0 0` from `trace A` and `trace (A * diagSL2 u)` when `u⁻¹ - u ≠ 0`. -/
theorem diagEntry_zero_eq_of_trace_mul_diagSL2 (A : Matrix (Fin 2) (Fin 2) ℂ) {u : ℂˣ}
    (hdiff : (u : ℂ)⁻¹ - (u : ℂ) ≠ 0) :
    A 0 0 = ((u : ℂ)⁻¹ * Matrix.trace A -
      Matrix.trace (A * (diagSL2 u : Matrix (Fin 2) (Fin 2) ℂ))) / ((u : ℂ)⁻¹ - (u : ℂ)) := by
  rw [eq_div_iff hdiff, Matrix.trace_fin_two, trace_mul_diagSL2]; ring

/-- Recovery of `A 1 1` from `trace A` and `trace (A * diagSL2 u)` when `u⁻¹ - u ≠ 0`. -/
theorem diagEntry_one_eq_of_trace_mul_diagSL2 (A : Matrix (Fin 2) (Fin 2) ℂ) {u : ℂˣ}
    (hdiff : (u : ℂ)⁻¹ - (u : ℂ) ≠ 0) :
    A 1 1 = (-(u : ℂ) * Matrix.trace A +
      Matrix.trace (A * (diagSL2 u : Matrix (Fin 2) (Fin 2) ℂ))) / ((u : ℂ)⁻¹ - (u : ℂ)) := by
  rw [eq_div_iff hdiff, Matrix.trace_fin_two, trace_mul_diagSL2]; ring

/-- Uniform bound on both diagonal entries `A 0 0` and `A 1 1` from bounds on `trace A` and
`trace (A * diagSL2 u)`. -/
theorem norm_diagEntries_le_of_trace_le {A : Matrix (Fin 2) (Fin 2) ℂ} {u : ℂˣ}
    {T R δ : ℝ} (hu1 : 1 ≤ ‖(u : ℂ)‖) (huR : ‖(u : ℂ)‖ ≤ R) (hδ_pos : 0 < δ)
    (hδ_le : δ ≤ ‖(u : ℂ) - (u : ℂ)⁻¹‖) (htr1 : ‖Matrix.trace A‖ ≤ T)
    (htr2 : ‖Matrix.trace (A * (diagSL2 u : Matrix (Fin 2) (Fin 2) ℂ))‖ ≤ T) :
    ‖A 0 0‖ ≤ (R + 1) * T / δ ∧ ‖A 1 1‖ ≤ (R + 1) * T / δ := by
  have hdiff_norm : δ ≤ ‖(u : ℂ)⁻¹ - (u : ℂ)‖ := by rwa [norm_sub_rev]
  have hdiff_ne : (u : ℂ)⁻¹ - (u : ℂ) ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hdiff_norm; linarith
  have hR : 0 ≤ R := le_trans zero_le_one (le_trans hu1 huR)
  have hdiv : ∀ z : ℂ, ‖z‖ ≤ (R + 1) * T → ‖z / ((u : ℂ)⁻¹ - (u : ℂ))‖ ≤ (R + 1) * T / δ :=
    fun z hz ↦ by
      rw [norm_div]
      exact le_trans (div_le_div_of_nonneg_left (norm_nonneg _) hδ_pos hdiff_norm)
        ((div_le_div_iff_of_pos_right hδ_pos).mpr hz)
  have hinv_le_R : ‖(u : ℂ)⁻¹‖ ≤ R :=
    le_trans (by rw [norm_inv]; exact inv_le_one_of_one_le₀ hu1) (le_trans hu1 huR)
  refine ⟨?_, ?_⟩
  · rw [diagEntry_zero_eq_of_trace_mul_diagSL2 A hdiff_ne]; refine hdiv _ ?_
    have h1 := norm_sub_le ((u : ℂ)⁻¹ * Matrix.trace A)
      (Matrix.trace (A * (diagSL2 u : Matrix (Fin 2) (Fin 2) ℂ)))
    rw [norm_mul] at h1; linarith [mul_le_mul hinv_le_R htr1 (norm_nonneg _) hR]
  · rw [diagEntry_one_eq_of_trace_mul_diagSL2 A hdiff_ne]; refine hdiv _ ?_
    have h1 := norm_add_le (-(u : ℂ) * Matrix.trace A)
      (Matrix.trace (A * (diagSL2 u : Matrix (Fin 2) (Fin 2) ℂ)))
    rw [norm_mul, norm_neg] at h1; linarith [mul_le_mul huR htr1 (norm_nonneg _) hR]

private lemma norm_upperRight_le_of_normalized {A₀ A : SpecialLinearGroup (Fin 2) ℂ} {D T : ℝ}
    (hc₀ : A₀ 1 0 = 1) (hc : ‖A 1 0‖ ≤ 1)
    (ha₀ : ‖A₀ 0 0‖ ≤ D) (hd₀ : ‖A₀ 1 1‖ ≤ D) (ha : ‖A 0 0‖ ≤ D) (hd : ‖A 1 1‖ ≤ D)
    (htr : ‖Matrix.trace (A₀.1 * A.1)‖ ≤ T) : ‖A 0 1‖ ≤ T + 3 * D ^ 2 + 1 := by
  have hD : 0 ≤ D := le_trans (norm_nonneg _) ha
  have hmul : ∀ x y : ℂ, ‖x‖ ≤ D → ‖y‖ ≤ D → ‖x * y‖ ≤ D ^ 2 := fun x y hx hy ↦ by
    rw [norm_mul, sq]; exact mul_le_mul hx hy (norm_nonneg _) hD
  have hb₀_le : ‖A₀ 0 1‖ ≤ D ^ 2 + 1 := by
    have hdet₀ : A₀ 0 0 * A₀ 1 1 - A₀ 0 1 * A₀ 1 0 = 1 := Matrix.det_fin_two A₀.1 ▸ A₀.2
    rw [hc₀, mul_one] at hdet₀
    rw [show A₀ 0 1 = A₀ 0 0 * A₀ 1 1 - 1 by linear_combination -hdet₀]
    linarith [norm_sub_le (A₀ 0 0 * A₀ 1 1) 1, hmul _ _ ha₀ hd₀, norm_one (α := ℂ)]
  have htr_id : Matrix.trace (A₀.1 * A.1) =
      A₀ 0 0 * A 0 0 + A₀ 1 1 * A 1 1 + A₀ 0 1 * A 1 0 + A₀ 1 0 * A 0 1 := by
    simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue]; ring
  rw [hc₀, one_mul] at htr_id
  have hbc : ‖A₀ 0 1 * A 1 0‖ ≤ D ^ 2 + 1 := by
    rw [norm_mul]; simpa only [mul_one] using mul_le_mul hb₀_le hc (norm_nonneg _) (by positivity)
  rw [show A 0 1 = Matrix.trace (A₀.1 * A.1) - A₀ 0 0 * A 0 0 - A₀ 1 1 * A 1 1 - A₀ 0 1 * A 1 0 by
    linear_combination -htr_id]
  linarith [norm_sub_le (Matrix.trace (A₀.1 * A.1) - A₀ 0 0 * A 0 0 - A₀ 1 1 * A 1 1)
      (A₀ 0 1 * A 1 0),
    norm_sub_le (Matrix.trace (A₀.1 * A.1) - A₀ 0 0 * A 0 0) (A₀ 1 1 * A 1 1),
    norm_sub_le (Matrix.trace (A₀.1 * A.1)) (A₀ 0 0 * A 0 0), hmul _ _ ha₀ ha, hmul _ _ hd₀ hd]

private lemma exists_max_norm_unit {m : ℕ} (f : Fin m → ℂ) (hne : ∃ i, f i ≠ 0) :
    ∃ (i₀ : Fin m) (v : ℂˣ), 0 < ‖f i₀‖ ∧ (v : ℂ) ^ 2 = f i₀ ∧ ∀ i, ‖f i‖ ≤ ‖f i₀‖ := by
  rcases hne with ⟨i_ne, hi_ne⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i ↦ ‖f i‖) ⟨i_ne, by simp⟩
  have hpos : 0 < ‖f i₀‖ := lt_of_lt_of_le (norm_pos_iff.mpr hi_ne) (hi₀ i_ne (by simp))
  obtain ⟨v, hv⟩ := exists_unit_sq_eq (norm_ne_zero_iff.mp hpos.ne')
  exact ⟨i₀, v, hpos, hv, fun i ↦ hi₀ i (Finset.mem_univ i)⟩

/-- Diagonal conjugation normalization for a finite tuple in `SL(2, ℂ)`: if single traces,
`diagSL2 u`-weighted traces, and pairwise traces are bounded by `T`, then a diagonal conjugator
`diagSL2 v` uniformly bounds all entries of the conjugated tuple. -/
theorem exists_normalized_tuple_entry_le {m : ℕ} (A : Fin m → SpecialLinearGroup (Fin 2) ℂ)
    {u : ℂˣ} {T R δ : ℝ} (hT : 0 ≤ T) (hu1 : 1 ≤ ‖(u : ℂ)‖) (huR : ‖(u : ℂ)‖ ≤ R)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ ‖(u : ℂ) - (u : ℂ)⁻¹‖)
    (htr1 : ∀ i : Fin m, ‖Matrix.trace (A i).1‖ ≤ T)
    (htr2 : ∀ i : Fin m, ‖Matrix.trace ((A i).1 * (diagSL2 u : Matrix (Fin 2) (Fin 2) ℂ))‖ ≤ T)
    (htr_pair : ∀ i j : Fin m, ‖Matrix.trace ((A i).1 * (A j).1)‖ ≤ T) :
    let D := (R + 1) * T / δ
    ∃ v : ℂˣ, ∀ i : Fin m, ∀ r s : Fin 2,
      ‖(diagSL2 v * A i * (diagSL2 v)⁻¹) r s‖ ≤ T + 3 * D ^ 2 + D + 1 := by
  intro D
  have hR : 0 ≤ R := le_trans zero_le_one (le_trans hu1 huR); have hD : 0 ≤ D := by positivity
  have hdiag : ∀ i : Fin m, ‖A i 0 0‖ ≤ D ∧ ‖A i 1 1‖ ≤ D := fun i ↦
    norm_diagEntries_le_of_trace_le hu1 huR hδ_pos hδ_le (htr1 i) (htr2 i)
  by_cases hirr : ∃ i₀ : Fin m, A i₀ 1 0 ≠ 0
  · obtain ⟨i₀, v, hc₀_pos, hv_sq, hi₀_max⟩ := exists_max_norm_unit (fun i ↦ A i 1 0) hirr
    let A' : Fin m → SpecialLinearGroup (Fin 2) ℂ := fun j ↦ diagSL2 v * A j * (diagSL2 v)⁻¹
    have hA'_eq : ∀ j : Fin m, (A' j).1 = Matrix.of ![![A j 0 0, (v : ℂ) ^ 2 * A j 0 1],
        ![((v : ℂ) ^ 2)⁻¹ * A j 1 0, A j 1 1]] := fun j ↦ by
      change (diagSL2 v * A j * (diagSL2 v)⁻¹).1 = _
      rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, diagSL2_mul_mul_inv (A j).1 v]
    have hdiag' : ∀ j : Fin m, ‖A' j 0 0‖ ≤ D ∧ ‖A' j 1 1‖ ≤ D := fun j ↦ by
      simpa [hA'_eq j] using hdiag j
    have hc₀_one : A' i₀ 1 0 = 1 := by
      rw [hA'_eq i₀]; simp [hv_sq, inv_mul_cancel₀ (norm_ne_zero_iff.mp hc₀_pos.ne')]
    refine ⟨v, fun i r s ↦ ?_⟩
    have hc'_le : ‖A' i 1 0‖ ≤ 1 := by
      rw [hA'_eq i]; simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero, hv_sq,
        norm_mul, norm_inv]
      exact (inv_mul_le_iff₀ hc₀_pos).mpr (by simpa using hi₀_max i)
    have htr_A' : ‖Matrix.trace ((A' i₀).1 * (A' i).1)‖ ≤ T := by
      have hconj : A' i₀ * A' i = diagSL2 v * (A i₀ * A i) * (diagSL2 v)⁻¹ := by dsimp [A']; group
      have htr_eq : Matrix.trace ((A' i₀).1 * (A' i).1) = Matrix.trace ((A i₀).1 * (A i).1) := by
        rw [← SpecialLinearGroup.coe_mul, hconj, trace_conj, SpecialLinearGroup.coe_mul]
      exact htr_eq ▸ htr_pair i₀ i
    have hb_le := norm_upperRight_le_of_normalized hc₀_one hc'_le
      (hdiag' i₀).1 (hdiag' i₀).2 (hdiag' i).1 (hdiag' i).2 htr_A'
    change ‖A' i r s‖ ≤ _
    fin_cases r <;> fin_cases s <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
      nlinarith [(hdiag' i).1, (hdiag' i).2, hc'_le, hb_le, sq_nonneg D]
  · push Not at hirr
    by_cases hb : ∃ i_ne : Fin m, A i_ne 0 1 ≠ 0
    · obtain ⟨i₀, v, hb₀_pos, hv_sq, hi₀_max⟩ := exists_max_norm_unit (fun i ↦ A i 0 1) hb
      refine ⟨v⁻¹, fun i r s ↦ ?_⟩
      rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, diagSL2_mul_mul_inv (A i).1 v⁻¹]
      have hle1 : ‖((v : ℂ)⁻¹) ^ 2 * A i 0 1‖ ≤ 1 := by
        rw [inv_pow, hv_sq, norm_mul, norm_inv, inv_mul_le_iff₀ hb₀_pos, mul_one]; exact hi₀_max i
      fin_cases r <;> fin_cases s <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Units.val_inv_eq_inv_val, hirr i, mul_zero, norm_zero] <;>
        nlinarith [(hdiag i).1, (hdiag i).2, hle1, sq_nonneg D]
    · push Not at hb; refine ⟨1, fun i r s ↦ ?_⟩
      rw [diagSL2_one, one_mul, inv_one, mul_one]
      fin_cases r <;> fin_cases s <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, hb i, hirr i, norm_zero] <;>
        nlinarith [(hdiag i).1, (hdiag i).2, sq_nonneg D]

/-- Uniform entry-bounded lifting of trace-bounded `SL(2, ℂ)` representations of any group `π`:
given `gen : Fin m → π`, `α : π`, bounded `K_trace`, and bounded `K_α` separated from `{2, -2}`,
there exists a uniform entry-bounded set `U ⊆ SL(2, ℂ)` such that every `ρ : π →* SL(2, ℂ)` with
traces in `K_α` and `K_trace` is conjugate via `PaperLib.MonoidHom.conjBy` to a representation
sending `α` to `diagSL2 u` (`u ∈ Λ_std`) and all `gen i` (and `α`) into `U`. -/
theorem exists_entryBounded_rep_set_of_trace_bounded {π : Type*} [Group π] {m : ℕ}
    (gen : Fin m → π) (α : π) {K_trace K_α : Set ℂ}
    (hK_trace : Bornology.IsBounded K_trace) (hK_α : Bornology.IsBounded K_α)
    (hdist : 0 < setDist K_α {2, -2}) :
    ∃ U : Set (SpecialLinearGroup (Fin 2) ℂ), IsEntryBounded U ∧
      ∀ ρ : π →* SpecialLinearGroup (Fin 2) ℂ,
        Matrix.trace (ρ α).1 ∈ K_α →
        (∀ i : Fin m, Matrix.trace (ρ (gen i)).1 ∈ K_trace) →
        (∀ i : Fin m, Matrix.trace (ρ (gen i * α)).1 ∈ K_trace) →
        (∀ i j : Fin m, Matrix.trace (ρ (gen i * gen j)).1 ∈ K_trace) →
        ∃ (g : SpecialLinearGroup (Fin 2) ℂ) (u : ℂˣ),
          IsStandardEigenvalue (u : ℂ) ∧ (u : ℂ) + (u : ℂ)⁻¹ ∈ K_α ∧
          PaperLib.MonoidHom.conjBy g ρ α = diagSL2 u ∧ PaperLib.MonoidHom.conjBy g ρ α ∈ U ∧
          ∀ i : Fin m, PaperLib.MonoidHom.conjBy g ρ (gen i) ∈ U := by
  obtain ⟨M_α, _, hKM_α⟩ := hK_α.exists_pos_norm_le
  obtain ⟨T, hT_pos, hKT⟩ := hK_trace.exists_pos_norm_le
  set R := M_α + 1; set δ := setDist K_α {2, -2}
  set D := (R + 1) * T / δ; set B := max R (T + 3 * D ^ 2 + D + 1)
  refine ⟨{A : SpecialLinearGroup (Fin 2) ℂ | ∀ r s : Fin 2, ‖A r s‖ ≤ B}, ⟨B, fun A hA ↦ hA⟩, ?_⟩
  intro ρ hα htr1 htr2 htr_pair
  obtain ⟨C, u, hu, hconj_α, huK⟩ := exists_conj_diagSL2_of_trace_mem hdist (ρ α) hα
  let ρ₁ := PaperLib.MonoidHom.conjBy C ρ
  have hρ₁_α : ρ₁ α = diagSL2 u := by
    simpa [ρ₁, PaperLib.MonoidHom.conjBy_apply] using hconj_α
  have hu1 : 1 ≤ ‖(u : ℂ)‖ := hu.one_le_norm
  have huR : ‖(u : ℂ)‖ ≤ R := norm_le_of_add_inv_mem hKM_α huK
  obtain ⟨v, hbound⟩ := exists_normalized_tuple_entry_le (fun i ↦ ρ₁ (gen i))
    hT_pos.le hu1 huR hdist (setDist_le_norm_sub_inv u.ne_zero huK)
    (fun i ↦ by rw [trace_conjBy]; exact hKT _ (htr1 i))
    (fun i ↦ by
      rw [← hρ₁_α, ← SpecialLinearGroup.coe_mul, ← map_mul, trace_conjBy]; exact hKT _ (htr2 i))
    (fun i j ↦ by
      rw [← SpecialLinearGroup.coe_mul, ← map_mul, trace_conjBy]; exact hKT _ (htr_pair i j))
  have hα_final : PaperLib.MonoidHom.conjBy (diagSL2 v * C) ρ α = diagSL2 u := by
    rw [PaperLib.MonoidHom.conjBy_mul, PaperLib.MonoidHom.conjBy_apply]
    change diagSL2 v * ρ₁ α * (diagSL2 v)⁻¹ = diagSL2 u
    rw [hρ₁_α, diagSL2_mul_comm v u, mul_inv_cancel_right]
  refine ⟨diagSL2 v * C, u, hu, huK, hα_final, fun r s ↦ ?_, fun i r s ↦ ?_⟩
  · rw [hα_final]
    have hR : 0 ≤ R := le_trans zero_le_one (le_trans hu1 huR)
    have hinv : ‖(u : ℂ)‖⁻¹ ≤ R := le_trans (inv_le_one_of_one_le₀ hu1) (le_trans hu1 huR)
    refine le_trans ?_ (le_max_left _ _); fin_cases r <;> fin_cases s <;> simp [hR, huR, hinv]
  · rw [PaperLib.MonoidHom.conjBy_mul, PaperLib.MonoidHom.conjBy_apply]
    exact le_trans (hbound i r s) (le_max_right _ _)

end TraceBoundedLifting

/-! ### Uniform entry-bounded conjugators -/

section ConjugatorBounds

/-- Pointwise uniform conjugator bound: if `A₂ = B⁻¹ * diagSL2 u * B` has entries bounded by `M₀`,
`‖u‖ ≤ R`, and `δ ≤ ‖u - u⁻¹‖` with `0 < δ`, then left-rescaling `B` yields `B' ∈ SL(2, ℂ)` with
`A₂ = B'⁻¹ * diagSL2 u * B'` and every entry bounded by `(M₀ + R) / δ + 1`. -/
theorem exists_bounded_conjugator_of_conj_diagSL2 {B A₂ : SpecialLinearGroup (Fin 2) ℂ}
    {u : ℂˣ} {M₀ R δ : ℝ} (hδ_pos : 0 < δ) (hconj : A₂ = B⁻¹ * diagSL2 u * B)
    (hM₀ : ∀ i j : Fin 2, ‖A₂ i j‖ ≤ M₀) (huR : ‖(u : ℂ)‖ ≤ R)
    (hδ_le : δ ≤ ‖(u : ℂ) - (u : ℂ)⁻¹‖) :
    ∃ B' : SpecialLinearGroup (Fin 2) ℂ,
      A₂ = B'⁻¹ * diagSL2 u * B' ∧ ∀ i j : Fin 2, ‖B' i j‖ ≤ (M₀ + R) / δ + 1 := by
  have hR : 0 ≤ R := le_trans (norm_nonneg _) huR
  have hM₀_nonneg : 0 ≤ M₀ := le_trans (norm_nonneg _) (hM₀ 0 0)
  have hmat : A₂.1 = (B⁻¹ * diagSL2 u * B).1 := congrArg Subtype.val hconj
  rw [conj_diagSL2_eq B u] at hmat
  set P := (M₀ + R) / δ + 1
  have hP_ge : 1 ≤ P := by linarith [div_nonneg (add_nonneg hM₀_nonneg hR) hδ_pos.le]
  have hdiv : ∀ z : ℂ, ‖z * ((u : ℂ) - (u : ℂ)⁻¹)‖ ≤ M₀ + R → ‖z‖ ≤ (M₀ + R) / δ := fun z hz ↦
    (le_div_iff₀ hδ_pos).mpr <| le_trans (mul_le_mul_of_nonneg_left hδ_le (norm_nonneg _))
      (by rwa [← norm_mul])
  have hbc0 : ‖B 0 1 * B 1 0‖ ≤ (M₀ + R) / δ := hdiv _ <| by
    have h00 : A₂ 0 0 = (u : ℂ) + B 0 1 * B 1 0 * ((u : ℂ) - (u : ℂ)⁻¹) :=
      congr_fun (congr_fun hmat 0) 0
    rw [show B 0 1 * B 1 0 * ((u : ℂ) - (u : ℂ)⁻¹) = A₂ 0 0 - (u : ℂ) by linear_combination -h00]
    exact le_trans (norm_sub_le _ _) (add_le_add (hM₀ 0 0) huR)
  have hbc : ‖B 0 1 * B 1 0‖ ≤ P := by dsimp [P]; linarith
  have hbd : ‖B 0 1 * B 1 1‖ ≤ P := le_trans (hdiv _ <| by
    have h01 : A₂ 0 1 = B 0 1 * B 1 1 * ((u : ℂ) - (u : ℂ)⁻¹) := congr_fun (congr_fun hmat 0) 1
    rw [← h01]; exact le_trans (hM₀ 0 1) (le_add_of_nonneg_right hR)) (by dsimp [P]; linarith)
  have hac : ‖B 0 0 * B 1 0‖ ≤ P := le_trans (hdiv _ <| by
    have h10 : A₂ 1 0 = -(B 0 0 * B 1 0 * ((u : ℂ) - (u : ℂ)⁻¹)) := congr_fun (congr_fun hmat 1) 0
    rw [← norm_neg, ← h10]; exact le_trans (hM₀ 1 0) (le_add_of_nonneg_right hR))
    (by dsimp [P]; linarith)
  have had : ‖B 0 0 * B 1 1‖ ≤ P := by
    have hdet : B 0 0 * B 1 1 = B 0 1 * B 1 0 + 1 := by
      linear_combination (Matrix.det_fin_two B.1 ▸ B.2 : B 0 0 * B 1 1 - B 0 1 * B 1 0 = 1)
    rw [hdet]; linarith [norm_add_le (B 0 1 * B 1 0) 1, norm_one (α := ℂ)]
  set r := max ‖B 0 0‖ ‖B 0 1‖
  have hr_pos : 0 < r := by
    by_contra! hr0
    have hdet : B 0 0 * B 1 1 - B 0 1 * B 1 0 = 1 := Matrix.det_fin_two B.1 ▸ B.2
    rw [norm_le_zero_iff.mp (le_trans (le_max_left _ _) hr0),
      norm_le_zero_iff.mp (le_trans (le_max_right _ _) hr0), zero_mul, zero_mul, sub_zero] at hdet
    exact zero_ne_one hdet
  let v : ℂˣ := Units.mk0 ((r⁻¹ : ℝ) : ℂ) (Complex.ofReal_ne_zero.mpr (inv_ne_zero hr_pos.ne'))
  refine ⟨diagSL2 v * B, ?_, fun i j ↦ ?_⟩
  · calc A₂ = B⁻¹ * diagSL2 u * B := hconj
      _ = B⁻¹ * ((diagSL2 v)⁻¹ * diagSL2 u * diagSL2 v) * B := by
            rw [diagSL2_inv, diagSL2_mul_comm v⁻¹ u, ← diagSL2_inv, mul_assoc (diagSL2 u),
              inv_mul_cancel, mul_one]
      _ = (diagSL2 v * B)⁻¹ * diagSL2 u * (diagSL2 v * B) := by group
  · have hv_norm : ‖(v : ℂ)‖ = r⁻¹ := by simp [v, Complex.norm_real, hr_pos.le]
    have hv_inv_norm : ‖(v : ℂ)⁻¹‖ = r := by rw [norm_inv, hv_norm, inv_inv]
    change ‖(diagSL2 v * B).1 i j‖ ≤ P; rw [diagSL2_mul_eq B v]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, norm_mul, hv_norm, hv_inv_norm]
    · exact le_trans ((mul_inv_le_iff₀ hr_pos).mpr (by rw [one_mul]; exact le_max_left _ _)) hP_ge
    · exact le_trans ((mul_inv_le_iff₀ hr_pos).mpr (by rw [one_mul]; exact le_max_right _ _)) hP_ge
    · rcases max_choice ‖B 0 0‖ ‖B 0 1‖ with hr | hr <;> (dsimp [r]; rwa [hr, mul_comm, ← norm_mul])
    · rcases max_choice ‖B 0 0‖ ‖B 0 1‖ with hr | hr <;> (dsimp [r]; rwa [hr, mul_comm, ← norm_mul])

/-- Uniform entry-bounded conjugator set: if `K ⊆ ℂ` is bounded with `0 < setDist K {2, -2}` and
`M ⊆ SL(2, ℂ)` is entry-bounded, then some entry-bounded `U ⊆ SL(2, ℂ)` contains a conjugator `B`
with `A₂ = B⁻¹ * diagSL2 u * B` for all `A₂ ∈ M` conjugate to `diagSL2 u` with trace in `K`. -/
theorem exists_entryBounded_conjugator_set {K : Set ℂ}
    {M : Set (SpecialLinearGroup (Fin 2) ℂ)} (hK : Bornology.IsBounded K)
    (hdist : 0 < setDist K {2, -2}) (hM : IsEntryBounded M) :
    ∃ U : Set (SpecialLinearGroup (Fin 2) ℂ), IsEntryBounded U ∧
      ∀ u : ℂˣ, Matrix.trace (diagSL2 u).1 ∈ K →
        ∀ A₂ ∈ M, (∃ B₀ : SpecialLinearGroup (Fin 2) ℂ, A₂ = B₀⁻¹ * diagSL2 u * B₀) →
          ∃ B ∈ U, A₂ = B⁻¹ * diagSL2 u * B := by
  obtain ⟨M_K, _, hKM⟩ := hK.exists_pos_norm_le
  rcases hM with ⟨M₀, hM₀⟩
  set B_U := (M₀ + (M_K + 1)) / setDist K {2, -2} + 1
  refine ⟨{B : SpecialLinearGroup (Fin 2) ℂ | ∀ i j : Fin 2, ‖B i j‖ ≤ B_U},
    ⟨B_U, fun B hB ↦ hB⟩, fun u htrK A₂ hA₂M ⟨B₀, hconj⟩ ↦ ?_⟩
  have htr_u : (u : ℂ) + (u : ℂ)⁻¹ ∈ K := by rwa [← trace_diagSL2 u]
  obtain ⟨B', hconj', hB'⟩ := exists_bounded_conjugator_of_conj_diagSL2 hdist hconj
    (hM₀ A₂ hA₂M) (norm_le_of_add_inv_mem hKM htr_u) (setDist_le_norm_sub_inv u.ne_zero htr_u)
  exact ⟨B', hB', hconj'⟩

end ConjugatorBounds

/-! ### Common eigenvectors for pairs and triples in `SL(2, ℂ)` -/

section CommonEigenvectors

/-- A nonzero vector `v ∈ ℂ²` is an eigenvector of a `2 × 2` complex matrix `M`. -/
def IsEigenvector (M : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) : Prop :=
  v ≠ 0 ∧ ∃ μ : ℂ, M.mulVec v = μ • v

@[grind =] theorem isEigenvector_iff (M : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) :
    IsEigenvector M v ↔ v ≠ 0 ∧ ∃ μ : ℂ, M.mulVec v = μ • v := (Iff.rfl)
/-- Positive witness: `![1, 0]` is an eigenvector of the identity matrix. -/
theorem isEigenvector_one_e0 : IsEigenvector (1 : Matrix (Fin 2) (Fin 2) ℂ) ![1, 0] :=
  ⟨fun h ↦ by simpa using congr_fun h 0, 1, by simp⟩
/-- Negative witness: `0` is never an eigenvector. -/
theorem not_isEigenvector_zero (M : Matrix (Fin 2) (Fin 2) ℂ) : ¬ IsEigenvector M 0 :=
  fun h ↦ h.1 rfl
/-- Nonzero scalar multiples of an eigenvector are eigenvectors. -/
theorem IsEigenvector.smul {M : Matrix (Fin 2) (Fin 2) ℂ} {v : Fin 2 → ℂ}
    (hv : IsEigenvector M v) {c : ℂ} (hc : c ≠ 0) : IsEigenvector M (c • v) :=
  let ⟨hv0, μ, hμ⟩ := hv; ⟨smul_ne_zero hc hv0, μ, by rw [Matrix.mulVec_smul, hμ, smul_comm]⟩

/-- Two matrices `A, B ∈ SL(2, ℂ)` share a common eigenvector in `ℂ²`. -/
def HasCommonEigenvector2 (A B : SpecialLinearGroup (Fin 2) ℂ) : Prop :=
  ∃ v : Fin 2 → ℂ, IsEigenvector A.1 v ∧ IsEigenvector B.1 v

@[grind =] theorem hasCommonEigenvector2_iff (A B : SpecialLinearGroup (Fin 2) ℂ) :
    HasCommonEigenvector2 A B ↔ ∃ v : Fin 2 → ℂ, IsEigenvector A.1 v ∧ IsEigenvector B.1 v :=
  (Iff.rfl)
/-- Positive witness: `(1, 1)` has a common eigenvector. -/
theorem hasCommonEigenvector2_one : HasCommonEigenvector2 (1 : SpecialLinearGroup (Fin 2) ℂ) 1 :=
  ⟨![1, 0], isEigenvector_one_e0, isEigenvector_one_e0⟩
/-- Symmetry of `HasCommonEigenvector2`. -/
theorem HasCommonEigenvector2.symm {A B : SpecialLinearGroup (Fin 2) ℂ}
    (h : HasCommonEigenvector2 A B) : HasCommonEigenvector2 B A :=
  let ⟨v, hA, hB⟩ := h; ⟨v, hB, hA⟩

/-- Three matrices `A, B, C ∈ SL(2, ℂ)` share a common eigenvector in `ℂ²`. -/
def HasCommonEigenvector3 (A B C : SpecialLinearGroup (Fin 2) ℂ) : Prop :=
  ∃ v : Fin 2 → ℂ, IsEigenvector A.1 v ∧ IsEigenvector B.1 v ∧ IsEigenvector C.1 v

@[grind =] theorem hasCommonEigenvector3_iff (A B C : SpecialLinearGroup (Fin 2) ℂ) :
    HasCommonEigenvector3 A B C ↔
      ∃ v : Fin 2 → ℂ, IsEigenvector A.1 v ∧ IsEigenvector B.1 v ∧ IsEigenvector C.1 v :=
  (Iff.rfl)
/-- Positive witness: `(1, 1, 1)` has a common eigenvector. -/
theorem hasCommonEigenvector3_one :
    HasCommonEigenvector3 (1 : SpecialLinearGroup (Fin 2) ℂ) 1 1 :=
  ⟨![1, 0], isEigenvector_one_e0, isEigenvector_one_e0, isEigenvector_one_e0⟩

/-- Negative witness: upper and lower unit shears share no common eigenvector in `ℂ²`. -/
theorem not_hasCommonEigenvector2_shears :
    ¬ HasCommonEigenvector2 (unipotentNormalForm 1 1 (one_pow 2))
      ⟨Matrix.of ![![1, 0], ![1, 1]], by simp [Matrix.det_fin_two]⟩ := by
  rintro ⟨v, ⟨hv0, μ, hμ⟩, ⟨_, ν, hν⟩⟩
  have hμ0 := congr_fun hμ 0; have hμ1 := congr_fun hμ 1; have hν1 := congr_fun hν 1
  simp only [unipotentNormalForm, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul,
    zero_add, Pi.smul_apply, smul_eq_mul] at hμ0 hμ1 hν1
  have hv1 : v 1 = 0 := by
    by_cases h0 : v 1 = 0; · exact h0
    · rw [mul_right_cancel₀ h0 (by linear_combination -hμ1 : μ * v 1 = 1 * v 1), one_mul] at hμ0
      linear_combination hμ0
  have hv0_eq : v 0 = 0 := by rwa [hv1, add_zero, mul_zero] at hν1
  exact hv0 (by ext i; fin_cases i <;> assumption)

/-- Negative witness for `HasCommonEigenvector3`. -/
theorem not_hasCommonEigenvector3_shears :
    ¬ HasCommonEigenvector3 (unipotentNormalForm 1 1 (one_pow 2))
      ⟨Matrix.of ![![1, 0], ![1, 1]], by simp [Matrix.det_fin_two]⟩ 1 :=
  fun ⟨v, h1, h2, _⟩ ↦ not_hasCommonEigenvector2_shears ⟨v, h1, h2⟩

private def vecDet2 (u w : Fin 2 → ℂ) : ℂ := u 0 * w 1 - u 1 * w 0

private lemma vecDet2_smul_eq (u w z : Fin 2 → ℂ) :
    vecDet2 u w • z = vecDet2 z w • u + vecDet2 u z • w := by
  ext i; fin_cases i <;>
    (simp only [vecDet2, Fin.zero_eta, Fin.mk_one, Fin.isValue, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]; ring)

private lemma exists_smul_of_vecDet2_eq_zero {u w : Fin 2 → ℂ} (hu : u ≠ 0)
    (hdet : vecDet2 u w = 0) : ∃ c : ℂ, w = c • u := by
  rw [vecDet2, sub_eq_zero] at hdet
  by_cases hu0 : u 0 ≠ 0
  · refine ⟨w 0 / u 0, ?_⟩; ext i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul]
    · exact (div_mul_cancel₀ _ hu0).symm
    · rw [div_mul_eq_mul_div, mul_comm (w 0) (u 1), ← hdet, mul_div_cancel_left₀ _ hu0]
  · push Not at hu0
    have hu1 : u 1 ≠ 0 := fun hu1 ↦ hu (by ext i; fin_cases i <;> assumption)
    refine ⟨w 1 / u 1, ?_⟩; ext i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul]
    · rw [hu0, zero_mul] at hdet; rw [hu0, mul_zero]
      exact (mul_eq_zero.mp hdet.symm).resolve_left hu1
    · exact (div_mul_cancel₀ _ hu1).symm

private lemma eigenvalue_ne_zero_of_sl2 (B : SpecialLinearGroup (Fin 2) ℂ) {v : Fin 2 → ℂ}
    {μ : ℂ} (hv : v ≠ 0) (hBv : B.1.mulVec v = μ • v) : μ ≠ 0 := fun hμ0 ↦ by
  rw [hμ0, zero_smul] at hBv
  have hinv : ((B⁻¹ : SpecialLinearGroup (Fin 2) ℂ).1 * B.1).mulVec v = 0 := by
    rw [← Matrix.mulVec_mulVec, hBv, Matrix.mulVec_zero]
  rw [← SpecialLinearGroup.coe_mul, inv_mul_cancel, SpecialLinearGroup.coe_one,
    Matrix.one_mulVec] at hinv; exact hv hinv

private lemma coe_inv_mulVec_of_mulVec_eq_smul (B : SpecialLinearGroup (Fin 2) ℂ) {v : Fin 2 → ℂ}
    {μ : ℂ} (hv : v ≠ 0) (hBv : B.1.mulVec v = μ • v) :
    (B⁻¹ : SpecialLinearGroup (Fin 2) ℂ).1.mulVec v = μ⁻¹ • v := by
  have hid : (B⁻¹ : SpecialLinearGroup (Fin 2) ℂ).1 * B.1 = 1 := by
    rw [← SpecialLinearGroup.coe_mul, inv_mul_cancel, SpecialLinearGroup.coe_one]
  calc (B⁻¹ : SpecialLinearGroup (Fin 2) ℂ).1.mulVec v
      = μ⁻¹ • (B⁻¹ : SpecialLinearGroup (Fin 2) ℂ).1.mulVec (μ • v) := by
          rw [Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ (eigenvalue_ne_zero_of_sl2 B hv hBv),
            one_smul]
    _ = μ⁻¹ • v := by rw [← hBv, Matrix.mulVec_mulVec, hid, Matrix.one_mulVec]

private lemma eq_one_or_neg_one_of_same_eigenvalue {A : SpecialLinearGroup (Fin 2) ℂ}
    {v₁ v₂ : Fin 2 → ℂ} {ξ : ℂ} (hdet : vecDet2 v₁ v₂ ≠ 0)
    (hv₁ : A.1.mulVec v₁ = ξ • v₁) (hv₂ : A.1.mulVec v₂ = ξ • v₂) : A = 1 ∨ A = -1 := by
  have hall : ∀ z : Fin 2 → ℂ, A.1.mulVec z = ξ • z := fun z ↦ by
    have hlin := vecDet2_smul_eq v₁ v₂ z
    have hmul : vecDet2 v₁ v₂ • A.1.mulVec z = vecDet2 v₁ v₂ • (ξ • z) := by
      rw [← Matrix.mulVec_smul, hlin, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        hv₁, hv₂, smul_comm (vecDet2 z v₂), smul_comm (vecDet2 v₁ z), ← smul_add, ← hlin, smul_comm]
    ext i; exact mul_left_cancel₀ hdet (congr_fun hmul i)
  have hA : A.1 = Matrix.of ![![ξ, 0], ![0, ξ]] := by
    have h00 := congr_fun (hall ![1, 0]) 0; have h10 := congr_fun (hall ![1, 0]) 1
    have h01 := congr_fun (hall ![0, 1]) 0; have h11 := congr_fun (hall ![0, 1]) 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one, mul_zero, add_zero, zero_add, Pi.smul_apply,
      smul_eq_mul] at h00 h10 h01 h11
    ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
  have hξ : ξ ^ 2 = 1 := by
    have hd : A.1.det = 1 := A.2; rw [hA] at hd; simpa [Matrix.det_fin_two, sq] using hd
  rcases sq_eq_one_iff.mp hξ with rfl | rfl <;>
    [left; right] <;> (ext i j; rw [hA]; fin_cases i <;> fin_cases j <;> simp)

private lemma eigenvector_eq_smul_of_distinct_eigenvalues {A : Matrix (Fin 2) (Fin 2) ℂ}
    {v₁ v₂ u : Fin 2 → ℂ} {ξ₁ ξ₂ : ℂ} (hdet : vecDet2 v₁ v₂ ≠ 0) (hne : ξ₁ ≠ ξ₂)
    (hv₁ : A.mulVec v₁ = ξ₁ • v₁) (hv₂ : A.mulVec v₂ = ξ₂ • v₂) (hu : IsEigenvector A u) :
    (∃ c : ℂ, c ≠ 0 ∧ u = c • v₁) ∨ (∃ c : ℂ, c ≠ 0 ∧ u = c • v₂) := by
  rcases hu with ⟨hu0, μ, hμ⟩
  set Δ := vecDet2 v₁ v₂; set x := vecDet2 u v₂; set y := vecDet2 v₁ u
  have hlin : Δ • u = x • v₁ + y • v₂ := vecDet2_smul_eq v₁ v₂ u
  have heq : (x * (ξ₁ - μ)) • v₁ + (y * (ξ₂ - μ)) • v₂ = 0 := by
    have h1 : A.mulVec (Δ • u) = μ • (x • v₁ + y • v₂) := by
      rw [Matrix.mulVec_smul, hμ, smul_comm, hlin]
    have h2 : A.mulVec (Δ • u) = (x * ξ₁) • v₁ + (y * ξ₂) • v₂ := by
      rw [hlin, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hv₁, hv₂,
        smul_smul, smul_smul]
    ext i; have hi := congr_fun (h2.symm.trans h1) i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
    linear_combination hi
  have hx0 : x * (ξ₁ - μ) = 0 := (mul_eq_zero.mp <| by
    have h : (x * (ξ₁ - μ)) * Δ = vecDet2 ((x * (ξ₁ - μ)) • v₁ + (y * (ξ₂ - μ)) • v₂) v₂ := by
      simp only [vecDet2, Δ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [h, heq]; simp [vecDet2]).resolve_right hdet
  have hy0 : y * (ξ₂ - μ) = 0 := (mul_eq_zero.mp <| by
    have h : (y * (ξ₂ - μ)) * Δ = vecDet2 v₁ ((x * (ξ₁ - μ)) • v₁ + (y * (ξ₂ - μ)) • v₂) := by
      simp only [vecDet2, Δ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [h, heq]; simp [vecDet2]).resolve_right hdet
  have hscale : ∀ (w : Fin 2 → ℂ) (t : ℂ), Δ • u = t • w → ∃ c : ℂ, c ≠ 0 ∧ u = c • w :=
    fun w t ht ↦ by
      have hu_eq : u = (Δ⁻¹ * t) • w := by
        rw [← smul_smul, ← ht, smul_smul, inv_mul_cancel₀ hdet, one_smul]
      exact ⟨Δ⁻¹ * t, fun hc ↦ hu0 (by rw [hu_eq, hc, zero_smul]), hu_eq⟩
  rcases mul_eq_zero.mp hx0 with hx | hμ1
  · exact Or.inr (hscale v₂ y (by rwa [hx, zero_smul, zero_add] at hlin))
  · rcases mul_eq_zero.mp hy0 with hy | hμ2
    · exact Or.inl (hscale v₁ x (by rwa [hy, zero_smul, add_zero] at hlin))
    · exact absurd (by linear_combination hμ1 - hμ2) hne

/-- Common eigenvector criterion for triples in `SL(2, ℂ)`: if `A ∉ {1, -1}` and each of the
pairs `(A, B)`, `(A, C)`, and `(A, B * C)` has a common eigenvector in `ℂ²`, then `(A, B, C)` has
a common eigenvector in `ℂ²`. -/
theorem hasCommonEigenvector3_of_pairs {A B C : SpecialLinearGroup (Fin 2) ℂ}
    (hA1 : A ≠ 1) (hAm1 : A ≠ -1) (hAB : HasCommonEigenvector2 A B)
    (hAC : HasCommonEigenvector2 A C) (hABC : HasCommonEigenvector2 A (B * C)) :
    HasCommonEigenvector3 A B C := by
  rcases hAB with ⟨vB, hAvB, hBvB⟩; rcases hAC with ⟨vC, hAvC, hCvC⟩
  rcases hABC with ⟨vBC, hAvBC, hBCvBC⟩
  by_cases hdet : vecDet2 vB vC = 0
  · obtain ⟨c, hc⟩ := exists_smul_of_vecDet2_eq_zero hAvB.1 hdet
    have hc_ne : c ≠ 0 := fun hc0 ↦ hAvC.1 (by rwa [hc0, zero_smul] at hc)
    have hvB_eq : vB = c⁻¹ • vC := by rw [hc, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
    exact ⟨vB, hAvB, hBvB, hvB_eq ▸ hCvC.smul (inv_ne_zero hc_ne)⟩
  · rcases hAvB with ⟨hvB_ne, ξ₁, hξ₁⟩; rcases hAvC with ⟨hvC_ne, ξ₂, hξ₂⟩
    have hne : ξ₁ ≠ ξ₂ := fun h ↦
      (eq_one_or_neg_one_of_same_eigenvalue hdet hξ₁ (h ▸ hξ₂)).elim hA1 hAm1
    rcases eigenvector_eq_smul_of_distinct_eigenvalues hdet hne hξ₁ hξ₂ hAvBC with
      ⟨c, hc_ne, hvc⟩ | ⟨c, hc_ne, hvc⟩
    · have hvB_eq : vB = c⁻¹ • vBC := by rw [hvc, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
      rcases hBvB with ⟨_, β, hβ⟩; rcases hvB_eq ▸ hBCvBC.smul (inv_ne_zero hc_ne) with ⟨_, γ, hγ⟩
      have hid : (B⁻¹ : SpecialLinearGroup (Fin 2) ℂ).1 * B.1 = 1 := by
        rw [← SpecialLinearGroup.coe_mul, inv_mul_cancel, SpecialLinearGroup.coe_one]
      refine ⟨vB, ⟨hvB_ne, ξ₁, hξ₁⟩, ⟨hvB_ne, β, hβ⟩, hvB_ne, β⁻¹ * γ, ?_⟩
      calc C.1.mulVec vB = (B⁻¹ : SpecialLinearGroup (Fin 2) ℂ).1.mulVec ((B * C).1.mulVec vB) := by
            rw [SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hid,
              Matrix.one_mulVec]
        _ = (β⁻¹ * γ) • vB := by
            rw [hγ, Matrix.mulVec_smul, coe_inv_mulVec_of_mulVec_eq_smul B hvB_ne hβ, smul_smul,
              mul_comm]
    · have hvC_eq : vC = c⁻¹ • vBC := by rw [hvc, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
      rcases hCvC with ⟨_, γ, hγ⟩; rcases hvC_eq ▸ hBCvBC.smul (inv_ne_zero hc_ne) with ⟨_, δ, hδ⟩
      rw [SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, hγ, Matrix.mulVec_smul] at hδ
      refine ⟨vC, ⟨hvC_ne, ξ₂, hξ₂⟩, ⟨hvC_ne, δ * γ⁻¹, ?_⟩, hvC_ne, γ, hγ⟩
      calc B.1.mulVec vC = γ⁻¹ • (γ • B.1.mulVec vC) := by
            rw [smul_smul, inv_mul_cancel₀ (eigenvalue_ne_zero_of_sl2 C hvC_ne hγ), one_smul]
        _ = (δ * γ⁻¹) • vC := by rw [hδ, smul_smul, mul_comm]

/-- If `(A, B)` has a common eigenvector in `ℂ²`, then `trace (A * B * A⁻¹ * B⁻¹) = 2`. -/
theorem trace_commutator_eq_two_of_hasCommonEigenvector2
    {A B : SpecialLinearGroup (Fin 2) ℂ} (h : HasCommonEigenvector2 A B) :
    Matrix.trace (A * B * A⁻¹ * B⁻¹).1 = 2 := by
  rcases h with ⟨v, ⟨hv, α, hα⟩, ⟨_, β, hβ⟩⟩
  have hα_ne := eigenvalue_ne_zero_of_sl2 A hv hα; have hβ_ne := eigenvalue_ne_zero_of_sl2 B hv hβ
  set M := A * B * A⁻¹ * B⁻¹
  have hMv : M.1.mulVec v = v := by
    simp only [M, SpecialLinearGroup.coe_mul]
    rw [← Matrix.mulVec_mulVec, coe_inv_mulVec_of_mulVec_eq_smul B hv hβ, Matrix.mulVec_smul,
      ← Matrix.mulVec_mulVec, coe_inv_mulVec_of_mulVec_eq_smul A hv hα, Matrix.mulVec_smul,
      ← Matrix.mulVec_mulVec, hβ, Matrix.mulVec_smul, hα, smul_smul, smul_smul, smul_smul,
      show β⁻¹ * α⁻¹ * β * α = 1 by field_simp [hα_ne, hβ_ne], one_smul]
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := Matrix.det_fin_two M.1 ▸ M.2
  have hch : (2 - Matrix.trace M.1) • v = 0 := by
    have h0 := congr_fun hMv 0; have h1 := congr_fun hMv 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue] at h0 h1
    ext i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply, Matrix.trace_fin_two]
    · linear_combination (M 1 1 - 1) * h0 - M 0 1 * h1 - v 0 * hdet
    · linear_combination -M 1 0 * h0 + (M 0 0 - 1) * h1 - v 1 * hdet
  linear_combination -(smul_eq_zero.mp hch).resolve_right hv

/-- Contrapositive: if `trace (A * B * A⁻¹ * B⁻¹) ≠ 2`, then `(A, B)` has no common eigenvector. -/
theorem not_hasCommonEigenvector2_of_trace_commutator_ne_two
    {A B : SpecialLinearGroup (Fin 2) ℂ} (h : Matrix.trace (A * B * A⁻¹ * B⁻¹).1 ≠ 2) :
    ¬ HasCommonEigenvector2 A B :=
  fun hcomm ↦ h (trace_commutator_eq_two_of_hasCommonEigenvector2 hcomm)

end CommonEigenvectors

end PaperLib.Matrix.SpecialLinearGroup
