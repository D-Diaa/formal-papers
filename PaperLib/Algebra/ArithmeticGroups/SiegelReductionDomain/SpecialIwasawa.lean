module

public import PaperLib.LinearAlgebra.Matrix.IwasawaDecomposition
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Special Iwasawa Decomposition of the Real Special Linear Group

Following A. Borel (1969, *Introduction aux groupes arithmétiques*, §§1.2–1.5), this module
formalizes the group-level Iwasawa (`KAN`) decomposition of `SL(n, ℝ)`. Every `g : SL(n, ℝ)`
factors uniquely as `g = k * a * u` with `k ∈ specialOrthogonalSubgroup n`,
`a ∈ specialPosDiagSubgroup n`, and `u ∈ specialUnipotentSubgroup n`. We establish subgroup
structures and trivial pairwise intersections among `K`, `A`, and `N`, construct canonical
projections `(slIwasawaK, slIwasawaDiag, slIwasawaA, slIwasawaN)` with left-`K` and right-`N`
equivariance, prove leading Gram minor, first-column norm, and root-conjugation formulas, and
exhibit explicit `SL(2, ℝ)` and `SL(3, ℝ)` witnesses alongside a `det = -1` sharpness example.

## Main declarations

* `specialOrthogonalSubgroup`, `specialPosDiagSubgroup`, `specialUnipotentSubgroup`: subgroups
  `K = SO(n)`, `A`, and `N` of `SL(n, ℝ)`, with constructors `mkSpecialOrthogonalSL`,
  `mkPosDiagSL`, `mkUnipotentSL` and trivial intersections `K ⊓ A = ⊥`, `A ⊓ N = ⊥`, `K ⊓ N = ⊥`.
* `IsSLIwasawaDecomp`, `slIwasawaK`, `slIwasawaDiag`, `slIwasawaA`, `slIwasawaN`: `KAN` predicate
  and constructive Gram–Schmidt Iwasawa projections on `SL(n, ℝ)`.
* `isSLIwasawaDecomp_canonical`, `IsSLIwasawaDecomp.eq_of_isSLIwasawaDecomp`,
  `slIwasawaDiag_mul_left`, `slIwasawaK_mul_right`: existence, uniqueness, and equivariance.
* `gram_submatrix_det_eq_prod_sq`, `first_col_norm_eq_slIwasawaDiag`,
  `conj_mkPosDiagSL_mkUnipotentSL_apply`: Gram minors, first-column norm, and root conjugation.
* `slIwasawa_modularWitnessSL2`, `slIwasawa_witnessSL3`,
  `not_exists_specialOrthogonal_iwasawa_reflection`: explicit witnesses and `det > 0` sharpness.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace Matrix MatrixGroups

namespace Algebra.ArithmeticGroups.SpecialIwasawa

/-! ### 1. Special Iwasawa subgroups of `SL(n, ℝ)` -/

section Subgroups

private lemma val_inv_eq_of_mul_eq_one {n : ℕ} (g : SL(n, ℝ))
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M * g.1 = 1) : (g⁻¹).1 = M := by
  have hmul : g.1 * (g⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel g)
  calc
    (g⁻¹).1 = (M * g.1) * (g⁻¹).1 := by rw [hM, Matrix.one_mul]
    _ = M * (g.1 * (g⁻¹).1) := by rw [Matrix.mul_assoc]
    _ = M := by rw [hmul, Matrix.mul_one]

private lemma diagonal_inv_mul_diagonal {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) :
    Matrix.diagonal (fun i ↦ (d i)⁻¹) * Matrix.diagonal d = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, inv_mul_cancel₀ (hd i).ne']
  · simp only [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

/-- The special orthogonal subgroup `K = SO(n)` of `SL(n, ℝ)`. -/
def specialOrthogonalSubgroup (n : ℕ) : Subgroup SL(n, ℝ) where
  carrier := {g | g.1 ∈ Matrix.orthogonalGroup (Fin n) ℝ}
  one_mem' := show (1 : Matrix (Fin n) (Fin n) ℝ) ∈ Matrix.orthogonalGroup (Fin n) ℝ from one_mem _
  mul_mem' {a b} ha hb := show a.1 * b.1 ∈ Matrix.orthogonalGroup (Fin n) ℝ from mul_mem ha hb
  inv_mem' {g} hg := by
    have htr : g.1ᵀ * g.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hg
    rw [Set.mem_ofPred_eq, val_inv_eq_of_mul_eq_one g htr, Matrix.mem_orthogonalGroup_iff]
    simpa only [Matrix.transpose_transpose] using htr

/-- Membership in `specialOrthogonalSubgroup n` reduces to `Matrix.orthogonalGroup (Fin n) ℝ`. -/
@[scoped simp] theorem mem_specialOrthogonalSubgroup_iff {n : ℕ} {g : SL(n, ℝ)} :
    g ∈ specialOrthogonalSubgroup n ↔ g.1 ∈ Matrix.orthogonalGroup (Fin n) ℝ := by rfl

/-- `g : SL(n, ℝ)` lies in `specialOrthogonalSubgroup n` iff `g.1 ∈ SO(n)`. -/
theorem mem_specialOrthogonalSubgroup_iff_specialOrthogonalGroup {n : ℕ} {g : SL(n, ℝ)} :
    g ∈ specialOrthogonalSubgroup n ↔ g.1 ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ :=
  ⟨fun hg ↦ ⟨mem_specialOrthogonalSubgroup_iff.mp hg, g.2⟩,
    fun hg ↦ mem_specialOrthogonalSubgroup_iff.mpr hg.1⟩

/-- Embeds a matrix `R ∈ SO(n)` as an element of `SL(n, ℝ)`. -/
def mkSpecialOrthogonalSL {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) : SL(n, ℝ) := ⟨R, hR.2⟩

/-- Every element constructed by `mkSpecialOrthogonalSL` lies in `specialOrthogonalSubgroup n`. -/
theorem mkSpecialOrthogonalSL_mem {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    mkSpecialOrthogonalSL R hR ∈ specialOrthogonalSubgroup n :=
  mem_specialOrthogonalSubgroup_iff.mpr hR.1

/-- `mkSpecialOrthogonalSL` maps the identity matrix to `1 : SL(n, ℝ)`. -/
theorem mkSpecialOrthogonalSL_one (n : ℕ) :
    mkSpecialOrthogonalSL (1 : Matrix (Fin n) (Fin n) ℝ) ⟨one_mem _, Matrix.det_one⟩ = 1 := rfl

/-- `mkSpecialOrthogonalSL` respects matrix multiplication. -/
theorem mkSpecialOrthogonalSL_mul {n : ℕ} {R₁ R₂ : Matrix (Fin n) (Fin n) ℝ}
    (h₁ : R₁ ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (h₂ : R₂ ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    mkSpecialOrthogonalSL R₁ h₁ * mkSpecialOrthogonalSL R₂ h₂ =
      mkSpecialOrthogonalSL (R₁ * R₂) (mul_mem h₁ h₂) := rfl

/-- For `g ∈ specialOrthogonalSubgroup n`, the matrix of `g⁻¹` equals the transpose `g.1ᵀ`. -/
theorem coe_inv_eq_transpose_of_mem_specialOrthogonalSubgroup {n : ℕ} {g : SL(n, ℝ)}
    (hg : g ∈ specialOrthogonalSubgroup n) : (g⁻¹).1 = g.1ᵀ :=
  val_inv_eq_of_mul_eq_one g
    ((Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp (mem_specialOrthogonalSubgroup_iff.mp hg))

/-- Left multiplication by `g ∈ specialOrthogonalSubgroup n` preserves the Euclidean norm. -/
theorem norm_mulVec_of_mem_specialOrthogonalSubgroup {n : ℕ} {g : SL(n, ℝ)}
    (hg : g ∈ specialOrthogonalSubgroup n) (v : EuclideanSpace ℝ (Fin n)) :
    ‖WithLp.toLp 2 (g.1 *ᵥ v.ofLp)‖ = ‖v‖ := by
  have horth : g.1ᵀ * g.1 = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp (mem_specialOrthogonalSubgroup_iff.mp hg)
  have hsq : ‖WithLp.toLp 2 (g.1 *ᵥ v.ofLp)‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    change (g.1 *ᵥ v.ofLp) ⬝ᵥ (g.1 *ᵥ v.ofLp) = v.ofLp ⬝ᵥ v.ofLp
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, horth, Matrix.vecMul_one]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Every column of `g ∈ specialOrthogonalSubgroup n` has unit Euclidean norm. -/
theorem col_norm_eq_one_of_mem_specialOrthogonalSubgroup {n : ℕ} {g : SL(n, ℝ)}
    (hg : g ∈ specialOrthogonalSubgroup n) (j : Fin n) :
    ‖WithLp.toLp 2 (fun i ↦ g.1 i j)‖ = 1 := by
  have horth : g.1ᵀ * g.1 = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp (mem_specialOrthogonalSubgroup_iff.mp hg)
  have hjj : (g.1ᵀ * g.1) j j = 1 := by rw [horth, Matrix.one_apply_eq]
  have hsq : ‖WithLp.toLp 2 (fun i ↦ g.1 i j)‖ ^ 2 = 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, one_pow]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    simpa only [Matrix.mul_apply, Matrix.transpose_apply] using hjj
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- The special positive diagonal subgroup `A` of `SL(n, ℝ)`. -/
def specialPosDiagSubgroup (n : ℕ) : Subgroup SL(n, ℝ) where
  carrier := {g | ∃ d : Fin n → ℝ, (∀ i, 0 < d i) ∧ (∏ i, d i = 1) ∧ g.1 = Matrix.diagonal d}
  one_mem' := ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, Finset.prod_const_one, Matrix.diagonal_one.symm⟩
  mul_mem' {a b} ha hb := by
    obtain ⟨d₁, hd₁, hp₁, ha_eq⟩ := ha
    obtain ⟨d₂, hd₂, hp₂, hb_eq⟩ := hb
    refine ⟨fun i ↦ d₁ i * d₂ i, fun i ↦ mul_pos (hd₁ i) (hd₂ i), ?_, ?_⟩
    · rw [Finset.prod_mul_distrib, hp₁, hp₂, mul_one]
    · change a.1 * b.1 = Matrix.diagonal (fun i ↦ d₁ i * d₂ i)
      rw [ha_eq, hb_eq, Matrix.diagonal_mul_diagonal]
  inv_mem' {g} hg := by
    obtain ⟨d, hd, hp, hg_eq⟩ := hg
    refine ⟨fun i ↦ (d i)⁻¹, fun i ↦ inv_pos.mpr (hd i), ?_, ?_⟩
    · rw [Finset.prod_inv_distrib, hp, inv_one]
    · refine val_inv_eq_of_mul_eq_one g ?_
      rw [hg_eq]
      exact diagonal_inv_mul_diagonal hd

/-- Membership in `specialPosDiagSubgroup n` via a positive unit-product diagonal vector `d`. -/
@[scoped simp] theorem mem_specialPosDiagSubgroup_iff {n : ℕ} {g : SL(n, ℝ)} :
    g ∈ specialPosDiagSubgroup n ↔
      ∃ d : Fin n → ℝ, (∀ i, 0 < d i) ∧ (∏ i, d i = 1) ∧ g.1 = Matrix.diagonal d := by rfl

/-- Constructs an element of `SL(n, ℝ)` from `d > 0` with `∏ i, d i = 1`. -/
def mkPosDiagSL {n : ℕ} (d : Fin n → ℝ) (hd : ∀ i, 0 < d i) (hprod : ∏ i, d i = 1) : SL(n, ℝ) :=
  ⟨Matrix.diagonal d, by
    have hne : ∏ i, d i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hd i).ne'
    rw [Matrix.det_diagonal]
    exact mul_left_cancel₀ hne (by rw [hprod, mul_one])⟩

/-- Every element constructed by `mkPosDiagSL` belongs to `specialPosDiagSubgroup n`. -/
theorem mkPosDiagSL_mem {n : ℕ} (d : Fin n → ℝ) (hd : ∀ i, 0 < d i) (hprod : ∏ i, d i = 1) :
    mkPosDiagSL d hd hprod ∈ specialPosDiagSubgroup n := ⟨d, hd, hprod, rfl⟩

/-- `mkPosDiagSL` sends the all-ones vector to `1 : SL(n, ℝ)`. -/
theorem mkPosDiagSL_one (n : ℕ) :
    mkPosDiagSL (fun _ : Fin n ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) Finset.prod_const_one = 1 :=
  Subtype.ext Matrix.diagonal_one

/-- `mkPosDiagSL` converts pointwise products into group multiplication in `SL(n, ℝ)`. -/
theorem mkPosDiagSL_mul {n : ℕ} {d₁ d₂ : Fin n → ℝ}
    (hd₁ : ∀ i, 0 < d₁ i) (hp₁ : ∏ i, d₁ i = 1) (hd₂ : ∀ i, 0 < d₂ i) (hp₂ : ∏ i, d₂ i = 1) :
    mkPosDiagSL d₁ hd₁ hp₁ * mkPosDiagSL d₂ hd₂ hp₂ =
      mkPosDiagSL (fun i ↦ d₁ i * d₂ i) (fun i ↦ mul_pos (hd₁ i) (hd₂ i))
        (by rw [Finset.prod_mul_distrib, hp₁, hp₂, mul_one]) :=
  Subtype.ext (Matrix.diagonal_mul_diagonal d₁ d₂)

/-- `mkPosDiagSL` converts pointwise inverses into group inversion in `SL(n, ℝ)`. -/
theorem mkPosDiagSL_inv {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) (hprod : ∏ i, d i = 1) :
    (mkPosDiagSL d hd hprod)⁻¹ =
      mkPosDiagSL (fun i ↦ (d i)⁻¹) (fun i ↦ inv_pos.mpr (hd i))
        (by rw [Finset.prod_inv_distrib, hprod, inv_one]) :=
  Subtype.ext (val_inv_eq_of_mul_eq_one (mkPosDiagSL d hd hprod) (diagonal_inv_mul_diagonal hd))

/-- Every diagonal entry of `g ∈ specialPosDiagSubgroup n` is strictly positive. -/
theorem diag_pos_of_mem_specialPosDiagSubgroup {n : ℕ} {g : SL(n, ℝ)}
    (hg : g ∈ specialPosDiagSubgroup n) (i : Fin n) : 0 < g.1.diag i := by
  obtain ⟨d, hd, _, hg_eq⟩ := mem_specialPosDiagSubgroup_iff.mp hg
  rw [hg_eq, Matrix.diag_diagonal]
  exact hd i

/-- The diagonal entries of `g ∈ specialPosDiagSubgroup n` multiply to `1`. -/
theorem prod_diag_eq_one_of_mem_specialPosDiagSubgroup {n : ℕ} {g : SL(n, ℝ)}
    (hg : g ∈ specialPosDiagSubgroup n) : ∏ i, g.1.diag i = 1 := by
  obtain ⟨d, _, hprod, hg_eq⟩ := mem_specialPosDiagSubgroup_iff.mp hg
  rw [hg_eq, Matrix.diag_diagonal]
  exact hprod

/-- Every `g ∈ specialPosDiagSubgroup n` equals `Matrix.diagonal g.1.diag`. -/
theorem coe_eq_diagonal_diag_of_mem_specialPosDiagSubgroup {n : ℕ} {g : SL(n, ℝ)}
    (hg : g ∈ specialPosDiagSubgroup n) : g.1 = Matrix.diagonal g.1.diag := by
  obtain ⟨d, _, _, hg_eq⟩ := mem_specialPosDiagSubgroup_iff.mp hg
  rw [hg_eq, Matrix.diag_diagonal]

/-- Intrinsic characterization of `specialPosDiagSubgroup n` via `g.1.diag`. -/
theorem mem_specialPosDiagSubgroup_iff_diag {n : ℕ} {g : SL(n, ℝ)} :
    g ∈ specialPosDiagSubgroup n ↔
      (∀ i, 0 < g.1.diag i) ∧ g.1 = Matrix.diagonal g.1.diag := by
  refine ⟨fun hg ↦ ⟨diag_pos_of_mem_specialPosDiagSubgroup hg,
    coe_eq_diagonal_diag_of_mem_specialPosDiagSubgroup hg⟩, ?_⟩
  rintro ⟨hpos, hdiag⟩
  refine ⟨g.1.diag, hpos, ?_, hdiag⟩
  have hdet : g.1.det = 1 := g.2
  rw [hdiag, Matrix.det_diagonal] at hdet
  exact hdet

/-- Reconstructing `g ∈ specialPosDiagSubgroup n` from `g.1.diag` via `mkPosDiagSL` recovers `g`. -/
theorem mkPosDiagSL_diag_of_mem {n : ℕ} {g : SL(n, ℝ)} (hg : g ∈ specialPosDiagSubgroup n) :
    mkPosDiagSL g.1.diag (diag_pos_of_mem_specialPosDiagSubgroup hg)
      (prod_diag_eq_one_of_mem_specialPosDiagSubgroup hg) = g :=
  Subtype.ext (coe_eq_diagonal_diag_of_mem_specialPosDiagSubgroup hg).symm

/-- The positive diagonal subgroup `specialPosDiagSubgroup n` is abelian. -/
theorem specialPosDiagSubgroup_mul_comm {n : ℕ} {a₁ a₂ : SL(n, ℝ)}
    (ha₁ : a₁ ∈ specialPosDiagSubgroup n) (ha₂ : a₂ ∈ specialPosDiagSubgroup n) :
    a₁ * a₂ = a₂ * a₁ := by
  apply Subtype.ext
  change a₁.1 * a₂.1 = a₂.1 * a₁.1
  rw [coe_eq_diagonal_diag_of_mem_specialPosDiagSubgroup ha₁,
    coe_eq_diagonal_diag_of_mem_specialPosDiagSubgroup ha₂,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  exact mul_comm _ _

/-- The special unipotent subgroup `N` of `SL(n, ℝ)` of unipotent upper-triangular matrices. -/
def specialUnipotentSubgroup (n : ℕ) : Subgroup SL(n, ℝ) where
  carrier := {g | g.1.IsUnipotentUpperTriangular}
  one_mem' := Matrix.isUnipotentUpperTriangular_one
  mul_mem' {a b} ha hb := ha.mul hb
  inv_mem' {g} hg := by
    rw [Set.mem_ofPred_eq, val_inv_eq_of_mul_eq_one g (Matrix.nonsing_inv_mul g.1 hg.isUnit_det)]
    exact hg.inv

/-- Membership in `specialUnipotentSubgroup n` reduces to `g.1.IsUnipotentUpperTriangular`. -/
@[scoped simp] theorem mem_specialUnipotentSubgroup_iff {n : ℕ} {g : SL(n, ℝ)} :
    g ∈ specialUnipotentSubgroup n ↔ g.1.IsUnipotentUpperTriangular := by rfl

/-- For `u ∈ specialUnipotentSubgroup n`, `(u⁻¹).1` coincides with the matrix inverse `(u.1)⁻¹`. -/
theorem coe_inv_eq_inv_of_mem_specialUnipotentSubgroup {n : ℕ} {u : SL(n, ℝ)}
    (hu : u ∈ specialUnipotentSubgroup n) : (u⁻¹).1 = (u.1)⁻¹ :=
  val_inv_eq_of_mul_eq_one u
    (Matrix.nonsing_inv_mul u.1 (mem_specialUnipotentSubgroup_iff.mp hu).isUnit_det)

/-- Constructs an element of `SL(n, ℝ)` from a unipotent upper-triangular matrix `Z`. -/
def mkUnipotentSL {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℝ)
    (hZ : Z.IsUnipotentUpperTriangular) : SL(n, ℝ) := ⟨Z, hZ.det_eq_one⟩

/-- Every element constructed by `mkUnipotentSL` belongs to `specialUnipotentSubgroup n`. -/
theorem mkUnipotentSL_mem {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℝ)
    (hZ : Z.IsUnipotentUpperTriangular) : mkUnipotentSL Z hZ ∈ specialUnipotentSubgroup n := hZ

/-- `mkUnipotentSL` sends the identity matrix to `1 : SL(n, ℝ)`. -/
theorem mkUnipotentSL_one (n : ℕ) :
    mkUnipotentSL (1 : Matrix (Fin n) (Fin n) ℝ) Matrix.isUnipotentUpperTriangular_one = 1 := rfl

/-- `mkUnipotentSL` respects matrix multiplication. -/
theorem mkUnipotentSL_mul {n : ℕ} {Z₁ Z₂ : Matrix (Fin n) (Fin n) ℝ}
    (h₁ : Z₁.IsUnipotentUpperTriangular) (h₂ : Z₂.IsUnipotentUpperTriangular) :
    mkUnipotentSL Z₁ h₁ * mkUnipotentSL Z₂ h₂ = mkUnipotentSL (Z₁ * Z₂) (h₁.mul h₂) := rfl

/-- `mkUnipotentSL` respects matrix inversion. -/
theorem mkUnipotentSL_inv {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℝ}
    (hZ : Z.IsUnipotentUpperTriangular) :
    (mkUnipotentSL Z hZ)⁻¹ = mkUnipotentSL Z⁻¹ hZ.inv :=
  Subtype.ext (coe_inv_eq_inv_of_mem_specialUnipotentSubgroup hZ)

/-- The special orthogonal subgroup `K` and positive diagonal subgroup `A` intersect trivially. -/
theorem specialOrthogonalSubgroup_inf_specialPosDiagSubgroup (n : ℕ) :
    specialOrthogonalSubgroup n ⊓ specialPosDiagSubgroup n = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  obtain ⟨hK, d, hd, _, hg_eq⟩ := hg
  have horth : g.1ᵀ * g.1 = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp (mem_specialOrthogonalSubgroup_iff.mp hK)
  have hd_one : d = fun _ ↦ 1 := by
    ext i
    have hii : (g.1ᵀ * g.1) i i = 1 := by rw [horth, Matrix.one_apply_eq]
    rw [hg_eq, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply_eq] at hii
    have hpos : 0 < d i := hd i
    nlinarith
  apply Subtype.ext
  rw [hg_eq, hd_one]
  exact Matrix.diagonal_one

/-- The positive diagonal subgroup `A` and unipotent subgroup `N` intersect trivially. -/
theorem specialPosDiagSubgroup_inf_specialUnipotentSubgroup (n : ℕ) :
    specialPosDiagSubgroup n ⊓ specialUnipotentSubgroup n = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  obtain ⟨⟨d, _, _, hg_eq⟩, hN⟩ := hg
  have hd_one : d = fun _ ↦ 1 := by
    ext i
    have hii : g.1 i i = 1 := (mem_specialUnipotentSubgroup_iff.mp hN).apply_diag i
    rw [hg_eq, Matrix.diagonal_apply_eq] at hii
    exact hii
  apply Subtype.ext
  rw [hg_eq, hd_one]
  exact Matrix.diagonal_one

/-- The special orthogonal subgroup `K` and unipotent subgroup `N` intersect trivially. -/
theorem specialOrthogonalSubgroup_inf_specialUnipotentSubgroup (n : ℕ) :
    specialOrthogonalSubgroup n ⊓ specialUnipotentSubgroup n = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  obtain ⟨hK, hN⟩ := hg
  have h1 : Matrix.IsIwasawaDecomposition g.1 g.1 (fun _ ↦ 1) 1 := by
    rw [Matrix.isIwasawaDecomposition_def]
    refine ⟨mem_specialOrthogonalSubgroup_iff.mp hK, fun _ ↦ zero_lt_one,
      Matrix.isUnipotentUpperTriangular_one, ?_⟩
    rw [Matrix.diagonal_one, Matrix.mul_one, Matrix.mul_one]
  have h2 : Matrix.IsIwasawaDecomposition g.1 1 (fun _ ↦ 1) g.1 := by
    rw [Matrix.isIwasawaDecomposition_def]
    refine ⟨one_mem _, fun _ ↦ zero_lt_one, mem_specialUnipotentSubgroup_iff.mp hN, ?_⟩
    rw [Matrix.diagonal_one, Matrix.one_mul, Matrix.one_mul]
  exact Subtype.ext (h1.eq_of_isIwasawaDecomposition h2).1

end Subgroups

/-! ### 2. Constructive `KAN` decomposition and equivariance on `SL(n, ℝ)` -/

section KANDecomposition

/-- Group-level Iwasawa (`KAN`) decomposition predicate on `SL(n, ℝ)`. -/
def IsSLIwasawaDecomp {n : ℕ} (g k a u : SL(n, ℝ)) : Prop :=
  k ∈ specialOrthogonalSubgroup n ∧ a ∈ specialPosDiagSubgroup n ∧
    u ∈ specialUnipotentSubgroup n ∧ g = k * a * u

/-- Definitional expansion of `IsSLIwasawaDecomp`. -/
theorem isSLIwasawaDecomp_def {n : ℕ} (g k a u : SL(n, ℝ)) :
    IsSLIwasawaDecomp g k a u ↔
      k ∈ specialOrthogonalSubgroup n ∧ a ∈ specialPosDiagSubgroup n ∧
        u ∈ specialUnipotentSubgroup n ∧ g = k * a * u := Iff.rfl

/-- The identity element `1 : SL(n, ℝ)` has the trivial Iwasawa decomposition `(1, 1, 1)`. -/
theorem IsSLIwasawaDecomp.one (n : ℕ) : IsSLIwasawaDecomp (1 : SL(n, ℝ)) 1 1 1 :=
  ⟨one_mem _, one_mem _, one_mem _, by rw [mul_one, mul_one]⟩

/-- Every `SL(n, ℝ)` Iwasawa decomposition induces a `Matrix.IsIwasawaDecomposition`. -/
theorem IsSLIwasawaDecomp.toIsIwasawaDecomposition {n : ℕ} {g k a u : SL(n, ℝ)}
    (h : IsSLIwasawaDecomp g k a u) :
    Matrix.IsIwasawaDecomposition g.1 k.1 a.1.diag u.1 := by
  rw [Matrix.isIwasawaDecomposition_def]
  refine ⟨mem_specialOrthogonalSubgroup_iff.mp h.1,
    diag_pos_of_mem_specialPosDiagSubgroup h.2.1,
    mem_specialUnipotentSubgroup_iff.mp h.2.2.1, ?_⟩
  have hg_val : g.1 = k.1 * a.1 * u.1 := congrArg Subtype.val h.2.2.2
  rw [hg_val]
  congr 2
  exact coe_eq_diagonal_diag_of_mem_specialPosDiagSubgroup h.2.1

/-- Canonical Gram–Schmidt `Matrix.IsIwasawaDecomposition` of `g.1`. -/
theorem isIwasawaDecomposition_coe {n : ℕ} (g : SL(n, ℝ)) :
    Matrix.IsIwasawaDecomposition g.1 (Matrix.iwasawaOrthogonal g.1)
      (Matrix.iwasawaDiag g.1) (Matrix.iwasawaUnipotent g.1) :=
  Matrix.isIwasawaDecomposition_of_isUnit_det (g.2.symm ▸ isUnit_one)

/-- Constructive `K`-projection `SL(n, ℝ) → SL(n, ℝ)` into `specialOrthogonalSubgroup n`. -/
noncomputable def slIwasawaK {n : ℕ} (g : SL(n, ℝ)) : SL(n, ℝ) :=
  mkSpecialOrthogonalSL (Matrix.iwasawaOrthogonal g.1)
    ((isIwasawaDecomposition_coe g).mem_specialOrthogonalGroup_of_det_pos
      (g.2.symm ▸ zero_lt_one))

/-- Constructive positive diagonal vector `Fin n → ℝ` of `g : SL(n, ℝ)`. -/
noncomputable def slIwasawaDiag {n : ℕ} (g : SL(n, ℝ)) : Fin n → ℝ := Matrix.iwasawaDiag g.1

/-- Every entry of `slIwasawaDiag g` is strictly positive. -/
theorem slIwasawaDiag_pos {n : ℕ} (g : SL(n, ℝ)) (i : Fin n) : 0 < slIwasawaDiag g i :=
  (isIwasawaDecomposition_coe g).diag_pos i

/-- The entries of `slIwasawaDiag g` multiply to `1`. -/
theorem slIwasawaDiag_prod {n : ℕ} (g : SL(n, ℝ)) : ∏ i, slIwasawaDiag g i = 1 :=
  (isIwasawaDecomposition_coe g).prod_diag_eq_one_of_det_eq_one g.2

/-- Constructive `A`-projection `SL(n, ℝ) → SL(n, ℝ)` into `specialPosDiagSubgroup n`. -/
noncomputable def slIwasawaA {n : ℕ} (g : SL(n, ℝ)) : SL(n, ℝ) :=
  mkPosDiagSL (slIwasawaDiag g) (slIwasawaDiag_pos g) (slIwasawaDiag_prod g)

/-- Constructive `N`-projection `SL(n, ℝ) → SL(n, ℝ)` into `specialUnipotentSubgroup n`. -/
noncomputable def slIwasawaN {n : ℕ} (g : SL(n, ℝ)) : SL(n, ℝ) :=
  mkUnipotentSL (Matrix.iwasawaUnipotent g.1) (isIwasawaDecomposition_coe g).unipotent

/-- `slIwasawaK g` belongs to `specialOrthogonalSubgroup n`. -/
theorem slIwasawaK_mem {n : ℕ} (g : SL(n, ℝ)) : slIwasawaK g ∈ specialOrthogonalSubgroup n :=
  mkSpecialOrthogonalSL_mem _ _

/-- The diagonal of `(slIwasawaA g).1` recovers `slIwasawaDiag g`. -/
theorem diag_slIwasawaA {n : ℕ} (g : SL(n, ℝ)) : (slIwasawaA g).1.diag = slIwasawaDiag g :=
  Matrix.diag_diagonal (slIwasawaDiag g)

/-- `slIwasawaA g` belongs to `specialPosDiagSubgroup n`. -/
theorem slIwasawaA_mem {n : ℕ} (g : SL(n, ℝ)) : slIwasawaA g ∈ specialPosDiagSubgroup n :=
  mkPosDiagSL_mem _ _ _

/-- `slIwasawaN g` belongs to `specialUnipotentSubgroup n`. -/
theorem slIwasawaN_mem {n : ℕ} (g : SL(n, ℝ)) : slIwasawaN g ∈ specialUnipotentSubgroup n :=
  mkUnipotentSL_mem _ _

/-- Every `g : SL(n, ℝ)` equals `slIwasawaK g * slIwasawaA g * slIwasawaN g`. -/
theorem slIwasawa_eq_mul {n : ℕ} (g : SL(n, ℝ)) :
    g = slIwasawaK g * slIwasawaA g * slIwasawaN g :=
  Subtype.ext (isIwasawaDecomposition_coe g).eq_mul

/-- **Existence of the `SL(n, ℝ)` Iwasawa decomposition**: the canonical triple
`(slIwasawaK g, slIwasawaA g, slIwasawaN g)` is a special Iwasawa decomposition of `g`. -/
theorem isSLIwasawaDecomp_canonical {n : ℕ} (g : SL(n, ℝ)) :
    IsSLIwasawaDecomp g (slIwasawaK g) (slIwasawaA g) (slIwasawaN g) :=
  ⟨slIwasawaK_mem g, slIwasawaA_mem g, slIwasawaN_mem g, slIwasawa_eq_mul g⟩

/-- **Uniqueness of the `SL(n, ℝ)` Iwasawa decomposition**: any two special Iwasawa decompositions
of the same `g : SL(n, ℝ)` coincide componentwise. -/
theorem IsSLIwasawaDecomp.eq_of_isSLIwasawaDecomp {n : ℕ} {g k₁ a₁ u₁ k₂ a₂ u₂ : SL(n, ℝ)}
    (h₁ : IsSLIwasawaDecomp g k₁ a₁ u₁) (h₂ : IsSLIwasawaDecomp g k₂ a₂ u₂) :
    k₁ = k₂ ∧ a₁ = a₂ ∧ u₁ = u₂ := by
  obtain ⟨hk, hd, hu⟩ := h₁.toIsIwasawaDecomposition.eq_of_isIwasawaDecomposition
    h₂.toIsIwasawaDecomposition
  refine ⟨Subtype.ext hk, Subtype.ext ?_, Subtype.ext hu⟩
  rw [coe_eq_diagonal_diag_of_mem_specialPosDiagSubgroup h₁.2.1,
    coe_eq_diagonal_diag_of_mem_specialPosDiagSubgroup h₂.2.1, hd]

/-- Every special Iwasawa decomposition of `g` equals the canonical triple of `g`. -/
theorem IsSLIwasawaDecomp.eq_canonical {n : ℕ} {g k a u : SL(n, ℝ)}
    (h : IsSLIwasawaDecomp g k a u) :
    k = slIwasawaK g ∧ a = slIwasawaA g ∧ u = slIwasawaN g :=
  h.eq_of_isSLIwasawaDecomp (isSLIwasawaDecomp_canonical g)

/-- The `K`-projection of `1 : SL(n, ℝ)` is `1`. -/
@[scoped simp] theorem slIwasawaK_one (n : ℕ) : slIwasawaK (1 : SL(n, ℝ)) = 1 :=
  ((IsSLIwasawaDecomp.one n).eq_canonical).1.symm

/-- The `A`-projection of `1 : SL(n, ℝ)` is `1`. -/
@[scoped simp] theorem slIwasawaA_one (n : ℕ) : slIwasawaA (1 : SL(n, ℝ)) = 1 :=
  ((IsSLIwasawaDecomp.one n).eq_canonical).2.1.symm

/-- The positive diagonal vector of `1 : SL(n, ℝ)` is `fun _ ↦ 1`. -/
@[scoped simp] theorem slIwasawaDiag_one (n : ℕ) : slIwasawaDiag (1 : SL(n, ℝ)) = fun _ ↦ 1 := by
  rw [← diag_slIwasawaA, slIwasawaA_one]
  exact Matrix.diag_one

/-- The `N`-projection of `1 : SL(n, ℝ)` is `1`. -/
@[scoped simp] theorem slIwasawaN_one (n : ℕ) : slIwasawaN (1 : SL(n, ℝ)) = 1 :=
  ((IsSLIwasawaDecomp.one n).eq_canonical).2.2.symm

/-- Left-multiplying `g` by `k ∈ specialOrthogonalSubgroup n` shifts only the `K`-factor. -/
theorem isSLIwasawaDecomp_mul_left {n : ℕ} {k : SL(n, ℝ)} (hk : k ∈ specialOrthogonalSubgroup n)
    (g : SL(n, ℝ)) :
    IsSLIwasawaDecomp (k * g) (k * slIwasawaK g) (slIwasawaA g) (slIwasawaN g) := by
  refine ⟨mul_mem hk (slIwasawaK_mem g), slIwasawaA_mem g, slIwasawaN_mem g, ?_⟩
  conv_lhs => rw [slIwasawa_eq_mul g]
  simp only [mul_assoc]

/-- Left-orthogonal equivariance: `slIwasawaK (k * g) = k * slIwasawaK g`. -/
theorem slIwasawaK_mul_left {n : ℕ} {k : SL(n, ℝ)} (hk : k ∈ specialOrthogonalSubgroup n)
    (g : SL(n, ℝ)) : slIwasawaK (k * g) = k * slIwasawaK g :=
  ((isSLIwasawaDecomp_mul_left hk g).eq_canonical).1.symm

/-- Left-orthogonal invariance: `slIwasawaA (k * g) = slIwasawaA g`. -/
theorem slIwasawaA_mul_left {n : ℕ} {k : SL(n, ℝ)} (hk : k ∈ specialOrthogonalSubgroup n)
    (g : SL(n, ℝ)) : slIwasawaA (k * g) = slIwasawaA g :=
  ((isSLIwasawaDecomp_mul_left hk g).eq_canonical).2.1.symm

/-- Left-orthogonal invariance: `slIwasawaDiag (k * g) = slIwasawaDiag g`. -/
theorem slIwasawaDiag_mul_left {n : ℕ} {k : SL(n, ℝ)} (hk : k ∈ specialOrthogonalSubgroup n)
    (g : SL(n, ℝ)) : slIwasawaDiag (k * g) = slIwasawaDiag g := by
  rw [← diag_slIwasawaA, slIwasawaA_mul_left hk g, diag_slIwasawaA]

/-- Left-orthogonal invariance: `slIwasawaN (k * g) = slIwasawaN g`. -/
theorem slIwasawaN_mul_left {n : ℕ} {k : SL(n, ℝ)} (hk : k ∈ specialOrthogonalSubgroup n)
    (g : SL(n, ℝ)) : slIwasawaN (k * g) = slIwasawaN g :=
  ((isSLIwasawaDecomp_mul_left hk g).eq_canonical).2.2.symm

/-- Right-multiplying `g` by `u ∈ specialUnipotentSubgroup n` shifts only the `N`-factor. -/
theorem isSLIwasawaDecomp_mul_right {n : ℕ} (g : SL(n, ℝ)) {u : SL(n, ℝ)}
    (hu : u ∈ specialUnipotentSubgroup n) :
    IsSLIwasawaDecomp (g * u) (slIwasawaK g) (slIwasawaA g) (slIwasawaN g * u) := by
  refine ⟨slIwasawaK_mem g, slIwasawaA_mem g, mul_mem (slIwasawaN_mem g) hu, ?_⟩
  conv_lhs => rw [slIwasawa_eq_mul g]
  simp only [mul_assoc]

/-- Right-unipotent invariance: `slIwasawaK (g * u) = slIwasawaK g`. -/
theorem slIwasawaK_mul_right {n : ℕ} (g : SL(n, ℝ)) {u : SL(n, ℝ)}
    (hu : u ∈ specialUnipotentSubgroup n) : slIwasawaK (g * u) = slIwasawaK g :=
  ((isSLIwasawaDecomp_mul_right g hu).eq_canonical).1.symm

/-- Right-unipotent invariance: `slIwasawaA (g * u) = slIwasawaA g`. -/
theorem slIwasawaA_mul_right {n : ℕ} (g : SL(n, ℝ)) {u : SL(n, ℝ)}
    (hu : u ∈ specialUnipotentSubgroup n) : slIwasawaA (g * u) = slIwasawaA g :=
  ((isSLIwasawaDecomp_mul_right g hu).eq_canonical).2.1.symm

/-- Right-unipotent invariance: `slIwasawaDiag (g * u) = slIwasawaDiag g`. -/
theorem slIwasawaDiag_mul_right {n : ℕ} (g : SL(n, ℝ)) {u : SL(n, ℝ)}
    (hu : u ∈ specialUnipotentSubgroup n) : slIwasawaDiag (g * u) = slIwasawaDiag g := by
  rw [← diag_slIwasawaA, slIwasawaA_mul_right g hu, diag_slIwasawaA]

/-- Right-unipotent equivariance: `slIwasawaN (g * u) = slIwasawaN g * u`. -/
theorem slIwasawaN_mul_right {n : ℕ} (g : SL(n, ℝ)) {u : SL(n, ℝ)}
    (hu : u ∈ specialUnipotentSubgroup n) : slIwasawaN (g * u) = slIwasawaN g * u :=
  ((isSLIwasawaDecomp_mul_right g hu).eq_canonical).2.2.symm

/-- Canonical Iwasawa projections of `k ∈ specialOrthogonalSubgroup n`. -/
theorem slIwasawa_of_mem_specialOrthogonalSubgroup {n : ℕ} {k : SL(n, ℝ)}
    (hk : k ∈ specialOrthogonalSubgroup n) :
    slIwasawaK k = k ∧ slIwasawaA k = 1 ∧ slIwasawaN k = 1 := by
  obtain ⟨h1, h2, h3⟩ := IsSLIwasawaDecomp.eq_canonical
    ⟨hk, one_mem _, one_mem _, by rw [mul_one, mul_one]⟩
  exact ⟨h1.symm, h2.symm, h3.symm⟩

/-- Canonical Iwasawa projections of `a ∈ specialPosDiagSubgroup n`. -/
theorem slIwasawa_of_mem_specialPosDiagSubgroup {n : ℕ} {a : SL(n, ℝ)}
    (ha : a ∈ specialPosDiagSubgroup n) :
    slIwasawaK a = 1 ∧ slIwasawaA a = a ∧ slIwasawaN a = 1 := by
  obtain ⟨h1, h2, h3⟩ := IsSLIwasawaDecomp.eq_canonical
    ⟨one_mem _, ha, one_mem _, by rw [one_mul, mul_one]⟩
  exact ⟨h1.symm, h2.symm, h3.symm⟩

/-- Canonical Iwasawa projections of `u ∈ specialUnipotentSubgroup n`. -/
theorem slIwasawa_of_mem_specialUnipotentSubgroup {n : ℕ} {u : SL(n, ℝ)}
    (hu : u ∈ specialUnipotentSubgroup n) :
    slIwasawaK u = 1 ∧ slIwasawaA u = 1 ∧ slIwasawaN u = u := by
  obtain ⟨h1, h2, h3⟩ := IsSLIwasawaDecomp.eq_canonical
    ⟨one_mem _, one_mem _, hu, by rw [mul_one, one_mul]⟩
  exact ⟨h1.symm, h2.symm, h3.symm⟩

end KANDecomposition
/-! ### 3. Leading Gram minors, first-column norm, and root conjugation -/
section GramAndRootConjugation

/-- Leading `k × k` Gram minor identity on `SL(n, ℝ)`. -/
theorem gram_submatrix_det_eq_prod_sq {n k : ℕ} (g : SL(n, ℝ)) (hk : k ≤ n) :
    ((g.1ᵀ * g.1).submatrix (Fin.castLE hk) (Fin.castLE hk)).det =
      ∏ i : Fin k, (slIwasawaDiag g (Fin.castLE hk i)) ^ 2 := by
  have hsub_eq : (g.1ᵀ * g.1).submatrix (Fin.castLE hk) (Fin.castLE hk) =
      Matrix.gram ℝ (fun j : Fin k ↦ WithLp.toLp 2 (fun i : Fin n ↦ g.1 i (Fin.castLE hk j))) := by
    ext a b
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.gram_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact mul_comm _ _
  rw [hsub_eq]
  exact (isIwasawaDecomposition_coe g).gram_leading_det hk

/-- Every leading `k × k` Gram minor of `g : SL(n, ℝ)` is strictly positive. -/
theorem gram_submatrix_det_pos {n k : ℕ} (g : SL(n, ℝ)) (hk : k ≤ n) :
    0 < ((g.1ᵀ * g.1).submatrix (Fin.castLE hk) (Fin.castLE hk)).det := by
  rw [gram_submatrix_det_eq_prod_sq g hk]
  exact Finset.prod_pos fun i _ ↦ sq_pos_of_pos (slIwasawaDiag_pos g (Fin.castLE hk i))

/-- For `0 < n`, column `0` of `g.1` equals `slIwasawaDiag g ⟨0, hn⟩` times column `0` of
`(slIwasawaK g).1`. -/
theorem first_col_eq_slIwasawaDiag_mul_slIwasawaK {n : ℕ} (g : SL(n, ℝ)) (hn : 0 < n)
    (i : Fin n) :
    g.1 i ⟨0, hn⟩ = slIwasawaDiag g ⟨0, hn⟩ * (slIwasawaK g).1 i ⟨0, hn⟩ := by
  let z0 : Fin n := ⟨0, hn⟩
  have hg_val : g.1 = (slIwasawaK g).1 * Matrix.diagonal (slIwasawaDiag g) * (slIwasawaN g).1 :=
    congrArg Subtype.val (slIwasawa_eq_mul g)
  have hN : (slIwasawaN g).1.IsUnipotentUpperTriangular :=
    mem_specialUnipotentSubgroup_iff.mp (slIwasawaN_mem g)
  rw [hg_val, Matrix.mul_apply, Finset.sum_eq_single z0]
  · rw [Matrix.mul_apply, Finset.sum_eq_single z0]
    · rw [Matrix.diagonal_apply_eq, hN.apply_diag z0, mul_one, mul_comm]
    · intro l _ hl
      rw [Matrix.diagonal_apply_ne _ hl, mul_zero]
    · intro hz
      exact absurd (Finset.mem_univ z0) hz
  · intro j _ hj
    have hz_lt : z0 < j := Nat.pos_of_ne_zero fun hval ↦ hj (Fin.ext hval)
    rw [hN.apply_of_lt hz_lt, mul_zero]
  · intro hz
    exact absurd (Finset.mem_univ z0) hz

/-- **First-column Euclidean norm identity**: for `0 < n`, the Euclidean norm of column `0` of
`g.1` equals `slIwasawaDiag g ⟨0, hn⟩`. -/
theorem first_col_norm_eq_slIwasawaDiag {n : ℕ} (g : SL(n, ℝ)) (hn : 0 < n) :
    ‖WithLp.toLp 2 (fun i : Fin n ↦ g.1 i ⟨0, hn⟩)‖ = slIwasawaDiag g ⟨0, hn⟩ := by
  have hgram := gram_submatrix_det_eq_prod_sq g hn
  rw [Matrix.det_fin_one, Fin.prod_univ_one] at hgram
  have hcast : Fin.castLE hn (0 : Fin 1) = ⟨0, hn⟩ := rfl
  rw [hcast] at hgram
  have hnorm_sq : ‖WithLp.toLp 2 (fun i : Fin n ↦ g.1 i ⟨0, hn⟩)‖ ^ 2 =
      ((g.1ᵀ * g.1).submatrix (Fin.castLE hn) (Fin.castLE hn)) 0 0 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.submatrix_apply,
      Matrix.mul_apply, Matrix.transpose_apply, hcast]
  rw [← hnorm_sq] at hgram
  exact (sq_eq_sq₀ (norm_nonneg _) (slIwasawaDiag_pos g ⟨0, hn⟩).le).mp hgram

/-- Conjugation by `mkPosDiagSL d hd hprod` scales entry `(i, j)` of `mkUnipotentSL Z hZ` by
`d i / d j`. -/
theorem conj_mkPosDiagSL_mkUnipotentSL_apply {n : ℕ} {d : Fin n → ℝ}
    (hd : ∀ i, 0 < d i) (hprod : ∏ i, d i = 1)
    {Z : Matrix (Fin n) (Fin n) ℝ} (hZ : Z.IsUnipotentUpperTriangular) (i j : Fin n) :
    (mkPosDiagSL d hd hprod * mkUnipotentSL Z hZ * (mkPosDiagSL d hd hprod)⁻¹).1 i j =
      (d i / d j) * Z i j := by
  rw [mkPosDiagSL_inv hd hprod]
  have hval : (mkPosDiagSL d hd hprod * mkUnipotentSL Z hZ *
      mkPosDiagSL (fun k ↦ (d k)⁻¹) (fun k ↦ inv_pos.mpr (hd k))
        (by rw [Finset.prod_inv_distrib, hprod, inv_one])).1 =
      (Matrix.diagonal d * Z) * Matrix.diagonal (fun k ↦ (d k)⁻¹) := rfl
  rw [hval, Matrix.mul_diagonal, Matrix.diagonal_mul, div_eq_mul_inv]
  ring

/-- Conjugating `mkUnipotentSL Z hZ` by `mkPosDiagSL d hd hprod` preserves unipotence. -/
theorem conj_mkPosDiagSL_mkUnipotentSL_mem {n : ℕ} {d : Fin n → ℝ}
    (hd : ∀ i, 0 < d i) (hprod : ∏ i, d i = 1)
    {Z : Matrix (Fin n) (Fin n) ℝ} (hZ : Z.IsUnipotentUpperTriangular) :
    mkPosDiagSL d hd hprod * mkUnipotentSL Z hZ * (mkPosDiagSL d hd hprod)⁻¹ ∈
      specialUnipotentSubgroup n := by
  rw [mem_specialUnipotentSubgroup_iff, Matrix.isUnipotentUpperTriangular_def]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · have hij' : j < i := hij
    rw [conj_mkPosDiagSL_mkUnipotentSL_apply hd hprod hZ i j, hZ.apply_of_lt hij', mul_zero]
  · rw [conj_mkPosDiagSL_mkUnipotentSL_apply hd hprod hZ i i, hZ.apply_diag i, mul_one,
      div_self (hd i).ne']

/-- `specialPosDiagSubgroup n` normalizes `specialUnipotentSubgroup n`. -/
theorem conj_mem_specialUnipotentSubgroup {n : ℕ} {a u : SL(n, ℝ)}
    (ha : a ∈ specialPosDiagSubgroup n) (hu : u ∈ specialUnipotentSubgroup n) :
    a * u * a⁻¹ ∈ specialUnipotentSubgroup n := by
  rw [← mkPosDiagSL_diag_of_mem ha]
  have hu' : u.1.IsUnipotentUpperTriangular := mem_specialUnipotentSubgroup_iff.mp hu
  have hu_eq : mkUnipotentSL u.1 hu' = u := rfl
  rw [← hu_eq]
  exact conj_mkPosDiagSL_mkUnipotentSL_mem _ _ hu'

/-- **Siegel root-contraction bound**: if `d r ≤ c * d s` whenever `r < s`, then for `i < j` the
`(i, j)` entry of the conjugate of `Z` by `mkPosDiagSL d` has magnitude at most `c * |Z i j|`. -/
theorem conj_mkPosDiagSL_mkUnipotentSL_abs_le {n : ℕ} {d : Fin n → ℝ}
    (hd : ∀ i, 0 < d i) (hprod : ∏ i, d i = 1)
    {Z : Matrix (Fin n) (Fin n) ℝ} (hZ : Z.IsUnipotentUpperTriangular)
    {c : ℝ} {i j : Fin n} (hc : ∀ r s, r < s → d r ≤ c * d s) (hij : i < j) :
    |(mkPosDiagSL d hd hprod * mkUnipotentSL Z hZ * (mkPosDiagSL d hd hprod)⁻¹).1 i j| ≤
      c * |Z i j| := by
  rw [conj_mkPosDiagSL_mkUnipotentSL_apply hd hprod hZ i j, abs_mul,
    abs_of_pos (div_pos (hd i) (hd j))]
  have hdiv : d i / d j ≤ c := (div_le_iff₀ (hd j)).mpr (hc i j hij)
  exact mul_le_mul_of_nonneg_right hdiv (abs_nonneg (Z i j))

end GramAndRootConjugation

/-! ### 4. Explicit witnesses in `SL(2, ℝ)` and `SL(3, ℝ)` and orientation sharpness -/

section WitnessesAndSharpness

private lemma forall_fin2 {P : Fin 2 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 := by
  refine ⟨fun h ↦ ⟨h 0, h 1⟩, ?_⟩
  rintro ⟨h0, h1⟩ i
  fin_cases i
  · exact h0
  · exact h1

private lemma forall_fin3 {P : Fin 3 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 := by
  refine ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, ?_⟩
  rintro ⟨h0, h1, h2⟩ i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private lemma matrix_ext_fin2 {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (h : (A 0 0 = B 0 0 ∧ A 0 1 = B 0 1) ∧ A 1 0 = B 1 0 ∧ A 1 1 = B 1 1) : A = B := by
  ext i j
  revert i j
  rw [forall_fin2, forall_fin2, forall_fin2]
  exact h

private lemma matrix_ext_fin3 {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (h : (A 0 0 = B 0 0 ∧ A 0 1 = B 0 1 ∧ A 0 2 = B 0 2) ∧
      (A 1 0 = B 1 0 ∧ A 1 1 = B 1 1 ∧ A 1 2 = B 1 2) ∧
      A 2 0 = B 2 0 ∧ A 2 1 = B 2 1 ∧ A 2 2 = B 2 2) : A = B := by
  ext i j
  revert i j
  rw [forall_fin3, forall_fin3, forall_fin3, forall_fin3]
  exact h

/-- Concrete modular matrix `[[3, 2], [4, 3]]` in `SL(2, ℝ)`. -/
def modularWitnessSL2 : SL(2, ℝ) := ⟨Matrix.of ![![3, 2], ![4, (3 : ℝ)]], by
  rw [Matrix.det_fin_two]
  norm_num⟩

/-- Explicit rational special Iwasawa decomposition of `modularWitnessSL2`. -/
theorem isSLIwasawaDecomp_modularWitnessSL2 :
    ∃ k a u : SL(2, ℝ),
      k.1 = Matrix.of ![![3 / 5, -4 / 5], ![4 / 5, (3 / 5 : ℝ)]] ∧
      a.1 = Matrix.diagonal ![5, (1 / 5 : ℝ)] ∧
      u.1 = Matrix.of ![![1, 18 / 25], ![0, (1 : ℝ)]] ∧
      IsSLIwasawaDecomp modularWitnessSL2 k a u := by
  let k : SL(2, ℝ) := ⟨Matrix.of ![![3 / 5, -4 / 5], ![4 / 5, (3 / 5 : ℝ)]], by
    rw [Matrix.det_fin_two]
    norm_num⟩
  let a : SL(2, ℝ) := mkPosDiagSL ![5, (1 / 5 : ℝ)]
    (by
      rw [forall_fin2]
      norm_num)
    (by
      rw [Fin.prod_univ_two]
      norm_num)
  let u : SL(2, ℝ) := mkUnipotentSL (Matrix.of ![![1, 18 / 25], ![0, (1 : ℝ)]]) (by
    rw [Matrix.isUnipotentUpperTriangular_def, forall_fin2]
    refine ⟨fun i j ↦ ?_, by norm_num⟩
    revert i j
    rw [forall_fin2, forall_fin2, forall_fin2]
    norm_num)
  refine ⟨k, a, u, rfl, rfl, rfl, ?_, mkPosDiagSL_mem _ _ _, mkUnipotentSL_mem _ _, ?_⟩
  · rw [mem_specialOrthogonalSubgroup_iff, Matrix.mem_orthogonalGroup_iff]
    apply matrix_ext_fin2
    norm_num [k, Matrix.mul_apply, Fin.sum_univ_two]
  · apply Subtype.ext
    change modularWitnessSL2.1 = k.1 * a.1 * u.1
    apply matrix_ext_fin2
    norm_num [modularWitnessSL2, k, a, u, mkPosDiagSL, mkUnipotentSL, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.vecMul_diagonal, Matrix.diagonal_apply]

/-- Exact evaluation of all four canonical Iwasawa projections on `modularWitnessSL2`. -/
theorem slIwasawa_modularWitnessSL2 :
    (slIwasawaK modularWitnessSL2).1 = Matrix.of ![![3 / 5, -4 / 5], ![4 / 5, (3 / 5 : ℝ)]] ∧
      slIwasawaDiag modularWitnessSL2 = ![5, (1 / 5 : ℝ)] ∧
      (slIwasawaA modularWitnessSL2).1 = Matrix.diagonal ![5, (1 / 5 : ℝ)] ∧
      (slIwasawaN modularWitnessSL2).1 = Matrix.of ![![1, 18 / 25], ![0, (1 : ℝ)]] := by
  obtain ⟨k, a, u, hk, ha, hu, hdecomp⟩ := isSLIwasawaDecomp_modularWitnessSL2
  obtain ⟨hK, hA, hN⟩ := hdecomp.eq_canonical
  refine ⟨by rw [← hK, hk], ?_, by rw [← hA, ha], by rw [← hN, hu]⟩
  rw [← diag_slIwasawaA, ← hA, ha]
  exact Matrix.diag_diagonal _

/-- The first column of `modularWitnessSL2` has Euclidean norm `5`. -/
theorem first_col_norm_modularWitnessSL2 :
    ‖WithLp.toLp 2 (fun i : Fin 2 ↦ modularWitnessSL2.1 i 0)‖ = 5 := by
  have h := first_col_norm_eq_slIwasawaDiag modularWitnessSL2 Nat.zero_lt_two
  rw [slIwasawa_modularWitnessSL2.2.1] at h
  exact h

/-- Concrete non-diagonal matrix in `SL(3, ℝ)` with all three Iwasawa factors nontrivial. -/
noncomputable def witnessSL3 : SL(3, ℝ) :=
  ⟨Matrix.of ![![3, 4, 1], ![4, 6, 3], ![0, 0, (1 / 2 : ℝ)]], by
    rw [Matrix.det_fin_three]
    norm_num⟩

/-- Explicit rational special Iwasawa decomposition of `witnessSL3`. -/
theorem isSLIwasawaDecomp_witnessSL3 :
    ∃ k a u : SL(3, ℝ),
      k.1 = Matrix.of ![![3 / 5, -4 / 5, 0], ![4 / 5, 3 / 5, 0], ![0, 0, (1 : ℝ)]] ∧
      a.1 = Matrix.diagonal ![5, 2 / 5, (1 / 2 : ℝ)] ∧
      u.1 = Matrix.of ![![1, 36 / 25, 3 / 5], ![0, 1, 5 / 2], ![0, 0, (1 : ℝ)]] ∧
      IsSLIwasawaDecomp witnessSL3 k a u := by
  let k : SL(3, ℝ) :=
    ⟨Matrix.of ![![3 / 5, -4 / 5, 0], ![4 / 5, 3 / 5, 0], ![0, 0, (1 : ℝ)]], by
      rw [Matrix.det_fin_three]
      norm_num⟩
  let a : SL(3, ℝ) := mkPosDiagSL ![5, 2 / 5, (1 / 2 : ℝ)]
    (by
      rw [forall_fin3]
      norm_num)
    (by
      rw [Fin.prod_univ_three]
      norm_num)
  let u : SL(3, ℝ) :=
    mkUnipotentSL (Matrix.of ![![1, 36 / 25, 3 / 5], ![0, 1, 5 / 2], ![0, 0, (1 : ℝ)]]) (by
      rw [Matrix.isUnipotentUpperTriangular_def, forall_fin3]
      refine ⟨fun i j ↦ ?_, by norm_num⟩
      revert i j
      rw [forall_fin3, forall_fin3, forall_fin3, forall_fin3]
      norm_num)
  refine ⟨k, a, u, rfl, rfl, rfl, ?_, mkPosDiagSL_mem _ _ _, mkUnipotentSL_mem _ _, ?_⟩
  · rw [mem_specialOrthogonalSubgroup_iff, Matrix.mem_orthogonalGroup_iff]
    apply matrix_ext_fin3
    norm_num [k, Matrix.mul_apply, Fin.sum_univ_three]
  · apply Subtype.ext
    change witnessSL3.1 = k.1 * a.1 * u.1
    apply matrix_ext_fin3
    norm_num [witnessSL3, k, a, u, mkPosDiagSL, mkUnipotentSL, Matrix.mul_apply,
      Fin.sum_univ_three, Matrix.vecMul_diagonal, Matrix.diagonal_apply]

/-- Exact evaluation of all four canonical Iwasawa projections on `witnessSL3`. -/
theorem slIwasawa_witnessSL3 :
    (slIwasawaK witnessSL3).1 =
        Matrix.of ![![3 / 5, -4 / 5, 0], ![4 / 5, 3 / 5, 0], ![0, 0, (1 : ℝ)]] ∧
      slIwasawaDiag witnessSL3 = ![5, 2 / 5, (1 / 2 : ℝ)] ∧
      (slIwasawaA witnessSL3).1 = Matrix.diagonal ![5, 2 / 5, (1 / 2 : ℝ)] ∧
      (slIwasawaN witnessSL3).1 =
        Matrix.of ![![1, 36 / 25, 3 / 5], ![0, 1, 5 / 2], ![0, 0, (1 : ℝ)]] := by
  obtain ⟨k, a, u, hk, ha, hu, hdecomp⟩ := isSLIwasawaDecomp_witnessSL3
  obtain ⟨hK, hA, hN⟩ := hdecomp.eq_canonical
  refine ⟨by rw [← hK, hk], ?_, by rw [← hA, ha], by rw [← hN, hu]⟩
  rw [← diag_slIwasawaA, ← hA, ha]
  exact Matrix.diag_diagonal _

/-- The first column of `witnessSL3` has Euclidean norm `5`. -/
theorem first_col_norm_witnessSL3 :
    ‖WithLp.toLp 2 (fun i : Fin 3 ↦ witnessSL3.1 i 0)‖ = 5 := by
  have h := first_col_norm_eq_slIwasawaDiag witnessSL3 (by norm_num)
  rw [slIwasawa_witnessSL3.2.1] at h
  exact h

/-- Any `n × n` real matrix admitting an `SO(n)` Iwasawa factorization `Q = R * diagonal d * Z`
necessarily satisfies `0 < Q.det`. -/
theorem det_pos_of_exists_specialOrthogonal_iwasawa {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (h : ∃ R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ, ∃ d : Fin n → ℝ,
      ∃ Z : Matrix (Fin n) (Fin n) ℝ,
        (∀ i, 0 < d i) ∧ Z.IsUnipotentUpperTriangular ∧ Q = R * Matrix.diagonal d * Z) :
    0 < Q.det := by
  obtain ⟨R, hR, d, Z, hd, hZ, rfl⟩ := h
  have hRdet : R.det = 1 := hR.2
  rw [Matrix.det_mul, Matrix.det_mul, hRdet, Matrix.det_diagonal, hZ.det_eq_one, one_mul, mul_one]
  exact Finset.prod_pos fun i _ ↦ hd i

/-- `Matrix.diagonal ![-1, (1 : ℝ)]` has unit determinant in `ℝ`. -/
theorem isUnit_det_reflection_neg_one :
    IsUnit (Matrix.diagonal ![-1, (1 : ℝ)]).det := by
  rw [Matrix.det_diagonal, Fin.prod_univ_two]
  norm_num

/-- `Matrix.diagonal ![-1, (1 : ℝ)]` has `|det Q| = 1`. -/
theorem abs_det_reflection_neg_one :
    |(Matrix.diagonal ![-1, (1 : ℝ)]).det| = 1 := by
  rw [Matrix.det_diagonal, Fin.prod_univ_two]
  norm_num

/-- **Sharpness counterexample**: although `Q = Matrix.diagonal ![-1, (1 : ℝ)]` satisfies
`IsUnit Q.det` (`|det Q| = 1`), it admits no `SO(2)` Iwasawa factorization. -/
theorem not_exists_specialOrthogonal_iwasawa_reflection :
    ¬ ∃ R ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ, ∃ d : Fin 2 → ℝ,
      ∃ Z : Matrix (Fin 2) (Fin 2) ℝ,
        (∀ i, 0 < d i) ∧ Z.IsUnipotentUpperTriangular ∧
          Matrix.diagonal ![-1, (1 : ℝ)] = R * Matrix.diagonal d * Z := by
  intro h
  have hpos : 0 < (Matrix.diagonal ![-1, (1 : ℝ)]).det :=
    det_pos_of_exists_specialOrthogonal_iwasawa h
  rw [Matrix.det_diagonal, Fin.prod_univ_two] at hpos
  norm_num at hpos
end WitnessesAndSharpness
end Algebra.ArithmeticGroups.SpecialIwasawa
end
