module

public import PaperLib.Algebra.Polynomial.CubicRoot
public import PaperLib.Algebra.TwoDimAlgebra.Basic

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# One-Dimensional Subalgebras and Nonzero Idempotents of Two-Dimensional Algebras

Characterizes the proper nonzero (one-dimensional) non-unital subalgebras and nonzero idempotents
of arbitrary two-dimensional non-associative algebras over a field via the characteristic
subalgebra cubic `evalCharCubic`, the quadratic idempotent scale polynomial `evalIdemScale`, and
the bilinear eigenvalue coordinate system `IsSubalgebraEigenCoords`.

## Main declarations

- `TwoDimAlgebra.StructMatrix.evalCharCubic`, `TwoDimAlgebra.StructMatrix.evalIdemScale`,
  `TwoDimAlgebra.StructMatrix.evalCharCubic_eq_evalCubic`,
  `TwoDimAlgebra.StructMatrix.setOf_evalCharCubic_eq_zero`,
  `TwoDimAlgebra.StructMatrix.evalIdemScale_eq_evalQuad`
- `TwoDimAlgebra.StructMatrix.IsSubalgebraEigenCoords`,
  `TwoDimAlgebra.StructMatrix.mul_self_eq_smul_iff_toMatrix2x4_mulVec`,
  `TwoDimAlgebra.StructMatrix.mkVec_mul_self_eq_smul_iff_isSubalgebraEigenCoords`,
  `TwoDimAlgebra.StructMatrix.toMatrix2x4_mulVec_sub_smul_eq_zero_iff_isSubalgebraEigenCoords`,
  `TwoDimAlgebra.StructMatrix.isSubalgebraEigenCoords_zero_one_iff`,
  `TwoDimAlgebra.StructMatrix.exists_isSubalgebraEigenCoords_zero_one_iff`,
  `TwoDimAlgebra.StructMatrix.isSubalgebraEigenCoords_one_iff`,
  `TwoDimAlgebra.StructMatrix.exists_isSubalgebraEigenCoords_one_iff`
- `TwoDimAlgebra.StructMatrix.subalgebraE2`, `TwoDimAlgebra.StructMatrix.subalgebraVec`,
  `TwoDimAlgebra.mem_nontrivialSubalgebras_iff_exists_span_singleton`,
  `TwoDimAlgebra.StructMatrix.nontrivialSubalgebras_alg_eq_of_alpha4_ne_zero`,
  `TwoDimAlgebra.StructMatrix.nontrivialSubalgebras_alg_eq_of_alpha4_eq_zero`,
  `TwoDimAlgebra.StructMatrix.nontrivialSubalgebrasEquivOfAlpha4NeZero`,
  `TwoDimAlgebra.StructMatrix.nontrivialSubalgebrasEquivOfAlpha4EqZero`,
  `TwoDimAlgebra.StructMatrix.encard_nontrivialSubalgebras_alg_eq_of_alpha4_ne_zero`,
  `TwoDimAlgebra.StructMatrix.encard_nontrivialSubalgebras_alg_eq_of_alpha4_eq_zero`
- `TwoDimAlgebra.StructMatrix.encard_nontrivialSubalgebras_alg_mem`,
  `TwoDimAlgebra.encard_nontrivialSubalgebras_mem_of_finrank_eq_two`,
  `TwoDimAlgebra.StructMatrix.nontrivialSubalgebras_alg_infinite_iff_forall_finrank_eq_one`,
  `TwoDimAlgebra.nontrivialSubalgebras_infinite_iff_forall_finrank_eq_one`
- `TwoDimAlgebra.StructMatrix.nonzeroIdempotents_alg_eq_of_alpha4_ne_zero_or_beta4_eq_zero`,
  `TwoDimAlgebra.StructMatrix.nonzeroIdempotents_alg_eq_of_alpha4_eq_zero_and_beta4_ne_zero`,
  `TwoDimAlgebra.StructMatrix.nonzeroIdempotentsEquivOfAlpha4NeZeroOrBeta4EqZero`,
  `TwoDimAlgebra.StructMatrix.nonzeroIdempotentsEquivOfAlpha4EqZeroAndBeta4NeZero`,
  `TwoDimAlgebra.StructMatrix.encard_nonzeroIdempotents_alg_mem`,
  `TwoDimAlgebra.encard_nonzeroIdempotents_mem_of_finrank_eq_two`
-/

@[expose] public section

open scoped NonUnitalAlgEquiv

namespace TwoDimAlgebra

namespace StructMatrix

/-! ### Characteristic subalgebra cubic and idempotent scale polynomial -/

section CharCubicAndIdemScale
variable {R : Type*} [CommRing R] (M : StructMatrix R)
/-- Characteristic subalgebra cubic `p_M(y) = y³ α₄ + y² (α₂ + α₃ - β₄) + y (α₁ - β₂ - β₃) - β₁`
whose roots parametrize sloped one-dimensional subalgebras `R · (e₁ + y e₂)` of `M.Alg`. -/
def evalCharCubic (y : R) : R :=
  y ^ 3 * M.α₄ + y ^ 2 * (M.α₂ + M.α₃ - M.β₄) + y * (M.α₁ - M.β₂ - M.β₃) - M.β₁

/-- Definitional unfolding of `evalCharCubic`. -/
theorem evalCharCubic_def (y : R) :
    M.evalCharCubic y =
      y ^ 3 * M.α₄ + y ^ 2 * (M.α₂ + M.α₃ - M.β₄) + y * (M.α₁ - M.β₂ - M.β₃) - M.β₁ := rfl

/-- Evaluation of `evalCharCubic` at `0`. -/
@[simp, grind =] theorem evalCharCubic_zero : M.evalCharCubic 0 = -M.β₁ := by
  rw [evalCharCubic_def]; ring

/-- Quadratic idempotent scale polynomial `λ_M(y) = α₄ y² + (α₂ + α₃) y + α₁` giving the
eigenvalue `(e₁ + y e₂)² = λ_M(y) (e₁ + y e₂)` at any root `y` of `M.evalCharCubic`. -/
def evalIdemScale (y : R) : R := M.α₄ * y ^ 2 + (M.α₂ + M.α₃) * y + M.α₁

/-- Definitional unfolding of `evalIdemScale`. -/
theorem evalIdemScale_def (y : R) :
    M.evalIdemScale y = M.α₄ * y ^ 2 + (M.α₂ + M.α₃) * y + M.α₁ := rfl

/-- Evaluation of `evalIdemScale` at `0`. -/
@[simp, grind =] theorem evalIdemScale_zero : M.evalIdemScale 0 = M.α₁ := by
  rw [evalIdemScale_def]; ring

/-- Bridge between `evalCharCubic` and `Polynomial.evalCubic`. -/
theorem evalCharCubic_eq_evalCubic (y : R) :
    M.evalCharCubic y =
      Polynomial.evalCubic M.α₄ (M.α₂ + M.α₃ - M.β₄) (M.α₁ - M.β₂ - M.β₃) (-M.β₁) y := by
  rw [evalCharCubic_def, Polynomial.evalCubic_apply]; ring

/-- The zero locus of `evalCharCubic` equals the corresponding `Polynomial.cubicRootSet`. -/
theorem setOf_evalCharCubic_eq_zero :
    {y : R | M.evalCharCubic y = 0} =
      Polynomial.cubicRootSet M.α₄ (M.α₂ + M.α₃ - M.β₄) (M.α₁ - M.β₂ - M.β₃) (-M.β₁) := by
  rw [Polynomial.cubicRootSet_def]; simp_rw [evalCharCubic_eq_evalCubic]

/-- Bridge between `evalIdemScale` and `Polynomial.evalQuad`. -/
theorem evalIdemScale_eq_evalQuad (y : R) :
    M.evalIdemScale y = Polynomial.evalQuad M.α₄ (M.α₂ + M.α₃) M.α₁ y := by
  rw [evalIdemScale_def, Polynomial.evalQuad_apply]

/-- Linear combination form of `M.mkVec 1 y`. -/
theorem mkVec_one_eq (y : R) : M.mkVec 1 y = M.e₁ + y • M.e₂ := by ext <;> simp
end CharCubicAndIdemScale

/-! ### Eigenvalue coordinate system -/

section EigenCoords
variable {R : Type*} [CommRing R] (M : StructMatrix R)
/-- Coordinate polynomial system characterizing `(x e₁ + y e₂)² = l (x e₁ + y e₂)` in `M.Alg`. -/
def IsSubalgebraEigenCoords (x y l : R) : Prop :=
  -x * l + x ^ 2 * M.α₁ + x * y * M.α₂ + x * y * M.α₃ + y ^ 2 * M.α₄ = 0 ∧
    -y * l + x ^ 2 * M.β₁ + x * y * M.β₂ + x * y * M.β₃ + y ^ 2 * M.β₄ = 0

/-- Definitional unfolding of `IsSubalgebraEigenCoords`. -/
theorem isSubalgebraEigenCoords_def (x y l : R) :
    M.IsSubalgebraEigenCoords x y l =
      (-x * l + x ^ 2 * M.α₁ + x * y * M.α₂ + x * y * M.α₃ + y ^ 2 * M.α₄ = 0 ∧
        -y * l + x ^ 2 * M.β₁ + x * y * M.β₂ + x * y * M.β₃ + y ^ 2 * M.β₄ = 0) := rfl

/-- Characterization of `IsSubalgebraEigenCoords`. -/
@[simp, grind =] theorem isSubalgebraEigenCoords_iff (x y l : R) :
    M.IsSubalgebraEigenCoords x y l ↔
      -x * l + x ^ 2 * M.α₁ + x * y * M.α₂ + x * y * M.α₃ + y ^ 2 * M.α₄ = 0 ∧
        -y * l + x ^ 2 * M.β₁ + x * y * M.β₂ + x * y * M.β₃ + y ^ 2 * M.β₄ = 0 := Iff.rfl

/-- Coordinate Kronecker equation `A (u ⊗ u) - l u = 0` characterizing `u * u = l • u`. -/
theorem mul_self_eq_smul_iff_toMatrix2x4_mulVec (u : M.Alg) (l : R) :
    u * u = l • u ↔
      M.toMatrix2x4.mulVec (kronPairVec (M.coords u) (M.coords u)) - l • M.coords u = 0 := by
  have hsmul : M.coords (l • u) = l • M.coords u := by ext i; fin_cases i <;> simp
  rw [← M.coords_mul_eq_toMatrix2x4_mulVec u u, ← hsmul, sub_eq_zero]
  exact ⟨congrArg M.coords, fun h ↦ by ext <;> [simpa using congrFun h 0; simpa using congrFun h 1]⟩

/-- `(x e₁ + y e₂)² = l (x e₁ + y e₂)` in `M.Alg` iff `M.IsSubalgebraEigenCoords x y l`. -/
theorem mkVec_mul_self_eq_smul_iff_isSubalgebraEigenCoords (x y l : R) :
    M.mkVec x y * M.mkVec x y = l • M.mkVec x y ↔ M.IsSubalgebraEigenCoords x y l := by
  rw [Alg.ext_iff, isSubalgebraEigenCoords_iff]
  simp only [mul_fst, mul_snd, smul_fst, smul_snd, mkVec_fst, mkVec_snd]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨by linear_combination h0, by linear_combination h1⟩,
    fun ⟨h0, h1⟩ ↦ ⟨by linear_combination h0, by linear_combination h1⟩⟩

/-- Kronecker equation `A ((x, y) ⊗ (x, y)) - l (x, y) = 0` iff `IsSubalgebraEigenCoords`. -/
theorem toMatrix2x4_mulVec_sub_smul_eq_zero_iff_isSubalgebraEigenCoords (x y l : R) :
    M.toMatrix2x4.mulVec (kronPairVec (M.coords (M.mkVec x y)) (M.coords (M.mkVec x y))) -
        l • M.coords (M.mkVec x y) = 0 ↔
      M.IsSubalgebraEigenCoords x y l := by
  rw [← M.mul_self_eq_smul_iff_toMatrix2x4_mulVec,
    M.mkVec_mul_self_eq_smul_iff_isSubalgebraEigenCoords]

/-- Specialization of `IsSubalgebraEigenCoords` to `(x, y) = (0, 1)`. -/
theorem isSubalgebraEigenCoords_zero_one_iff (l : R) :
    M.IsSubalgebraEigenCoords 0 1 l ↔ M.α₄ = 0 ∧ l = M.β₄ := by
  rw [isSubalgebraEigenCoords_iff]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨by linear_combination h0, by linear_combination -h1⟩,
    fun ⟨hα, hl⟩ ↦ ⟨by linear_combination hα, by linear_combination -hl⟩⟩

/-- Existence of a scalar `l` solving `IsSubalgebraEigenCoords M 0 1 l` holds iff `M.α₄ = 0`. -/
theorem exists_isSubalgebraEigenCoords_zero_one_iff :
    (∃ l : R, M.IsSubalgebraEigenCoords 0 1 l) ↔ M.α₄ = 0 := by
  simp_rw [isSubalgebraEigenCoords_zero_one_iff]
  exact ⟨fun ⟨_, hα, _⟩ ↦ hα, fun hα ↦ ⟨M.β₄, hα, rfl⟩⟩

/-- Specialization of `IsSubalgebraEigenCoords` to `x = 1`. -/
theorem isSubalgebraEigenCoords_one_iff (y l : R) :
    M.IsSubalgebraEigenCoords 1 y l ↔ l = M.evalIdemScale y ∧ M.evalCharCubic y = 0 := by
  rw [isSubalgebraEigenCoords_iff, evalIdemScale_def, evalCharCubic_def]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨by linear_combination -h0, by linear_combination y * h0 - h1⟩,
    fun ⟨hl, hp⟩ ↦ ⟨by linear_combination -hl, by linear_combination -y * hl - hp⟩⟩

/-- Existence of a scalar `l` solving `IsSubalgebraEigenCoords M 1 y l` holds iff
`M.evalCharCubic y = 0`. -/
theorem exists_isSubalgebraEigenCoords_one_iff (y : R) :
    (∃ l : R, M.IsSubalgebraEigenCoords 1 y l) ↔ M.evalCharCubic y = 0 := by
  simp_rw [isSubalgebraEigenCoords_one_iff]
  exact ⟨fun ⟨_, _, hp⟩ ↦ hp, fun hp ↦ ⟨M.evalIdemScale y, rfl, hp⟩⟩
end EigenCoords

/-- Positive nontrivial witness for `IsSubalgebraEigenCoords` over `ℚ` with all entries nonzero. -/
theorem exists_isSubalgebraEigenCoords_rat :
    ∃ (M : StructMatrix ℚ) (x y l : ℚ),
      M.α₁ ≠ 0 ∧ M.α₂ ≠ 0 ∧ M.α₃ ≠ 0 ∧ M.α₄ ≠ 0 ∧ M.β₁ ≠ 0 ∧ M.β₂ ≠ 0 ∧ M.β₃ ≠ 0 ∧ M.β₄ ≠ 0 ∧
      x ≠ 0 ∧ y ≠ 0 ∧ l ≠ 0 ∧ M.IsSubalgebraEigenCoords x y l := by
  refine ⟨⟨1, 2, 3, 1, 2, 3, 5, 3⟩, 1, 2, 15, ?_⟩; rw [isSubalgebraEigenCoords_iff]; norm_num

/-- Negative non-tautology witness for `IsSubalgebraEigenCoords` over `ℚ`. -/
theorem exists_not_isSubalgebraEigenCoords_rat :
    ∃ (M : StructMatrix ℚ) (x y l : ℚ),
      M.α₁ ≠ 0 ∧ M.α₂ ≠ 0 ∧ M.α₃ ≠ 0 ∧ M.α₄ ≠ 0 ∧ M.β₁ ≠ 0 ∧ M.β₂ ≠ 0 ∧ M.β₃ ≠ 0 ∧ M.β₄ ≠ 0 ∧
      x ≠ 0 ∧ y ≠ 0 ∧ l ≠ 0 ∧ ¬ M.IsSubalgebraEigenCoords x y l := by
  refine ⟨⟨1, 2, 3, 1, 2, 3, 5, 3⟩, 1, 2, 1, ?_⟩; rw [isSubalgebraEigenCoords_iff]; norm_num

/-! ### Explicit one-dimensional subalgebras `subalgebraE2` and `subalgebraVec` -/

section SubalgebraConstructors
variable {R : Type*} [CommRing R] (M : StructMatrix R)
/-- The one-dimensional non-unital subalgebra `R · e₂` of `M.Alg` when `M.α₄ = 0`. -/
def subalgebraE2 (hα₄ : M.α₄ = 0) : NonUnitalSubalgebra R M.Alg where
  carrier := M.spanE2
  add_mem' := M.spanE2.add_mem
  zero_mem' := M.spanE2.zero_mem
  smul_mem' c _ hx := M.spanE2.smul_mem c hx
  mul_mem' {u v} hu hv := by
    change u ∈ M.spanE2 at hu; change v ∈ M.spanE2 at hv; change u * v ∈ M.spanE2
    rw [mem_spanE2_iff] at hu hv ⊢; simp [hu, hv, hα₄]

/-- The one-dimensional non-unital subalgebra `R · (e₁ + y e₂)` of `M.Alg` for a root `y` of
`M.evalCharCubic`. -/
def subalgebraVec (y : R) (hy : M.evalCharCubic y = 0) : NonUnitalSubalgebra R M.Alg where
  carrier := M.spanVec y
  add_mem' := (M.spanVec y).add_mem
  zero_mem' := (M.spanVec y).zero_mem
  smul_mem' c _ hx := (M.spanVec y).smul_mem c hx
  mul_mem' {u v} hu hv := by
    change u ∈ M.spanVec y at hu; change v ∈ M.spanVec y at hv; change u * v ∈ M.spanVec y
    rw [mem_spanVec_iff] at hu hv ⊢; rw [evalCharCubic_def] at hy
    simp only [mul_fst, mul_snd, hu, hv]; linear_combination -(u.fst * v.fst) * hy

/-- Underlying submodule of `M.subalgebraE2 hα₄`. -/
@[simp, grind =] theorem toSubmodule_subalgebraE2 (hα₄ : M.α₄ = 0) :
    (M.subalgebraE2 hα₄).toSubmodule = M.spanE2 := rfl

/-- Underlying submodule of `M.subalgebraVec y hy`. -/
@[simp, grind =] theorem toSubmodule_subalgebraVec (y : R) (hy : M.evalCharCubic y = 0) :
    (M.subalgebraVec y hy).toSubmodule = M.spanVec y := rfl

/-- Underlying carrier set of `M.subalgebraE2 hα₄`. -/
@[simp, grind =] theorem coe_subalgebraE2 (hα₄ : M.α₄ = 0) :
    ((M.subalgebraE2 hα₄ : NonUnitalSubalgebra R M.Alg) : Set M.Alg) = M.spanE2 := rfl

/-- Underlying carrier set of `M.subalgebraVec y hy`. -/
@[simp, grind =] theorem coe_subalgebraVec (y : R) (hy : M.evalCharCubic y = 0) :
    ((M.subalgebraVec y hy : NonUnitalSubalgebra R M.Alg) : Set M.Alg) = M.spanVec y := rfl

/-- Membership characterization for `M.subalgebraE2 hα₄`. -/
@[simp, grind =] theorem mem_subalgebraE2_iff (hα₄ : M.α₄ = 0) (u : M.Alg) :
    u ∈ M.subalgebraE2 hα₄ ↔ u.fst = 0 := M.mem_spanE2_iff u

/-- Membership characterization for `M.subalgebraVec y hy`. -/
@[simp, grind =] theorem mem_subalgebraVec_iff (y : R) (hy : M.evalCharCubic y = 0) (u : M.Alg) :
    u ∈ M.subalgebraVec y hy ↔ u.snd = y * u.fst := M.mem_spanVec_iff y u

/-- `M.subalgebraE2 hα₄` is nonzero whenever `R` is nontrivial. -/
theorem subalgebraE2_ne_bot [Nontrivial R] (hα₄ : M.α₄ = 0) : M.subalgebraE2 hα₄ ≠ ⊥ := fun h ↦
  M.spanE2_ne_bot (by
    simpa [NonUnitalAlgebra.toSubmodule_bot] using congrArg NonUnitalSubalgebra.toSubmodule h)

/-- `M.subalgebraE2 hα₄` is proper whenever `R` is nontrivial. -/
theorem subalgebraE2_ne_top [Nontrivial R] (hα₄ : M.α₄ = 0) : M.subalgebraE2 hα₄ ≠ ⊤ := fun h ↦
  M.spanE2_ne_top (by simpa using congrArg NonUnitalSubalgebra.toSubmodule h)

/-- `M.subalgebraE2 hα₄` belongs to `NonAssocAlgebra.nontrivialSubalgebras`. -/
theorem subalgebraE2_mem_nontrivialSubalgebras [Nontrivial R] (hα₄ : M.α₄ = 0) :
    M.subalgebraE2 hα₄ ∈ NonAssocAlgebra.nontrivialSubalgebras R M.Alg :=
  ⟨M.subalgebraE2_ne_bot hα₄, M.subalgebraE2_ne_top hα₄⟩

/-- `M.subalgebraVec y hy` is nonzero whenever `R` is nontrivial. -/
theorem subalgebraVec_ne_bot [Nontrivial R] (y : R) (hy : M.evalCharCubic y = 0) :
    M.subalgebraVec y hy ≠ ⊥ := fun h ↦ M.spanVec_ne_bot y (by
  simpa [NonUnitalAlgebra.toSubmodule_bot] using congrArg NonUnitalSubalgebra.toSubmodule h)

/-- `M.subalgebraVec y hy` is proper whenever `R` is nontrivial. -/
theorem subalgebraVec_ne_top [Nontrivial R] (y : R) (hy : M.evalCharCubic y = 0) :
    M.subalgebraVec y hy ≠ ⊤ := fun h ↦
  M.spanVec_ne_top y (by simpa using congrArg NonUnitalSubalgebra.toSubmodule h)

/-- `M.subalgebraVec y hy` belongs to `NonAssocAlgebra.nontrivialSubalgebras`. -/
theorem subalgebraVec_mem_nontrivialSubalgebras [Nontrivial R] (y : R)
    (hy : M.evalCharCubic y = 0) :
    M.subalgebraVec y hy ∈ NonAssocAlgebra.nontrivialSubalgebras R M.Alg :=
  ⟨M.subalgebraVec_ne_bot y hy, M.subalgebraVec_ne_top y hy⟩

/-- `M.subalgebraE2 hα₄` is distinct from every sloped subalgebra `M.subalgebraVec y hy`. -/
theorem subalgebraE2_ne_subalgebraVec [Nontrivial R] (hα₄ : M.α₄ = 0) (y : R)
    (hy : M.evalCharCubic y = 0) : M.subalgebraE2 hα₄ ≠ M.subalgebraVec y hy := fun h ↦
  M.spanE2_ne_spanVec y (by simpa using congrArg NonUnitalSubalgebra.toSubmodule h)

/-- Injectivity of `M.subalgebraVec` in the slope parameter `y`. -/
theorem subalgebraVec_injective {y₁ y₂ : R} {hy₁ : M.evalCharCubic y₁ = 0}
    {hy₂ : M.evalCharCubic y₂ = 0} (h : M.subalgebraVec y₁ hy₁ = M.subalgebraVec y₂ hy₂) :
    y₁ = y₂ :=
  M.spanVec_injective (by simpa using congrArg NonUnitalSubalgebra.toSubmodule h)
end SubalgebraConstructors

end StructMatrix

/-! ### Abstract one-dimensional subalgebra characterization over a field -/

private lemma toSubmodule_ne_bot_and_ne_top_iff_finrank_eq_one {F A : Type*} [Field F]
    [AddCommGroup A] [Module F A] (hdim : Module.finrank F A = 2) (W : Submodule F A) :
    W ≠ ⊥ ∧ W ≠ ⊤ ↔ Module.finrank F W = 1 := by
  have : Module.Finite F A := Module.finite_of_finrank_pos (by omega)
  refine ⟨fun ⟨hb, ht⟩ ↦ ?_, fun h1 ↦ ⟨fun hb ↦ ?_, fun ht ↦ ?_⟩⟩
  · have hpos : 0 < Module.finrank F W := Module.finrank_pos_iff_exists_ne_zero.mpr <| by
      obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
      exact ⟨⟨v, hvW⟩, by simpa using hv0⟩
    have hlt : Module.finrank F W < Module.finrank F A := Submodule.finrank_lt ht
    omega
  · rw [hb, finrank_bot] at h1; omega
  · rw [ht, finrank_top, hdim] at h1; omega

private lemma enat_card_option (α : Type*) : ENat.card (Option α) = ENat.card α + 1 := by
  rw [ENat.card_congr (Equiv.optionEquivSumPUnit.{0} α), ENat.card_sum,
    ENat.card_eq_coe_fintype_card (α := PUnit.{1})]
  simp

section AbstractSubalgebras
variable {F A : Type*} [Field F] [NonUnitalNonAssocRing A] [Module F A]
  [IsScalarTower F A A] [SMulCommClass F A A]
private lemma mem_nontrivialSubalgebras_iff_finrank_toSubmodule_eq_one
    (hdim : Module.finrank F A = 2) (S : NonUnitalSubalgebra F A) :
    S ∈ NonAssocAlgebra.nontrivialSubalgebras F A ↔ Module.finrank F S.toSubmodule = 1 := by
  have htop : (⊤ : NonUnitalSubalgebra F A).toSubmodule = ⊤ := by ext; simp
  rw [NonAssocAlgebra.mem_nontrivialSubalgebras_iff,
    ← toSubmodule_ne_bot_and_ne_top_iff_finrank_eq_one hdim S.toSubmodule,
    ne_eq, ne_eq, ne_eq, ne_eq, ← NonUnitalSubalgebra.toSubmodule_inj,
    ← NonUnitalSubalgebra.toSubmodule_inj, NonUnitalAlgebra.toSubmodule_bot, htop]

/-- Over an arbitrary field `F`, in any two-dimensional non-associative algebra `A`, a subspace
`W` is the underlying submodule of a proper nonzero subalgebra iff `W = F · u` for some nonzero
`u : A` satisfying `u * u = l • u` for some `l : F`. -/
theorem exists_mem_nontrivialSubalgebras_toSubmodule_eq_iff (hdim : Module.finrank F A = 2)
    (W : Submodule F A) :
    (∃ S ∈ NonAssocAlgebra.nontrivialSubalgebras F A, S.toSubmodule = W) ↔
      ∃ u : A, u ≠ 0 ∧ (∃ l : F, u * u = l • u) ∧ W = Submodule.span F {u} := by
  refine ⟨fun ⟨S, hS, hSW⟩ ↦ ?_, fun ⟨u, hu0, ⟨l, hul⟩, hW⟩ ↦ ?_⟩
  · subst hSW
    obtain ⟨v, hv0, hspan⟩ := finrank_eq_one_iff'.mp
      ((mem_nontrivialSubalgebras_iff_finrank_toSubmodule_eq_one hdim S).mp hS)
    have hsub : S.toSubmodule = Submodule.span F {(v : A)} := le_antisymm
      (fun w hw ↦ by
        obtain ⟨c, hc⟩ := hspan ⟨w, hw⟩
        exact Submodule.mem_span_singleton.mpr ⟨c, congrArg Subtype.val hc⟩)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr v.2)
    obtain ⟨l, hl⟩ := Submodule.mem_span_singleton.mp
      (show (v : A) * (v : A) ∈ Submodule.span F {(v : A)} by rw [← hsub]; exact S.mul_mem v.2 v.2)
    exact ⟨(v : A), fun h0 ↦ hv0 (Subtype.ext h0), ⟨l, hl.symm⟩, hsub⟩
  · let S : NonUnitalSubalgebra F A :=
      { carrier := W, add_mem' := W.add_mem, zero_mem' := W.zero_mem
        smul_mem' := fun c _ hx ↦ W.smul_mem c hx
        mul_mem' := fun {x y} hx hy ↦ by
          change x ∈ W at hx; change y ∈ W at hy; change x * y ∈ W
          rw [hW] at hx hy ⊢
          rcases Submodule.mem_span_singleton.mp hx with ⟨a, rfl⟩
          rcases Submodule.mem_span_singleton.mp hy with ⟨b, rfl⟩
          rw [smul_mul_assoc, mul_smul_comm, hul, smul_smul, smul_smul]
          exact Submodule.mem_span_singleton.mpr ⟨a * b * l, by rw [mul_assoc]⟩ }
    exact ⟨S, (mem_nontrivialSubalgebras_iff_finrank_toSubmodule_eq_one hdim S).mpr
      (by change Module.finrank F W = 1; rw [hW, finrank_span_singleton hu0]), rfl⟩

/-- Over an arbitrary field `F`, in any two-dimensional non-associative algebra `A`, a non-unital
subalgebra `S` belongs to `nontrivialSubalgebras` iff its underlying submodule is spanned by a
nonzero element `u : A` satisfying `u * u = l • u` for some `l : F`. -/
theorem mem_nontrivialSubalgebras_iff_exists_span_singleton (hdim : Module.finrank F A = 2)
    (S : NonUnitalSubalgebra F A) :
    S ∈ NonAssocAlgebra.nontrivialSubalgebras F A ↔
      ∃ u : A, u ≠ 0 ∧ (∃ l : F, u * u = l • u) ∧ S.toSubmodule = Submodule.span F {u} := by
  rw [← exists_mem_nontrivialSubalgebras_toSubmodule_eq_iff hdim S.toSubmodule]
  exact ⟨fun hS ↦ ⟨S, hS, rfl⟩,
    fun ⟨S', hS', hEq⟩ ↦ NonUnitalSubalgebra.toSubmodule_injective hEq ▸ hS'⟩
end AbstractSubalgebras

/-! ### Explicit one-dimensional subalgebra parametrization over a field -/

namespace StructMatrix

section SubalgebrasOverField
variable {F : Type*} [Field F] (M : StructMatrix F)
/-- Complete classification of proper nonzero non-unital subalgebras of `M.Alg` over an arbitrary
field `F`: each is either `M.subalgebraVec y hy` or `M.subalgebraE2 hα₄`. -/
theorem mem_nontrivialSubalgebras_alg_iff (S : NonUnitalSubalgebra F M.Alg) :
    S ∈ NonAssocAlgebra.nontrivialSubalgebras F M.Alg ↔
      (∃ (y : F) (hy : M.evalCharCubic y = 0), S = M.subalgebraVec y hy) ∨
        ∃ hα₄ : M.α₄ = 0, S = M.subalgebraE2 hα₄ := by
  refine ⟨fun hS ↦ ?_, ?_⟩
  · have hfin : Module.finrank F S.toSubmodule = 1 :=
      (mem_nontrivialSubalgebras_iff_finrank_toSubmodule_eq_one M.finrank_alg S).mp hS
    rcases M.eq_spanE2_or_spanVec_of_finrank_eq_one hfin with hW | ⟨y, hW⟩
    · right
      have he2 : M.e₂ ∈ S := by change M.e₂ ∈ S.toSubmodule; rw [hW, mem_spanE2_iff]; simp
      have hmul : M.e₂ * M.e₂ ∈ M.spanE2 := by rw [← hW]; exact S.mul_mem he2 he2
      have hα₄ : M.α₄ = 0 := by simpa [mem_spanE2_iff] using hmul
      exact ⟨hα₄, NonUnitalSubalgebra.toSubmodule_injective (by simpa using hW)⟩
    · left
      have hv : M.mkVec 1 y ∈ S := by
        change M.mkVec 1 y ∈ S.toSubmodule; rw [hW, mem_spanVec_iff]; simp
      have hmul : M.mkVec 1 y * M.mkVec 1 y ∈ M.spanVec y := by rw [← hW]; exact S.mul_mem hv hv
      rw [mem_spanVec_iff] at hmul
      simp only [mul_fst, mul_snd, mkVec_fst, mkVec_snd] at hmul
      have hy : M.evalCharCubic y = 0 := by rw [evalCharCubic_def]; linear_combination -hmul
      exact ⟨y, hy, NonUnitalSubalgebra.toSubmodule_injective (by simpa using hW)⟩
  · rintro (⟨y, hy, rfl⟩ | ⟨hα₄, rfl⟩)
    · exact M.subalgebraVec_mem_nontrivialSubalgebras y hy
    · exact M.subalgebraE2_mem_nontrivialSubalgebras hα₄

/-- Over an arbitrary field `F`, if `M.α₄ ≠ 0`, then `nontrivialSubalgebras F M.Alg` equals
`{M.subalgebraVec y hy | (y : F) (hy : M.evalCharCubic y = 0)}`. -/
theorem nontrivialSubalgebras_alg_eq_of_alpha4_ne_zero (hα₄ : M.α₄ ≠ 0) :
    NonAssocAlgebra.nontrivialSubalgebras F M.Alg =
      {M.subalgebraVec y hy | (y : F) (hy : M.evalCharCubic y = 0)} := by
  ext S; rw [M.mem_nontrivialSubalgebras_alg_iff]
  exact ⟨fun h ↦ h.elim (fun ⟨y, hy, hS⟩ ↦ ⟨y, hy, hS.symm⟩) (fun ⟨h0, _⟩ ↦ (hα₄ h0).elim),
    fun ⟨y, hy, hS⟩ ↦ Or.inl ⟨y, hy, hS.symm⟩⟩

/-- Over an arbitrary field `F`, if `M.α₄ = 0`, then `nontrivialSubalgebras F M.Alg` equals
`{M.subalgebraVec y hy | (y : F) (hy : M.evalCharCubic y = 0)} ∪ {M.subalgebraE2 hα₄}`. -/
theorem nontrivialSubalgebras_alg_eq_of_alpha4_eq_zero (hα₄ : M.α₄ = 0) :
    NonAssocAlgebra.nontrivialSubalgebras F M.Alg =
      {M.subalgebraVec y hy | (y : F) (hy : M.evalCharCubic y = 0)} ∪ {M.subalgebraE2 hα₄} := by
  ext S; rw [M.mem_nontrivialSubalgebras_alg_iff, Set.mem_union, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.elim (fun ⟨y, hy, hS⟩ ↦ Or.inl ⟨y, hy, hS.symm⟩) (fun ⟨_, hS⟩ ↦ Or.inr hS),
    fun h ↦ h.elim (fun ⟨y, hy, hS⟩ ↦ Or.inl ⟨y, hy, hS.symm⟩) (fun hS ↦ Or.inr ⟨hα₄, hS⟩)⟩

/-- Bijection between `{y | M.evalCharCubic y = 0}` and `nontrivialSubalgebras F M.Alg` when
`M.α₄ ≠ 0`. -/
noncomputable def nontrivialSubalgebrasEquivOfAlpha4NeZero (hα₄ : M.α₄ ≠ 0) :
    {y : F | M.evalCharCubic y = 0} ≃ NonAssocAlgebra.nontrivialSubalgebras F M.Alg :=
  Equiv.ofBijective
    (fun y ↦ ⟨M.subalgebraVec y.1 y.2, M.subalgebraVec_mem_nontrivialSubalgebras y.1 y.2⟩)
    ⟨fun y₁ y₂ h ↦ Subtype.ext
        (M.subalgebraVec_injective (hy₁ := y₁.2) (hy₂ := y₂.2) (congrArg Subtype.val h)),
      fun S ↦ by
        rcases (M.mem_nontrivialSubalgebras_alg_iff S.1).mp S.2 with ⟨y, hy, hS⟩ | ⟨h0, _⟩
        · exact ⟨⟨y, hy⟩, Subtype.ext hS.symm⟩
        · exact (hα₄ h0).elim⟩

/-- Evaluation of `nontrivialSubalgebrasEquivOfAlpha4NeZero`. -/
@[simp, grind =] theorem nontrivialSubalgebrasEquivOfAlpha4NeZero_apply (hα₄ : M.α₄ ≠ 0)
    (y : {y : F | M.evalCharCubic y = 0}) :
    (M.nontrivialSubalgebrasEquivOfAlpha4NeZero hα₄ y : NonUnitalSubalgebra F M.Alg) =
      M.subalgebraVec y.1 y.2 := rfl

/-- Bijection between `Option {y | M.evalCharCubic y = 0}` and `nontrivialSubalgebras F M.Alg`
when `M.α₄ = 0`. -/
noncomputable def nontrivialSubalgebrasEquivOfAlpha4EqZero (hα₄ : M.α₄ = 0) :
    Option {y : F | M.evalCharCubic y = 0} ≃ NonAssocAlgebra.nontrivialSubalgebras F M.Alg :=
  Equiv.ofBijective
    (fun o ↦ match o with
      | none => ⟨M.subalgebraE2 hα₄, M.subalgebraE2_mem_nontrivialSubalgebras hα₄⟩
      | some y => ⟨M.subalgebraVec y.1 y.2, M.subalgebraVec_mem_nontrivialSubalgebras y.1 y.2⟩)
    ⟨by
        rintro (_ | y₁) (_ | y₂) h
        · rfl
        · exact (M.subalgebraE2_ne_subalgebraVec hα₄ y₂.1 y₂.2 (congrArg Subtype.val h)).elim
        · exact (M.subalgebraE2_ne_subalgebraVec hα₄ y₁.1 y₁.2 (congrArg Subtype.val h).symm).elim
        · exact congrArg some (Subtype.ext
            (M.subalgebraVec_injective (hy₁ := y₁.2) (hy₂ := y₂.2) (congrArg Subtype.val h))),
      fun S ↦ by
        rcases (M.mem_nontrivialSubalgebras_alg_iff S.1).mp S.2 with ⟨y, hy, hS⟩ | ⟨_, hS⟩
        · exact ⟨some ⟨y, hy⟩, Subtype.ext hS.symm⟩
        · exact ⟨none, Subtype.ext hS.symm⟩⟩

/-- Evaluation of `nontrivialSubalgebrasEquivOfAlpha4EqZero` at `none`. -/
@[simp, grind =] theorem nontrivialSubalgebrasEquivOfAlpha4EqZero_none (hα₄ : M.α₄ = 0) :
    (M.nontrivialSubalgebrasEquivOfAlpha4EqZero hα₄ none : NonUnitalSubalgebra F M.Alg) =
      M.subalgebraE2 hα₄ := rfl

/-- Evaluation of `nontrivialSubalgebrasEquivOfAlpha4EqZero` at `some y`. -/
@[simp, grind =] theorem nontrivialSubalgebrasEquivOfAlpha4EqZero_some (hα₄ : M.α₄ = 0)
    (y : {y : F | M.evalCharCubic y = 0}) :
    (M.nontrivialSubalgebrasEquivOfAlpha4EqZero hα₄ (some y) : NonUnitalSubalgebra F M.Alg) =
      M.subalgebraVec y.1 y.2 := rfl

/-- When `M.α₄ ≠ 0`, `(nontrivialSubalgebras F M.Alg).encard = {y | M.evalCharCubic y = 0}.encard`.
-/
theorem encard_nontrivialSubalgebras_alg_eq_of_alpha4_ne_zero (hα₄ : M.α₄ ≠ 0) :
    (NonAssocAlgebra.nontrivialSubalgebras F M.Alg).encard =
      {y : F | M.evalCharCubic y = 0}.encard :=
  (ENat.card_congr (M.nontrivialSubalgebrasEquivOfAlpha4NeZero hα₄)).symm

/-- When `M.α₄ = 0`, `(nontrivialSubalgebras F M.Alg).encard = {y | M.evalCharCubic y = 0}.encard +
1`. -/
theorem encard_nontrivialSubalgebras_alg_eq_of_alpha4_eq_zero (hα₄ : M.α₄ = 0) :
    (NonAssocAlgebra.nontrivialSubalgebras F M.Alg).encard =
      {y : F | M.evalCharCubic y = 0}.encard + 1 := by
  have heq : (NonAssocAlgebra.nontrivialSubalgebras F M.Alg).encard =
      ENat.card (Option {y : F | M.evalCharCubic y = 0}) :=
    (ENat.card_congr (M.nontrivialSubalgebrasEquivOfAlpha4EqZero hα₄)).symm
  rw [heq, enat_card_option]; rfl
end SubalgebrasOverField

/-! ### Subalgebra cardinality spectrum `{1, 2, 3, ⊤}` and infinite-case characterization -/

section SubalgebraSpectrum
variable {F : Type*} [Field F] (M : StructMatrix F)
/-- Over a quadratically and cubically closed field `F`, `M.Alg` has `1`, `2`, `3`, or infinitely
many (`⊤`) proper nonzero subalgebras. -/
theorem encard_nontrivialSubalgebras_alg_mem (hF : IsQuadCubicClosedField F) :
    (NonAssocAlgebra.nontrivialSubalgebras F M.Alg).encard ∈ ({1, 2, 3, ⊤} : Set ℕ∞) := by
  rcases eq_or_ne M.α₄ 0 with hα₄ | hα₄
  · rw [M.encard_nontrivialSubalgebras_alg_eq_of_alpha4_eq_zero hα₄, M.setOf_evalCharCubic_eq_zero,
      hα₄, Polynomial.cubicRootSet_zero_left]
    set Q := Polynomial.quadRootSet (M.α₂ + M.α₃ - M.β₄) (M.α₁ - M.β₂ - M.β₃) (-M.β₁)
    by_cases h0 : M.α₂ + M.α₃ - M.β₄ = 0 ∧ M.α₁ - M.β₂ - M.β₃ = 0 ∧ -M.β₁ = 0
    · have htop : Q.encard = ⊤ :=
        (Polynomial.encard_quadRootSet_eq_top_iff_of_quadClosed hF.isQuadClosedField _ _ _).mpr h0
      simp [htop]
    · obtain ⟨hfin, hncard⟩ := Set.encard_le_coe_iff_finite_ncard_le.mp
        (show Q.encard ≤ (2 : ℕ) from Polynomial.encard_quadRootSet_le_two_of_not_all_zero h0)
      rw [← hfin.cast_ncard_eq]
      interval_cases Q.ncard
      · simp
      · exact Or.inr (Or.inl (by decide))
      · exact Or.inr (Or.inr (Or.inl (by decide)))
  · rw [M.encard_nontrivialSubalgebras_alg_eq_of_alpha4_ne_zero hα₄, M.setOf_evalCharCubic_eq_zero]
    set C := Polynomial.cubicRootSet M.α₄ (M.α₂ + M.α₃ - M.β₄) (M.α₁ - M.β₂ - M.β₃) (-M.β₁)
    have hle : C.encard ≤ (3 : ℕ) :=
      Polynomial.encard_cubicRootSet_le_three_of_not_all_zero fun h ↦ hα₄ h.1
    have hne0 : C.encard ≠ 0 := by
      rw [ne_eq, Polynomial.encard_cubicRootSet_eq_zero_iff hF]; exact fun h ↦ hα₄ h.1
    obtain ⟨hfin, hncard⟩ := Set.encard_le_coe_iff_finite_ncard_le.mp hle
    rw [← hfin.cast_ncard_eq] at hne0 ⊢
    have hn0 : C.ncard ≠ 0 := fun h0 ↦ hne0 (by simp [h0])
    interval_cases C.ncard <;> [exact (hn0 rfl).elim; simp; simp; simp]

/-- Over an infinite field `F`, `M.Alg` has infinitely many proper nonzero subalgebras iff every
one-dimensional subspace of `M.Alg` is the underlying submodule of a proper nonzero subalgebra. -/
theorem nontrivialSubalgebras_alg_infinite_iff_forall_finrank_eq_one [Infinite F] :
    (NonAssocAlgebra.nontrivialSubalgebras F M.Alg).Infinite ↔
      ∀ W : Submodule F M.Alg, Module.finrank F W = 1 →
        ∃ S ∈ NonAssocAlgebra.nontrivialSubalgebras F M.Alg, S.toSubmodule = W := by
  refine ⟨fun hinf W hW ↦ ?_, fun hall ↦ ?_⟩
  · have htop : (NonAssocAlgebra.nontrivialSubalgebras F M.Alg).encard = ⊤ :=
      Set.encard_eq_top_iff.mpr hinf
    have hα₄ : M.α₄ = 0 := by
      by_contra hne
      rw [M.encard_nontrivialSubalgebras_alg_eq_of_alpha4_ne_zero hne,
        M.setOf_evalCharCubic_eq_zero, Polynomial.encard_cubicRootSet_eq_top_iff] at htop
      exact hne htop.1
    rw [M.encard_nontrivialSubalgebras_alg_eq_of_alpha4_eq_zero hα₄, ENat.add_eq_top] at htop
    have htop' : {y : F | M.evalCharCubic y = 0}.encard = ⊤ :=
      htop.resolve_right (by decide : (1 : ℕ∞) ≠ ⊤)
    rw [M.setOf_evalCharCubic_eq_zero, Polynomial.encard_cubicRootSet_eq_top_iff] at htop'
    rcases htop' with ⟨_, h2, h3, h4⟩
    rcases M.eq_spanE2_or_spanVec_of_finrank_eq_one hW with rfl | ⟨y, rfl⟩
    · exact ⟨M.subalgebraE2 hα₄, M.subalgebraE2_mem_nontrivialSubalgebras hα₄, rfl⟩
    · have hy : M.evalCharCubic y = 0 := by
        rw [evalCharCubic_eq_evalCubic, Polynomial.evalCubic_apply, hα₄, h2, h3, h4]; ring
      exact ⟨M.subalgebraVec y hy, M.subalgebraVec_mem_nontrivialSubalgebras y hy, rfl⟩
  · classical
    choose f hfmem hfsub using fun y : F ↦ hall (M.spanVec y) (M.finrank_spanVec y)
    refine Set.infinite_of_injective_forall_mem (f := f) (fun y₁ y₂ h ↦ ?_) hfmem
    exact M.spanVec_injective (by rw [← hfsub y₁, ← hfsub y₂, h])

/-- Specialization of `nontrivialSubalgebras_alg_infinite_iff_forall_finrank_eq_one` to
quadratically and cubically closed fields. -/
theorem nontrivialSubalgebras_alg_infinite_iff_forall_finrank_eq_one_of_quadCubicClosed
    (hF : IsQuadCubicClosedField F) :
    (NonAssocAlgebra.nontrivialSubalgebras F M.Alg).Infinite ↔
      ∀ W : Submodule F M.Alg, Module.finrank F W = 1 →
        ∃ S ∈ NonAssocAlgebra.nontrivialSubalgebras F M.Alg, S.toSubmodule = W := by
  have : Infinite F := hF.infinite
  exact M.nontrivialSubalgebras_alg_infinite_iff_forall_finrank_eq_one
end SubalgebraSpectrum

end StructMatrix

section AbstractSubalgebraSpectrum
variable {F A : Type*} [Field F] [NonUnitalNonAssocRing A] [Module F A]
  [IsScalarTower F A A] [SMulCommClass F A A]
/-- Over a quadratically and cubically closed field `F`, any two-dimensional non-associative
algebra `A` has `1`, `2`, `3`, or infinitely many (`⊤`) proper nonzero subalgebras. -/
theorem encard_nontrivialSubalgebras_mem_of_finrank_eq_two (hF : IsQuadCubicClosedField F)
    (hdim : Module.finrank F A = 2) :
    (NonAssocAlgebra.nontrivialSubalgebras F A).encard ∈ ({1, 2, 3, ⊤} : Set ℕ∞) := by
  obtain ⟨M, ⟨e⟩⟩ := exists_algEquiv_structMatrix hdim
  rw [NonAssocAlgebra.encard_nontrivialSubalgebras_congr e]
  exact M.encard_nontrivialSubalgebras_alg_mem hF

private lemma forall_finrank_eq_one_exists_subalgebra_of_algEquiv {B : Type*}
    [NonUnitalNonAssocRing B] [Module F B] [IsScalarTower F B B] [SMulCommClass F B B]
    (e : A ≃ₙₐ[F] B)
    (hA : ∀ W : Submodule F A, Module.finrank F W = 1 →
      ∃ S ∈ NonAssocAlgebra.nontrivialSubalgebras F A, S.toSubmodule = W) :
    ∀ W' : Submodule F B, Module.finrank F W' = 1 →
      ∃ T ∈ NonAssocAlgebra.nontrivialSubalgebras F B, T.toSubmodule = W' := by
  intro W' hW'
  let W : Submodule F A := W'.map (NonAssocAlgebra.toLinearEquiv e.symm).toLinearMap
  obtain ⟨S, hS, hSW⟩ := hA W
    (by rw [LinearEquiv.finrank_map_eq (NonAssocAlgebra.toLinearEquiv e.symm) W', hW'])
  refine ⟨(NonAssocAlgebra.nontrivialSubalgebrasEquiv e ⟨S, hS⟩).1,
    (NonAssocAlgebra.nontrivialSubalgebrasEquiv e ⟨S, hS⟩).2, ?_⟩
  ext b; simp only [NonAssocAlgebra.nontrivialSubalgebrasEquiv_apply]
  change b ∈ S.map e.toNonUnitalAlgHom ↔ b ∈ W'
  rw [NonUnitalSubalgebra.mem_map]
  refine ⟨fun ⟨a, haS, hab⟩ ↦ ?_, fun hb ↦ ?_⟩
  · rcases Submodule.mem_map.mp (show a ∈ W by rwa [← hSW]) with ⟨b', hb', hbb'⟩
    exact (show b' = b by rw [← hab]; simpa using congrArg e hbb') ▸ hb'
  · exact ⟨e.symm b, by
      change e.symm b ∈ S.toSubmodule; rw [hSW]; exact Submodule.mem_map.mpr ⟨b, hb, rfl⟩,
      e.apply_symm_apply b⟩

/-- Over an infinite field `F`, any two-dimensional non-associative algebra `A` has infinitely many
proper nonzero subalgebras iff every one-dimensional subspace of `A` is the underlying submodule of
a proper nonzero subalgebra. -/
theorem nontrivialSubalgebras_infinite_iff_forall_finrank_eq_one [Infinite F]
    (hdim : Module.finrank F A = 2) :
    (NonAssocAlgebra.nontrivialSubalgebras F A).Infinite ↔
      ∀ W : Submodule F A, Module.finrank F W = 1 →
        ∃ S ∈ NonAssocAlgebra.nontrivialSubalgebras F A, S.toSubmodule = W := by
  obtain ⟨M, ⟨e⟩⟩ := exists_algEquiv_structMatrix hdim
  rw [← Set.encard_eq_top_iff, NonAssocAlgebra.encard_nontrivialSubalgebras_congr e,
    Set.encard_eq_top_iff, M.nontrivialSubalgebras_alg_infinite_iff_forall_finrank_eq_one]
  exact ⟨forall_finrank_eq_one_exists_subalgebra_of_algEquiv e.symm,
    forall_finrank_eq_one_exists_subalgebra_of_algEquiv e⟩

/-- Specialization of `nontrivialSubalgebras_infinite_iff_forall_finrank_eq_one` to quadratically
and cubically closed fields. -/
theorem nontrivialSubalgebras_infinite_iff_forall_finrank_eq_one_of_quadCubicClosed
    (hF : IsQuadCubicClosedField F) (hdim : Module.finrank F A = 2) :
    (NonAssocAlgebra.nontrivialSubalgebras F A).Infinite ↔
      ∀ W : Submodule F A, Module.finrank F W = 1 →
        ∃ S ∈ NonAssocAlgebra.nontrivialSubalgebras F A, S.toSubmodule = W := by
  have : Infinite F := hF.infinite
  exact nontrivialSubalgebras_infinite_iff_forall_finrank_eq_one hdim
end AbstractSubalgebraSpectrum

/-! ### General nonzero-idempotent characterization and `{0, 1, 2, 3, ⊤}` spectrum -/

namespace StructMatrix

section NonzeroIdempotentsOverField
variable {F : Type*} [Field F] (M : StructMatrix F)
private lemma smul_mul_self_eq_smul_iff {c : F} (hc : c ≠ 0) (u : M.Alg) :
    (c • u) * (c • u) = c • u ↔ u * u = c⁻¹ • u := by
  rw [smul_mul_assoc, mul_smul_comm, ← mul_smul]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, smul_smul]; congr 1; field_simp [hc]⟩
  calc u * u = (c * c)⁻¹ • ((c * c) • (u * u)) := (inv_smul_smul₀ (mul_ne_zero hc hc) _).symm
    _ = ((c * c)⁻¹ * c) • u := by rw [h, smul_smul]
    _ = c⁻¹ • u := by congr 1; field_simp [hc]

/-- Over an arbitrary field `F`, `y • M.e₂` is a nonzero idempotent of `M.Alg` iff `y ≠ 0` and
`M.e₂ * M.e₂ = y⁻¹ • M.e₂`. -/
theorem smul_e₂_mem_nonzeroIdempotents_iff (y : F) :
    y • M.e₂ ∈ NonAssocAlgebra.nonzeroIdempotents M.Alg ↔ y ≠ 0 ∧ M.e₂ * M.e₂ = y⁻¹ • M.e₂ := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · rw [NonAssocAlgebra.mem_nonzeroIdempotents_iff, NonAssocAlgebra.isNonzeroIdempotent_iff]
    have hne : y • M.e₂ ≠ 0 := fun h ↦ hy (by simpa [Alg.ext_iff] using h)
    simp only [hne, hy, ne_eq, not_false_eq_true, true_and]
    exact M.smul_mul_self_eq_smul_iff hy M.e₂

/-- Over an arbitrary field `F`, if `x ≠ 0`, then `M.mkVec x y` is a nonzero idempotent of `M.Alg`
iff `M.mkVec 1 (y / x) * M.mkVec 1 (y / x) = x⁻¹ • M.mkVec 1 (y / x)`. -/
theorem mkVec_mem_nonzeroIdempotents_iff_of_ne_zero {x : F} (hx : x ≠ 0) (y : F) :
    M.mkVec x y ∈ NonAssocAlgebra.nonzeroIdempotents M.Alg ↔
      M.mkVec 1 (y / x) * M.mkVec 1 (y / x) = x⁻¹ • M.mkVec 1 (y / x) := by
  have hmk : M.mkVec x y = x • M.mkVec 1 (y / x) := by ext <;> simp [mul_div_cancel₀ _ hx]
  have hne : M.mkVec x y ≠ 0 := fun h ↦ hx (by simpa [Alg.ext_iff] using congrArg Alg.fst h)
  rw [NonAssocAlgebra.mem_nonzeroIdempotents_iff, NonAssocAlgebra.isNonzeroIdempotent_iff,
    and_iff_right hne, hmk]
  exact M.smul_mul_self_eq_smul_iff hx (M.mkVec 1 (y / x))

/-- Complete membership characterization of nonzero idempotents of `M.Alg` over a field `F`. -/
theorem mem_nonzeroIdempotents_alg_iff (u : M.Alg) :
    u ∈ NonAssocAlgebra.nonzeroIdempotents M.Alg ↔
      (∃ y : F, M.evalCharCubic y = 0 ∧ M.evalIdemScale y ≠ 0 ∧
        u = (M.evalIdemScale y)⁻¹ • M.mkVec 1 y) ∨
        (M.α₄ = 0 ∧ M.β₄ ≠ 0 ∧ u = M.β₄⁻¹ • M.e₂) := by
  have he2 : M.e₂ = M.mkVec 0 1 := by ext <;> simp
  refine ⟨fun hu ↦ ?_, ?_⟩
  · rcases eq_or_ne u.fst 0 with hfst | hfst
    · right
      have huEq : u = u.snd • M.e₂ := by ext <;> simp [hfst]
      rw [huEq, M.smul_e₂_mem_nonzeroIdempotents_iff] at hu
      rcases hu with ⟨hsnd, hmul⟩
      rw [he2, M.mkVec_mul_self_eq_smul_iff_isSubalgebraEigenCoords,
        M.isSubalgebraEigenCoords_zero_one_iff] at hmul
      rcases hmul with ⟨hα₄, hβ₄eq⟩
      exact ⟨hα₄, hβ₄eq ▸ inv_ne_zero hsnd, by rw [huEq, ← hβ₄eq, inv_inv]⟩
    · left
      have huEq : u = M.mkVec u.fst u.snd := by ext <;> simp
      rw [huEq, M.mkVec_mem_nonzeroIdempotents_iff_of_ne_zero hfst,
        M.mkVec_mul_self_eq_smul_iff_isSubalgebraEigenCoords,
        M.isSubalgebraEigenCoords_one_iff] at hu
      rcases hu with ⟨hl, hp⟩
      refine ⟨u.snd / u.fst, hp, hl ▸ inv_ne_zero hfst, ?_⟩
      rw [← hl, inv_inv]; ext <;> simp [mul_div_cancel₀ _ hfst]
  · rintro (⟨y, hy, hl, rfl⟩ | ⟨hα₄, hβ₄, rfl⟩)
    · have hne : (M.evalIdemScale y)⁻¹ ≠ 0 := inv_ne_zero hl
      have heq : (M.evalIdemScale y)⁻¹ • M.mkVec 1 y =
          M.mkVec (M.evalIdemScale y)⁻¹ ((M.evalIdemScale y)⁻¹ * y) := by ext <;> simp
      rw [heq, M.mkVec_mem_nonzeroIdempotents_iff_of_ne_zero hne, mul_div_cancel_left₀ _ hne,
        inv_inv, M.mkVec_mul_self_eq_smul_iff_isSubalgebraEigenCoords,
        M.isSubalgebraEigenCoords_one_iff]
      exact ⟨rfl, hy⟩
    · rw [M.smul_e₂_mem_nonzeroIdempotents_iff, inv_inv, he2,
        M.mkVec_mul_self_eq_smul_iff_isSubalgebraEigenCoords,
        M.isSubalgebraEigenCoords_zero_one_iff]
      exact ⟨inv_ne_zero hβ₄, hα₄, rfl⟩

/-- Over an arbitrary field `F`, if `M.α₄ ≠ 0` or `M.β₄ = 0`, then `nonzeroIdempotents M.Alg`
equals `{(M.evalIdemScale y)⁻¹ • M.mkVec 1 y | (y : F) (_ : M.evalCharCubic y = 0)
(_ : M.evalIdemScale y ≠ 0)}`. -/
theorem nonzeroIdempotents_alg_eq_of_alpha4_ne_zero_or_beta4_eq_zero (h : M.α₄ ≠ 0 ∨ M.β₄ = 0) :
    NonAssocAlgebra.nonzeroIdempotents M.Alg =
      {(M.evalIdemScale y)⁻¹ • M.mkVec 1 y |
        (y : F) (_ : M.evalCharCubic y = 0) (_ : M.evalIdemScale y ≠ 0)} := by
  ext u; rw [M.mem_nonzeroIdempotents_alg_iff]
  exact ⟨fun hu ↦ hu.elim (fun ⟨y, hy, hl, hu⟩ ↦ ⟨y, hy, hl, hu.symm⟩)
      (fun ⟨hα₄, hβ₄, _⟩ ↦ (h.elim (· hα₄) hβ₄).elim),
    fun ⟨y, hy, hl, hu⟩ ↦ Or.inl ⟨y, hy, hl, hu.symm⟩⟩

/-- Over an arbitrary field `F`, if `M.α₄ = 0` and `M.β₄ ≠ 0`, then `nonzeroIdempotents M.Alg`
equals `{(M.evalIdemScale y)⁻¹ • M.mkVec 1 y | (y : F) (_ : M.evalCharCubic y = 0)
(_ : M.evalIdemScale y ≠ 0)} ∪ {M.β₄⁻¹ • M.e₂}`. -/
theorem nonzeroIdempotents_alg_eq_of_alpha4_eq_zero_and_beta4_ne_zero (hα₄ : M.α₄ = 0)
    (hβ₄ : M.β₄ ≠ 0) :
    NonAssocAlgebra.nonzeroIdempotents M.Alg =
      {(M.evalIdemScale y)⁻¹ • M.mkVec 1 y |
        (y : F) (_ : M.evalCharCubic y = 0) (_ : M.evalIdemScale y ≠ 0)} ∪ {M.β₄⁻¹ • M.e₂} := by
  ext u; rw [M.mem_nonzeroIdempotents_alg_iff, Set.mem_union, Set.mem_singleton_iff]
  exact ⟨fun hu ↦ hu.elim (fun ⟨y, hy, hl, hu⟩ ↦ Or.inl ⟨y, hy, hl, hu.symm⟩)
      (fun ⟨_, _, hu⟩ ↦ Or.inr hu),
    fun hu ↦ hu.elim (fun ⟨y, hy, hl, hu⟩ ↦ Or.inl ⟨y, hy, hl, hu.symm⟩)
      (fun hu ↦ Or.inr ⟨hα₄, hβ₄, hu⟩)⟩

/-- Explicit bijection between `{y | M.evalCharCubic y = 0 ∧ M.evalIdemScale y ≠ 0}` and
`NonAssocAlgebra.nonzeroIdempotents M.Alg` when `M.α₄ ≠ 0` or `M.β₄ = 0`. -/
def nonzeroIdempotentsEquivOfAlpha4NeZeroOrBeta4EqZero (h : M.α₄ ≠ 0 ∨ M.β₄ = 0) :
    {y : F | M.evalCharCubic y = 0 ∧ M.evalIdemScale y ≠ 0} ≃
      NonAssocAlgebra.nonzeroIdempotents M.Alg where
  toFun y := ⟨(M.evalIdemScale y.1)⁻¹ • M.mkVec 1 y.1,
    (M.mem_nonzeroIdempotents_alg_iff _).mpr (Or.inl ⟨y.1, y.2.1, y.2.2, rfl⟩)⟩
  invFun u := ⟨u.1.snd / u.1.fst, by
    rcases (M.mem_nonzeroIdempotents_alg_iff u.1).mp u.2 with ⟨y, hy, hl, hu⟩ | ⟨hα₄, hβ₄, _⟩
    · have hdiv : u.1.snd / u.1.fst = y := by
        rw [hu]; simp [mul_div_cancel_left₀ _ (inv_ne_zero hl)]
      exact hdiv.symm ▸ ⟨hy, hl⟩
    · exact (h.elim (· hα₄) hβ₄).elim⟩
  left_inv y := Subtype.ext <| by simp [mul_div_cancel_left₀ _ (inv_ne_zero y.2.2)]
  right_inv u := Subtype.ext <| by
    rcases (M.mem_nonzeroIdempotents_alg_iff u.1).mp u.2 with ⟨y, _, hl, hu⟩ | ⟨hα₄, hβ₄, _⟩
    · have hdiv : u.1.snd / u.1.fst = y := by
        rw [hu]; simp [mul_div_cancel_left₀ _ (inv_ne_zero hl)]
      dsimp only; rw [hdiv, ← hu]
    · exact (h.elim (· hα₄) hβ₄).elim

/-- Evaluation of `nonzeroIdempotentsEquivOfAlpha4NeZeroOrBeta4EqZero`. -/
@[simp, grind =] theorem nonzeroIdempotentsEquivOfAlpha4NeZeroOrBeta4EqZero_apply
    (h : M.α₄ ≠ 0 ∨ M.β₄ = 0) (y : {y : F | M.evalCharCubic y = 0 ∧ M.evalIdemScale y ≠ 0}) :
    (M.nonzeroIdempotentsEquivOfAlpha4NeZeroOrBeta4EqZero h y : M.Alg) =
      (M.evalIdemScale y.1)⁻¹ • M.mkVec 1 y.1 := rfl

/-- Inverse evaluation of `nonzeroIdempotentsEquivOfAlpha4NeZeroOrBeta4EqZero`. -/
@[simp, grind =] theorem nonzeroIdempotentsEquivOfAlpha4NeZeroOrBeta4EqZero_symm_apply
    (h : M.α₄ ≠ 0 ∨ M.β₄ = 0) (u : NonAssocAlgebra.nonzeroIdempotents M.Alg) :
    ((M.nonzeroIdempotentsEquivOfAlpha4NeZeroOrBeta4EqZero h).symm u : F) = u.1.snd / u.1.fst :=
  rfl

/-- Bijection between `Option {y | M.evalCharCubic y = 0 ∧ M.evalIdemScale y ≠ 0}` and
`NonAssocAlgebra.nonzeroIdempotents M.Alg` when `M.α₄ = 0` and `M.β₄ ≠ 0`. -/
noncomputable def nonzeroIdempotentsEquivOfAlpha4EqZeroAndBeta4NeZero (hα₄ : M.α₄ = 0)
    (hβ₄ : M.β₄ ≠ 0) :
    Option {y : F | M.evalCharCubic y = 0 ∧ M.evalIdemScale y ≠ 0} ≃
      NonAssocAlgebra.nonzeroIdempotents M.Alg :=
  Equiv.ofBijective
    (fun o ↦ match o with
      | none => ⟨M.β₄⁻¹ • M.e₂,
          (M.mem_nonzeroIdempotents_alg_iff _).mpr (Or.inr ⟨hα₄, hβ₄, rfl⟩)⟩
      | some y => ⟨(M.evalIdemScale y.1)⁻¹ • M.mkVec 1 y.1,
          (M.mem_nonzeroIdempotents_alg_iff _).mpr (Or.inl ⟨y.1, y.2.1, y.2.2, rfl⟩)⟩)
    ⟨by
        rintro (_ | y₁) (_ | y₂) h
        · rfl
        · have h0 : (0 : F) = (M.evalIdemScale y₂.1)⁻¹ := by
            simpa using congrArg (fun v ↦ v.1.fst) h
          exact (inv_ne_zero y₂.2.2 h0.symm).elim
        · have h0 : (M.evalIdemScale y₁.1)⁻¹ = 0 := by simpa using congrArg (fun v ↦ v.1.fst) h
          exact (inv_ne_zero y₁.2.2 h0).elim
        · have hfst : (M.evalIdemScale y₁.1)⁻¹ = (M.evalIdemScale y₂.1)⁻¹ := by
            simpa using congrArg (fun v ↦ v.1.fst) h
          have hsnd : (M.evalIdemScale y₁.1)⁻¹ * y₁.1 = (M.evalIdemScale y₂.1)⁻¹ * y₂.1 := by
            simpa using congrArg (fun v ↦ v.1.snd) h
          rw [hfst] at hsnd
          exact congrArg some (Subtype.ext (mul_left_cancel₀ (inv_ne_zero y₂.2.2) hsnd)),
      fun u ↦ by
        rcases (M.mem_nonzeroIdempotents_alg_iff u.1).mp u.2 with ⟨y, hy, hl, hu⟩ | ⟨_, _, hu⟩
        · exact ⟨some ⟨y, hy, hl⟩, Subtype.ext hu.symm⟩
        · exact ⟨none, Subtype.ext hu.symm⟩⟩

/-- Evaluation of `nonzeroIdempotentsEquivOfAlpha4EqZeroAndBeta4NeZero` at `none`. -/
@[simp, grind =] theorem nonzeroIdempotentsEquivOfAlpha4EqZeroAndBeta4NeZero_none (hα₄ : M.α₄ = 0)
    (hβ₄ : M.β₄ ≠ 0) :
    (M.nonzeroIdempotentsEquivOfAlpha4EqZeroAndBeta4NeZero hα₄ hβ₄ none : M.Alg) =
      M.β₄⁻¹ • M.e₂ := rfl

/-- Evaluation of `nonzeroIdempotentsEquivOfAlpha4EqZeroAndBeta4NeZero` at `some y`. -/
@[simp, grind =] theorem nonzeroIdempotentsEquivOfAlpha4EqZeroAndBeta4NeZero_some (hα₄ : M.α₄ = 0)
    (hβ₄ : M.β₄ ≠ 0) (y : {y : F | M.evalCharCubic y = 0 ∧ M.evalIdemScale y ≠ 0}) :
    (M.nonzeroIdempotentsEquivOfAlpha4EqZeroAndBeta4NeZero hα₄ hβ₄ (some y) : M.Alg) =
      (M.evalIdemScale y.1)⁻¹ • M.mkVec 1 y.1 := rfl

/-- When `M.α₄ ≠ 0` or `M.β₄ = 0`, the extended cardinality of `nonzeroIdempotents M.Alg` equals
the extended cardinality of `{y | M.evalCharCubic y = 0 ∧ M.evalIdemScale y ≠ 0}`. -/
theorem encard_nonzeroIdempotents_alg_eq_of_alpha4_ne_zero_or_beta4_eq_zero
    (h : M.α₄ ≠ 0 ∨ M.β₄ = 0) :
    (NonAssocAlgebra.nonzeroIdempotents M.Alg).encard =
      {y : F | M.evalCharCubic y = 0 ∧ M.evalIdemScale y ≠ 0}.encard :=
  (ENat.card_congr (M.nonzeroIdempotentsEquivOfAlpha4NeZeroOrBeta4EqZero h)).symm

/-- When `M.α₄ = 0` and `M.β₄ ≠ 0`, the extended cardinality of `nonzeroIdempotents M.Alg` equals
`{y | M.evalCharCubic y = 0 ∧ M.evalIdemScale y ≠ 0}.encard + 1`. -/
theorem encard_nonzeroIdempotents_alg_eq_of_alpha4_eq_zero_and_beta4_ne_zero (hα₄ : M.α₄ = 0)
    (hβ₄ : M.β₄ ≠ 0) :
    (NonAssocAlgebra.nonzeroIdempotents M.Alg).encard =
      {y : F | M.evalCharCubic y = 0 ∧ M.evalIdemScale y ≠ 0}.encard + 1 := by
  have heq : (NonAssocAlgebra.nonzeroIdempotents M.Alg).encard =
      ENat.card (Option {y : F | M.evalCharCubic y = 0 ∧ M.evalIdemScale y ≠ 0}) :=
    (ENat.card_congr (M.nonzeroIdempotentsEquivOfAlpha4EqZeroAndBeta4NeZero hα₄ hβ₄)).symm
  rw [heq, enat_card_option]; rfl

private lemma mem_zero_one_two_three_top_of_le_three {n : ℕ∞} (h : n ≤ 3) :
    n ∈ ({0, 1, 2, 3, ⊤} : Set ℕ∞) := by
  obtain ⟨k, rfl, hk⟩ := ENat.le_natCast_iff.mp (show n ≤ (3 : ℕ) from h)
  interval_cases k <;> simp

/-- Over any infinite field `F`, `M.Alg` has `0`, `1`, `2`, `3`, or infinitely many (`⊤`) nonzero
idempotents. -/
theorem encard_nonzeroIdempotents_alg_mem [Infinite F] :
    (NonAssocAlgebra.nonzeroIdempotents M.Alg).encard ∈ ({0, 1, 2, 3, ⊤} : Set ℕ∞) := by
  have hsub : {y : F | M.evalCharCubic y = 0 ∧ M.evalIdemScale y ≠ 0} =
      {y : F | M.evalCharCubic y = 0} ∩ {y : F | M.evalIdemScale y ≠ 0} := rfl
  rcases ne_or_eq M.α₄ 0 with hα₄ | hα₄
  · rw [M.encard_nonzeroIdempotents_alg_eq_of_alpha4_ne_zero_or_beta4_eq_zero (Or.inl hα₄), hsub]
    refine mem_zero_one_two_three_top_of_le_three
      ((Set.encard_le_encard Set.inter_subset_left).trans ?_)
    rw [M.setOf_evalCharCubic_eq_zero]
    exact Polynomial.encard_cubicRootSet_le_three_of_not_all_zero fun h ↦ hα₄ h.1
  · by_cases hall : M.α₂ + M.α₃ - M.β₄ = 0 ∧ M.α₁ - M.β₂ - M.β₃ = 0 ∧ -M.β₁ = 0
    · rcases hall with ⟨h1, h2, h3⟩
      have hsum : M.α₂ + M.α₃ = M.β₄ := by linear_combination h1
      have hp (y : F) : M.evalCharCubic y = 0 := by
        rw [evalCharCubic_eq_evalCubic, Polynomial.evalCubic_apply, hα₄, h1, h2, h3]; ring
      rcases eq_or_ne M.β₄ 0 with hβ₄ | hβ₄
      · rw [M.encard_nonzeroIdempotents_alg_eq_of_alpha4_ne_zero_or_beta4_eq_zero (Or.inr hβ₄)]
        have hlam (y : F) : M.evalIdemScale y = M.α₁ := by
          rw [evalIdemScale_def, hα₄, hsum, hβ₄]; ring
        rcases eq_or_ne M.α₁ 0 with hα₁ | hα₁
        · rw [show {y : F | M.evalCharCubic y = 0 ∧ M.evalIdemScale y ≠ 0} = ∅ by
            ext y; simp [hp y, hlam y, hα₁]]; simp
        · rw [show {y : F | M.evalCharCubic y = 0 ∧ M.evalIdemScale y ≠ 0} = Set.univ by
            ext y; simp [hp y, hlam y, hα₁], Set.Infinite.encard_eq Set.infinite_univ]; simp
      · rw [M.encard_nonzeroIdempotents_alg_eq_of_alpha4_eq_zero_and_beta4_ne_zero hα₄ hβ₄]
        have hset : {y : F | M.evalCharCubic y = 0 ∧ M.evalIdemScale y ≠ 0} =
            Set.univ \ {-M.α₁ / M.β₄} := by
          ext y
          simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, hp y,
            true_and, evalIdemScale_def, hα₄, hsum, zero_mul, zero_add, ne_eq]
          refine not_congr ⟨fun hy ↦ mul_left_cancel₀ hβ₄
            (by rw [mul_div_cancel₀ _ hβ₄]; linear_combination hy),
            fun hy ↦ by rw [hy, mul_div_cancel₀ _ hβ₄, neg_add_cancel]⟩
        rw [hset, (Set.Infinite.sdiff Set.infinite_univ (Set.finite_singleton _)).encard_eq]; simp
    · have hle2 : {y : F | M.evalCharCubic y = 0 ∧ M.evalIdemScale y ≠ 0}.encard ≤ 2 := by
        rw [hsub]
        refine (Set.encard_le_encard Set.inter_subset_left).trans ?_
        rw [M.setOf_evalCharCubic_eq_zero, hα₄, Polynomial.cubicRootSet_zero_left]
        exact Polynomial.encard_quadRootSet_le_two_of_not_all_zero hall
      rcases eq_or_ne M.β₄ 0 with hβ₄ | hβ₄
      · rw [M.encard_nonzeroIdempotents_alg_eq_of_alpha4_ne_zero_or_beta4_eq_zero (Or.inr hβ₄)]
        exact mem_zero_one_two_three_top_of_le_three (hle2.trans (by decide))
      · rw [M.encard_nonzeroIdempotents_alg_eq_of_alpha4_eq_zero_and_beta4_ne_zero hα₄ hβ₄]
        exact mem_zero_one_two_three_top_of_le_three (add_le_add_left hle2 1)

/-- Specialization of `encard_nonzeroIdempotents_alg_mem` to quadratically and cubically closed
fields. -/
theorem encard_nonzeroIdempotents_alg_mem_of_quadCubicClosed (hF : IsQuadCubicClosedField F) :
    (NonAssocAlgebra.nonzeroIdempotents M.Alg).encard ∈ ({0, 1, 2, 3, ⊤} : Set ℕ∞) := by
  have : Infinite F := hF.infinite
  exact M.encard_nonzeroIdempotents_alg_mem
end NonzeroIdempotentsOverField

end StructMatrix

section AbstractIdempotentSpectrum
variable {F A : Type*} [Field F] [NonUnitalNonAssocRing A] [Module F A]
  [IsScalarTower F A A] [SMulCommClass F A A]
/-- Over any infinite field `F`, any two-dimensional non-associative algebra `A` has `0`, `1`,
`2`, `3`, or infinitely many (`⊤`) nonzero idempotents. -/
theorem encard_nonzeroIdempotents_mem_of_finrank_eq_two [Infinite F]
    (hdim : Module.finrank F A = 2) :
    (NonAssocAlgebra.nonzeroIdempotents A).encard ∈ ({0, 1, 2, 3, ⊤} : Set ℕ∞) := by
  obtain ⟨M, ⟨e⟩⟩ := exists_algEquiv_structMatrix hdim
  rw [NonAssocAlgebra.encard_nonzeroIdempotents_congr e]
  exact M.encard_nonzeroIdempotents_alg_mem

/-- Specialization of `encard_nonzeroIdempotents_mem_of_finrank_eq_two` to quadratically and
cubically closed fields. -/
theorem encard_nonzeroIdempotents_mem_of_finrank_eq_two_of_quadCubicClosed
    (hF : IsQuadCubicClosedField F) (hdim : Module.finrank F A = 2) :
    (NonAssocAlgebra.nonzeroIdempotents A).encard ∈ ({0, 1, 2, 3, ⊤} : Set ℕ∞) := by
  have : Infinite F := hF.infinite
  exact encard_nonzeroIdempotents_mem_of_finrank_eq_two hdim
end AbstractIdempotentSpectrum

end TwoDimAlgebra
