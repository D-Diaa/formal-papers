module

public import PaperLib.LinearAlgebra.BilinearForm.CotangentLagrangian

import TauCeti.LinearAlgebra.QuadraticForm.Radical

/-!
# Quadratic Potentials and Potential Lagrangian Submodules

Over an arbitrary commutative ring `R`, every Lagrangian submodule of the algebraic cotangent
module `M × Module.Dual R M` complementary to `cotangentFiber R M` is the graph of a unique
symmetric bilinear form `B : LinearMap.BilinForm R M`. Such a graph arises from a scalar
quadratic generating function `Q : QuadraticForm R M` precisely when `B = Q.polarBilin`. Unlike
over fields of characteristic different from `2`, polarization `Q ↦ Q.polarBilin` over a general
commutative ring need be neither surjective (diagonal values satisfy `B x x = 2 * Q x`) nor
injective (in the presence of nonzero `2`-torsion).

This module develops potential graphs, quadratic potentials for bilinear forms, and potential
Lagrangian submodules across arbitrary commutative rings, rings in which `2` is invertible, and
free `R`-modules of arbitrary rank without any assumption on `2`, together with arithmetic (`ℤ`)
and characteristic-`2` (`ZMod 2`) separation and non-uniqueness witnesses.

## Main declarations

- `PaperLib.QuadraticMap.potentialGraph`: the potential graph `LinearMap.graph Q.polarBilin` inside
  `M × Module.Dual R M` associated to `Q : QuadraticForm R M`.
- `PaperLib.LinearMap.BilinForm.IsQuadraticPotentialFor`,
  `PaperLib.LinearMap.BilinForm.HasQuadraticPotential`: predicates asserting that
  `Q : QuadraticForm R M` is a quadratic potential for `B` (`Q.polarBilin = B`) and that `B` admits
  such a quadratic potential.
- `PaperLib.LinearMap.BilinForm.IsPotentialLagrangian`: predicate asserting that a cotangent
  submodule `L ≤ M × Module.Dual R M` equals `PaperLib.QuadraticMap.potentialGraph Q` for some
  `Q : QuadraticForm R M`.
- `PaperLib.QuadraticMap.isLagrangian_potentialGraph`,
  `PaperLib.QuadraticMap.isCompl_potentialGraph_cotangentFiber`,
  `PaperLib.LinearMap.BilinForm.isPotentialLagrangian_cotangentZeroSection`,
  `PaperLib.LinearMap.BilinForm.not_isPotentialLagrangian_cotangentFiber`: symplectic and
  transversality properties of potential graphs, zero section, and cotangent fiber.
- `PaperLib.LinearMap.BilinForm.HasQuadraticPotential.isSymm`,
  `PaperLib.LinearMap.BilinForm.HasQuadraticPotential.exists_apply_self_eq_two_mul`,
  `PaperLib.LinearMap.BilinForm.HasQuadraticPotential.isAlt_of_two_eq_zero`,
  `PaperLib.LinearMap.BilinForm.HasQuadraticPotential.isAlt_of_charTwo`: symmetry and diagonal
  parity necessary conditions, forcing alternating forms whenever `(2 : R) = 0`.
- `PaperLib.QuadraticMap.polarBilin_eq_iff_of_two_mul_eq_zero`,
  `PaperLib.QuadraticMap.eq_of_potentialGraph_eq`,
  `PaperLib.QuadraticMap.exists_ne_zero_potentialGraph_eq_zero_zmod_two`: uniqueness of quadratic
  potentials in the absence of nonzero `2`-torsion, contrasted with non-uniqueness over `ZMod 2`.
- `PaperLib.LinearMap.BilinForm.hasQuadraticPotential_iff_isSymm`,
  `PaperLib.LinearMap.BilinForm.existsUnique_polarBilin_eq_of_isSymm`,
  `PaperLib.LinearMap.BilinForm.isPotentialLagrangian_iff_isLagrangian_and_isCompl`: complete
  characterization and uniqueness over rings with `[Invertible (2 : R)]` (and `IsUnit (2 : R)`).
- `PaperLib.Module.Basis.quadraticPotential`, `PaperLib.Module.Basis.quadraticPotential_def`,
  `PaperLib.Module.Basis.quadraticPotential_apply`, `PaperLib.Module.Basis.quadraticPotential_sum`,
  `PaperLib.Module.Basis.polarBilin_quadraticPotential`,
  `PaperLib.LinearMap.BilinForm.hasQuadraticPotential_iff_isSymm_and_even_of_free`,
  `PaperLib.LinearMap.BilinForm.isPotentialLagrangian_graph_iff_of_free`: explicit upper-triangular
  basis potential construction, coordinate expansion, and exact classification over free
  `R`-modules of arbitrary rank in arbitrary characteristic.
- `PaperLib.LinearMap.BilinForm.hasQuadraticPotential_mul_iff_isUnit_two`,
  `PaperLib.LinearMap.BilinForm.not_isPotentialLagrangian_graph_mul_int`,
  `PaperLib.LinearMap.BilinForm.not_isPotentialLagrangian_graph_mul_zmod_two`: rank-`1` separation
  of transverse Lagrangian submodules from potential Lagrangian submodules over `ℤ` and `ZMod 2`.

## Source correspondence

- `sec:quadratic_potential` (`subsec:polar_forms_parity`,
  `subsec:quadratic_potential_existence`): quadratic potentials, potential graphs, parity
  obstructions, and classification theorems on cotangent modules.
- `def:quadratic_potential_lagrangian`: `PaperLib.QuadraticMap.potentialGraph`,
  `PaperLib.QuadraticMap.potentialGraph_def`, `PaperLib.QuadraticMap.mem_potentialGraph_iff`,
  `PaperLib.LinearMap.BilinForm.IsQuadraticPotentialFor`,
  `PaperLib.LinearMap.BilinForm.isQuadraticPotentialFor_def`,
  `PaperLib.LinearMap.BilinForm.isQuadraticPotentialFor_iff`,
  `PaperLib.LinearMap.BilinForm.HasQuadraticPotential`,
  `PaperLib.LinearMap.BilinForm.hasQuadraticPotential_def`,
  `PaperLib.LinearMap.BilinForm.hasQuadraticPotential_iff`,
  `PaperLib.LinearMap.BilinForm.IsPotentialLagrangian`,
  `PaperLib.LinearMap.BilinForm.isPotentialLagrangian_def`,
  `PaperLib.LinearMap.BilinForm.isPotentialLagrangian_iff`.
- `prop:quadratic_potential_parity_uniqueness`: `PaperLib.QuadraticMap.polarBilin_zero`,
  `PaperLib.QuadraticMap.potentialGraph_zero`, `PaperLib.QuadraticMap.polarBilin_apply_self`,
  `PaperLib.QuadraticMap.isLagrangian_potentialGraph`,
  `PaperLib.QuadraticMap.isCompl_potentialGraph_cotangentFiber`,
  `PaperLib.LinearMap.BilinForm.IsPotentialLagrangian.isLagrangian`,
  `PaperLib.LinearMap.BilinForm.IsPotentialLagrangian.isCompl_cotangentFiber`,
  `PaperLib.LinearMap.BilinForm.isPotentialLagrangian_graph_iff`,
  `PaperLib.LinearMap.BilinForm.isPotentialLagrangian_cotangentZeroSection`,
  `PaperLib.LinearMap.BilinForm.not_isPotentialLagrangian_cotangentFiber`,
  `PaperLib.LinearMap.BilinForm.IsQuadraticPotentialFor.isSymm`,
  `PaperLib.LinearMap.BilinForm.IsQuadraticPotentialFor.apply_self_eq_two_mul`,
  `PaperLib.LinearMap.BilinForm.HasQuadraticPotential.isSymm`,
  `PaperLib.LinearMap.BilinForm.HasQuadraticPotential.exists_apply_self_eq_two_mul`,
  `PaperLib.LinearMap.BilinForm.HasQuadraticPotential.isAlt_of_two_eq_zero`,
  `PaperLib.LinearMap.BilinForm.HasQuadraticPotential.isAlt_of_charTwo`,
  `PaperLib.QuadraticMap.eq_of_polarBilin_eq_of_two_mul_eq_zero`,
  `PaperLib.QuadraticMap.polarBilin_eq_iff_of_two_mul_eq_zero`,
  `PaperLib.QuadraticMap.eq_of_potentialGraph_eq_of_two_mul_eq_zero`,
  `PaperLib.QuadraticMap.potentialGraph_eq_iff_eq_of_two_mul_eq_zero`,
  `PaperLib.QuadraticMap.polarBilin_injective_of_noZeroSMulDivisors`,
  `PaperLib.QuadraticMap.eq_of_potentialGraph_eq`, `PaperLib.QuadraticMap.sq_zmod_two_ne_zero`,
  `PaperLib.QuadraticMap.polarBilin_sq_zmod_two`,
  `PaperLib.QuadraticMap.potentialGraph_sq_zmod_two`,
  `PaperLib.QuadraticMap.exists_ne_zero_potentialGraph_eq_zero_zmod_two`.
- `thm:quadratic_potential_classification`:
  `PaperLib.LinearMap.BilinForm.polarBilin_invOf_two_smul_toQuadraticMap`,
  `PaperLib.LinearMap.BilinForm.eq_invOf_two_smul_toQuadraticMap_iff_polarBilin_eq`,
  `PaperLib.LinearMap.BilinForm.existsUnique_polarBilin_eq_of_isSymm`,
  `PaperLib.LinearMap.BilinForm.hasQuadraticPotential_iff_isSymm`,
  `PaperLib.LinearMap.BilinForm.isPotentialLagrangian_iff_isLagrangian_and_isCompl`,
  `PaperLib.LinearMap.BilinForm.hasQuadraticPotential_iff_isSymm_of_isUnit_two`,
  `PaperLib.LinearMap.BilinForm.isPotentialLagrangian_iff_of_isUnit_two`,
  `PaperLib.Module.Basis.quadraticPotential`, `PaperLib.Module.Basis.quadraticPotential_def`,
  `PaperLib.Module.Basis.quadraticPotential_basis`, `PaperLib.Module.Basis.quadraticPotential_sum`,
  `PaperLib.Module.Basis.quadraticPotential_apply`,
  `PaperLib.Module.Basis.polarBilin_quadraticPotential`,
  `PaperLib.LinearMap.BilinForm.hasQuadraticPotential_iff_isSymm_and_even_of_free`,
  `PaperLib.LinearMap.BilinForm.isPotentialLagrangian_graph_iff_of_free`.
- `prop:quadratic_potential_separation`:
  `PaperLib.LinearMap.BilinForm.hasQuadraticPotential_mul_iff_isUnit_two`,
  `PaperLib.LinearMap.BilinForm.isPotentialLagrangian_graph_mul_iff_isUnit_two`,
  `PaperLib.LinearMap.BilinForm.not_isPotentialLagrangian_graph_mul_int`,
  `PaperLib.LinearMap.BilinForm.not_isPotentialLagrangian_graph_mul_zmod_two`,
  `PaperLib.LinearMap.BilinForm.exists_isPotentialLagrangian_ne_zeroSection`,
  `PaperLib.LinearMap.BilinForm.exists_isLagrangian_isCompl_not_isPotentialLagrangian`.
- `rem:two_torsion_vs_two_divisibility`:
  `PaperLib.QuadraticMap.polarBilin_eq_iff_of_two_mul_eq_zero`,
  `PaperLib.LinearMap.BilinForm.hasQuadraticPotential_iff_isSymm_and_even_of_free`,
  `PaperLib.LinearMap.BilinForm.hasQuadraticPotential_iff_isSymm_of_isUnit_two`,
  `PaperLib.LinearMap.BilinForm.isPotentialLagrangian_iff_of_isUnit_two`,
  `PaperLib.LinearMap.BilinForm.not_isPotentialLagrangian_graph_mul_int`,
  `PaperLib.LinearMap.BilinForm.not_isPotentialLagrangian_graph_mul_zmod_two`,
  `PaperLib.QuadraticMap.exists_ne_zero_potentialGraph_eq_zero_zmod_two`.
-/

public section

open LinearMap (BilinForm)
open Module (Basis)
open QuadraticMap
open PaperLib.LinearMap.BilinForm

/-! ### Part A: Potential Graphs, Quadratic Potentials, and Parity Uniqueness -/

namespace PaperLib.QuadraticMap

section PolarGeneral

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]

/-- The polar bilinear map of the zero quadratic map is `0`. -/
@[simp]
theorem polarBilin_zero : (0 : QuadraticMap R M N).polarBilin = 0 :=
  LinearMap.ext₂ fun _ _ ↦ by simp [QuadraticMap.polar]

end PolarGeneral

section PotentialGraph

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Diagonal evaluation of the polar bilinear form: `Q.polarBilin x x = 2 * Q x`. -/
theorem polarBilin_apply_self (Q : QuadraticForm R M) (x : M) :
    Q.polarBilin x x = 2 * Q x := by
  rw [polarBilin_apply_apply, polar_self, two_smul, two_mul]

/-- The potential graph `{(x, Q.polarBilin x) : x ∈ M}` inside `M × Module.Dual R M`
associated to a quadratic form `Q : QuadraticForm R M`. -/
@[expose]
def potentialGraph (Q : QuadraticForm R M) : Submodule R (M × Module.Dual R M) :=
  LinearMap.graph Q.polarBilin

/-- Definitional equality unfolding `PaperLib.QuadraticMap.potentialGraph`. -/
lemma potentialGraph_def (Q : QuadraticForm R M) :
    potentialGraph Q = LinearMap.graph Q.polarBilin := rfl

/-- Membership in `potentialGraph Q` holds iff the covector component equals `Q.polarBilin x.1`. -/
@[simp, grind =]
lemma mem_potentialGraph_iff {Q : QuadraticForm R M} {x : M × Module.Dual R M} :
    x ∈ potentialGraph Q ↔ x.2 = Q.polarBilin x.1 := by
  rw [potentialGraph_def, LinearMap.mem_graph_iff]

/-- The potential graph of the zero quadratic form is `cotangentZeroSection R M`. -/
@[simp]
theorem potentialGraph_zero :
    potentialGraph (0 : QuadraticForm R M) = cotangentZeroSection R M := by
  ext x
  simp

/-- Two quadratic forms have equal potential graphs if and only if their polar bilinear forms
coincide. -/
theorem potentialGraph_eq_iff {Q₁ Q₂ : QuadraticForm R M} :
    potentialGraph Q₁ = potentialGraph Q₂ ↔ Q₁.polarBilin = Q₂.polarBilin := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [potentialGraph_def, potentialGraph_def, h]⟩
  ext x y
  have hx : (x, Q₁.polarBilin x) ∈ potentialGraph Q₂ := h ▸ mem_potentialGraph_iff.mpr rfl
  exact DFunLike.congr_fun (mem_potentialGraph_iff.mp hx) y

/-- Every potential graph `potentialGraph Q` is Lagrangian with respect to `cotangent R M`. -/
theorem isLagrangian_potentialGraph (Q : QuadraticForm R M) :
    IsLagrangian (cotangent R M) (potentialGraph Q) := by
  rw [potentialGraph_def, isLagrangian_cotangent_graph_iff]
  exact Q.isSymm_polarBilin

/-- Every potential graph `potentialGraph Q` is complementary to `cotangentFiber R M`. -/
theorem isCompl_potentialGraph_cotangentFiber (Q : QuadraticForm R M) :
    IsCompl (potentialGraph Q) (cotangentFiber R M) := by
  rw [potentialGraph_def]
  exact isCompl_graph_cotangentFiber Q.polarBilin

/-- Over a commutative ring without nonzero `2`-torsion, a quadratic form is uniquely determined
by its polar bilinear form. -/
theorem eq_of_polarBilin_eq_of_two_mul_eq_zero (h2 : ∀ r : R, 2 * r = 0 → r = 0)
    {Q₁ Q₂ : QuadraticForm R M} (h : Q₁.polarBilin = Q₂.polarBilin) : Q₁ = Q₂ := by
  ext x
  refine sub_eq_zero.mp (h2 (Q₁ x - Q₂ x) ?_)
  have hx : Q₁.polarBilin x x = Q₂.polarBilin x x := LinearMap.congr_fun₂ h x x
  rw [polarBilin_apply_self Q₁, polarBilin_apply_self Q₂] at hx
  rw [mul_sub, sub_eq_zero]
  exact hx

/-- Over a commutative ring without nonzero `2`-torsion, two quadratic forms have equal polar
bilinear forms if and only if they are equal. -/
theorem polarBilin_eq_iff_of_two_mul_eq_zero (h2 : ∀ r : R, 2 * r = 0 → r = 0)
    {Q₁ Q₂ : QuadraticForm R M} :
    Q₁.polarBilin = Q₂.polarBilin ↔ Q₁ = Q₂ :=
  ⟨eq_of_polarBilin_eq_of_two_mul_eq_zero h2, fun h ↦ h ▸ rfl⟩

/-- Over a commutative ring without nonzero `2`-torsion, a quadratic form is uniquely determined
by its potential graph. -/
theorem eq_of_potentialGraph_eq_of_two_mul_eq_zero (h2 : ∀ r : R, 2 * r = 0 → r = 0)
    {Q₁ Q₂ : QuadraticForm R M} (h : potentialGraph Q₁ = potentialGraph Q₂) : Q₁ = Q₂ :=
  eq_of_polarBilin_eq_of_two_mul_eq_zero h2 (potentialGraph_eq_iff.mp h)

/-- Over a commutative ring without nonzero `2`-torsion, two quadratic forms have equal potential
graphs if and only if they are equal. -/
theorem potentialGraph_eq_iff_eq_of_two_mul_eq_zero (h2 : ∀ r : R, 2 * r = 0 → r = 0)
    {Q₁ Q₂ : QuadraticForm R M} :
    potentialGraph Q₁ = potentialGraph Q₂ ↔ Q₁ = Q₂ :=
  ⟨eq_of_potentialGraph_eq_of_two_mul_eq_zero h2, fun h ↦ h ▸ rfl⟩

/-- When `ℕ` acts torsion-freely on `R`, `QuadraticMap.polarBilin` is injective on
`QuadraticForm R M`. -/
theorem polarBilin_injective_of_noZeroSMulDivisors [NoZeroSMulDivisors ℕ R] :
    Function.Injective (QuadraticMap.polarBilin : QuadraticForm R M → LinearMap.BilinForm R M) :=
  fun _ _ ↦ eq_of_polarBilin_eq_of_two_mul_eq_zero fun r hr ↦ by
    have hnsmul : (2 : ℕ) • r = 0 := by rwa [two_nsmul, ← two_mul]
    exact (smul_eq_zero.mp hnsmul).resolve_left (by decide)

/-- When `ℕ` acts torsion-freely on `R`, equality of potential graphs implies equality of
quadratic forms. -/
theorem eq_of_potentialGraph_eq [NoZeroSMulDivisors ℕ R] {Q₁ Q₂ : QuadraticForm R M}
    (h : potentialGraph Q₁ = potentialGraph Q₂) : Q₁ = Q₂ :=
  polarBilin_injective_of_noZeroSMulDivisors (potentialGraph_eq_iff.mp h)

end PotentialGraph

section CharTwoNonUniqueness

/-- Over `ZMod 2`, the squaring quadratic form `x ↦ x * x` is nonzero. -/
theorem sq_zmod_two_ne_zero : (QuadraticMap.sq : QuadraticForm (ZMod 2) (ZMod 2)) ≠ 0 := by
  intro h
  have h1 : (QuadraticMap.sq : QuadraticForm (ZMod 2) (ZMod 2)) 1 = 0 := by rw [h]; rfl
  revert h1
  decide

/-- Over `ZMod 2`, the squaring quadratic form `x ↦ x * x` has identically zero polar form. -/
@[simp]
theorem polarBilin_sq_zmod_two :
    (QuadraticMap.sq : QuadraticForm (ZMod 2) (ZMod 2)).polarBilin = 0 :=
  LinearMap.ext₂ fun x y ↦ by
    have h2 : (2 : ZMod 2) = 0 := rfl
    calc
      (QuadraticMap.sq : QuadraticForm (ZMod 2) (ZMod 2)).polarBilin x y
          = (x + y) * (x + y) - x * x - y * y := rfl
      _ = (2 : ZMod 2) * (x * y) := by ring
      _ = 0 := by rw [h2, zero_mul]

/-- Over `ZMod 2`, the nonzero quadratic form `QuadraticMap.sq` has the same potential graph as
`0`, namely `cotangentZeroSection (ZMod 2) (ZMod 2)`. -/
theorem potentialGraph_sq_zmod_two :
    potentialGraph (QuadraticMap.sq : QuadraticForm (ZMod 2) (ZMod 2)) =
      potentialGraph (0 : QuadraticForm (ZMod 2) (ZMod 2)) :=
  potentialGraph_eq_iff.mpr (by simp)

/-- Characteristic-`2` non-uniqueness witness: on `ZMod 2`, there exists a nonzero quadratic form
whose polar bilinear form vanishes and whose potential graph coincides with that of `0`. -/
theorem exists_ne_zero_potentialGraph_eq_zero_zmod_two :
    ∃ Q : QuadraticForm (ZMod 2) (ZMod 2),
      Q ≠ 0 ∧ Q.polarBilin = 0 ∧
        potentialGraph Q = potentialGraph (0 : QuadraticForm (ZMod 2) (ZMod 2)) :=
  ⟨QuadraticMap.sq, sq_zmod_two_ne_zero, polarBilin_sq_zmod_two, potentialGraph_sq_zmod_two⟩

end CharTwoNonUniqueness

end PaperLib.QuadraticMap

open PaperLib.QuadraticMap

namespace PaperLib.LinearMap.BilinForm

section PotentialPredicatesDefs

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable {Q : QuadraticForm R M} {B : LinearMap.BilinForm R M}
variable {L : Submodule R (M × Module.Dual R M)}

/-- A quadratic form `Q : QuadraticForm R M` is a quadratic potential for a bilinear form `B` if
its polar bilinear form `Q.polarBilin` equals `B`. -/
@[expose]
def IsQuadraticPotentialFor (Q : QuadraticForm R M) (B : LinearMap.BilinForm R M) : Prop :=
  Q.polarBilin = B

/-- Definitional equality unfolding `PaperLib.LinearMap.BilinForm.IsQuadraticPotentialFor`. -/
lemma isQuadraticPotentialFor_def (Q : QuadraticForm R M) (B : LinearMap.BilinForm R M) :
    IsQuadraticPotentialFor Q B = (Q.polarBilin = B) := rfl

/-- Normal-form characterization of `PaperLib.LinearMap.BilinForm.IsQuadraticPotentialFor`. -/
@[simp, grind =]
lemma isQuadraticPotentialFor_iff :
    IsQuadraticPotentialFor Q B ↔ Q.polarBilin = B := Iff.rfl

/-- A bilinear form `B` on `M` admits a quadratic potential if `B = Q.polarBilin` for some
quadratic form `Q : QuadraticForm R M`. -/
@[expose]
def HasQuadraticPotential (B : LinearMap.BilinForm R M) : Prop :=
  ∃ Q : QuadraticForm R M, Q.polarBilin = B

/-- Definitional equality unfolding `PaperLib.LinearMap.BilinForm.HasQuadraticPotential`. -/
lemma hasQuadraticPotential_def (B : LinearMap.BilinForm R M) :
    HasQuadraticPotential B = (∃ Q : QuadraticForm R M, Q.polarBilin = B) := rfl

/-- Normal-form characterization of `PaperLib.LinearMap.BilinForm.HasQuadraticPotential`. -/
@[grind =]
lemma hasQuadraticPotential_iff :
    HasQuadraticPotential B ↔ ∃ Q : QuadraticForm R M, Q.polarBilin = B := Iff.rfl

/-- Equivalence between `HasQuadraticPotential B` and existence of `Q` satisfying
`IsQuadraticPotentialFor Q B`. -/
lemma hasQuadraticPotential_iff_exists_isQuadraticPotentialFor :
    HasQuadraticPotential B ↔ ∃ Q : QuadraticForm R M, IsQuadraticPotentialFor Q B := Iff.rfl

/-- A submodule `L` of `M × Module.Dual R M` is a potential Lagrangian submodule if
`L = potentialGraph Q` for some quadratic form `Q : QuadraticForm R M`. -/
@[expose]
def IsPotentialLagrangian (L : Submodule R (M × Module.Dual R M)) : Prop :=
  ∃ Q : QuadraticForm R M, L = potentialGraph Q

/-- Definitional equality unfolding `PaperLib.LinearMap.BilinForm.IsPotentialLagrangian`. -/
lemma isPotentialLagrangian_def (L : Submodule R (M × Module.Dual R M)) :
    IsPotentialLagrangian L = (∃ Q : QuadraticForm R M, L = potentialGraph Q) := rfl

/-- Normal-form characterization of `PaperLib.LinearMap.BilinForm.IsPotentialLagrangian`. -/
@[grind =]
lemma isPotentialLagrangian_iff :
    IsPotentialLagrangian L ↔ ∃ Q : QuadraticForm R M, L = potentialGraph Q := Iff.rfl

end PotentialPredicatesDefs

end PaperLib.LinearMap.BilinForm

namespace PaperLib.QuadraticMap

section PolarPotentialLemmas

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Every quadratic form `Q` is a quadratic potential for its own polar form `Q.polarBilin`. -/
lemma isQuadraticPotentialFor_polarBilin (Q : QuadraticForm R M) :
    IsQuadraticPotentialFor Q Q.polarBilin := rfl

/-- Every polar bilinear form `Q.polarBilin` admits `Q` as a quadratic potential. -/
lemma hasQuadraticPotential_polarBilin (Q : QuadraticForm R M) :
    HasQuadraticPotential Q.polarBilin := ⟨Q, rfl⟩

/-- Every potential graph `potentialGraph Q` is a potential Lagrangian submodule. -/
lemma isPotentialLagrangian_potentialGraph (Q : QuadraticForm R M) :
    IsPotentialLagrangian (potentialGraph Q) := ⟨Q, rfl⟩

end PolarPotentialLemmas

end PaperLib.QuadraticMap

namespace PaperLib.LinearMap.BilinForm

section PotentialPredicates

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable {Q : QuadraticForm R M} {B B₁ B₂ : LinearMap.BilinForm R M}
variable {L : Submodule R (M × Module.Dual R M)}

/-- If `Q` is a quadratic potential for `B`, then `B` is symmetric. -/
theorem IsQuadraticPotentialFor.isSymm (h : IsQuadraticPotentialFor Q B) : B.IsSymm :=
  isQuadraticPotentialFor_iff.mp h ▸ Q.isSymm_polarBilin

/-- Exact diagonal identity `B x x = 2 * Q x` when `Q` is a quadratic potential for `B`. -/
theorem IsQuadraticPotentialFor.apply_self_eq_two_mul (h : IsQuadraticPotentialFor Q B) (x : M) :
    B x x = 2 * Q x :=
  isQuadraticPotentialFor_iff.mp h ▸ polarBilin_apply_self Q x

/-- If `Q` is a quadratic potential for `B`, then `B` admits a quadratic potential. -/
lemma IsQuadraticPotentialFor.hasQuadraticPotential (h : IsQuadraticPotentialFor Q B) :
    HasQuadraticPotential B := ⟨Q, h⟩

/-- The zero bilinear form admits `0` as a quadratic potential. -/
theorem hasQuadraticPotential_zero : HasQuadraticPotential (0 : LinearMap.BilinForm R M) :=
  ⟨0, polarBilin_zero⟩

/-- Bilinear forms admitting quadratic potentials are closed under addition. -/
theorem HasQuadraticPotential.add (h₁ : HasQuadraticPotential B₁)
    (h₂ : HasQuadraticPotential B₂) : HasQuadraticPotential (B₁ + B₂) := by
  obtain ⟨Q₁, rfl⟩ := hasQuadraticPotential_iff.mp h₁
  obtain ⟨Q₂, rfl⟩ := hasQuadraticPotential_iff.mp h₂
  exact ⟨Q₁ + Q₂, LinearMap.ext₂ fun x y ↦ QuadraticMap.polar_add Q₁ Q₂ x y⟩

/-- Bilinear forms admitting quadratic potentials are closed under negation. -/
theorem HasQuadraticPotential.neg (h : HasQuadraticPotential B) :
    HasQuadraticPotential (-B) := by
  obtain ⟨Q, rfl⟩ := hasQuadraticPotential_iff.mp h
  exact ⟨-Q, LinearMap.ext₂ fun x y ↦ QuadraticMap.polar_neg Q x y⟩

/-- Bilinear forms admitting quadratic potentials are closed under subtraction. -/
theorem HasQuadraticPotential.sub (h₁ : HasQuadraticPotential B₁)
    (h₂ : HasQuadraticPotential B₂) : HasQuadraticPotential (B₁ - B₂) :=
  sub_eq_add_neg B₁ B₂ ▸ h₁.add h₂.neg

/-- Bilinear forms admitting quadratic potentials are closed under scalar multiplication. -/
theorem HasQuadraticPotential.smul (r : R) (h : HasQuadraticPotential B) :
    HasQuadraticPotential (r • B) := by
  obtain ⟨Q, rfl⟩ := hasQuadraticPotential_iff.mp h
  exact ⟨r • Q, LinearMap.ext₂ fun x y ↦ QuadraticMap.polar_smul Q r x y⟩

/-- Every potential Lagrangian submodule is Lagrangian with respect to `cotangent R M`. -/
theorem IsPotentialLagrangian.isLagrangian (hL : IsPotentialLagrangian L) :
    IsLagrangian (cotangent R M) L := by
  obtain ⟨Q, rfl⟩ := isPotentialLagrangian_iff.mp hL
  exact isLagrangian_potentialGraph Q

/-- Every potential Lagrangian submodule is complementary to `cotangentFiber R M`. -/
theorem IsPotentialLagrangian.isCompl_cotangentFiber (hL : IsPotentialLagrangian L) :
    IsCompl L (cotangentFiber R M) := by
  obtain ⟨Q, rfl⟩ := isPotentialLagrangian_iff.mp hL
  exact isCompl_potentialGraph_cotangentFiber Q

/-- The graph `LinearMap.graph B` is a potential Lagrangian submodule if and only if `B` admits a
quadratic potential. -/
theorem isPotentialLagrangian_graph_iff :
    IsPotentialLagrangian (LinearMap.graph B) ↔ HasQuadraticPotential B := by
  refine ⟨fun ⟨Q, hQ⟩ ↦ ⟨Q, ?_⟩, fun ⟨Q, hQ⟩ ↦ ⟨Q, hQ ▸ (potentialGraph_def Q).symm⟩⟩
  ext x y
  have hx : (x, Q.polarBilin x) ∈ LinearMap.graph B :=
    hQ ▸ mem_potentialGraph_iff.mpr rfl
  exact DFunLike.congr_fun ((B.mem_graph_iff (x, Q.polarBilin x)).mp hx) y

/-- The zero section `cotangentZeroSection R M` is unconditionally a potential Lagrangian
submodule. -/
theorem isPotentialLagrangian_cotangentZeroSection :
    IsPotentialLagrangian (cotangentZeroSection R M) :=
  ⟨0, potentialGraph_zero.symm⟩

/-- On any nontrivial `R`-module `M`, the cotangent fiber `cotangentFiber R M` is not a potential
Lagrangian submodule. -/
theorem not_isPotentialLagrangian_cotangentFiber [Nontrivial M] :
    ¬ IsPotentialLagrangian (cotangentFiber R M) := by
  rintro ⟨Q, hQ⟩
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : M)
  have hmem : (x₀, Q.polarBilin x₀) ∈ cotangentFiber R M :=
    hQ ▸ mem_potentialGraph_iff.mpr rfl
  exact hx₀ (mem_cotangentFiber_iff.mp hmem)

/-- Every bilinear form admitting a quadratic potential is symmetric. -/
theorem HasQuadraticPotential.isSymm (hB : HasQuadraticPotential B) : B.IsSymm := by
  obtain ⟨Q, hQ⟩ := hasQuadraticPotential_iff_exists_isQuadraticPotentialFor.mp hB
  exact hQ.isSymm

/-- **Diagonal parity obstruction**: if `B` admits a quadratic potential, every diagonal value
`B x x` lies in `2 * R`. -/
theorem HasQuadraticPotential.exists_apply_self_eq_two_mul (hB : HasQuadraticPotential B)
    (x : M) : ∃ r : R, B x x = 2 * r := by
  obtain ⟨Q, hQ⟩ := hasQuadraticPotential_iff_exists_isQuadraticPotentialFor.mp hB
  exact ⟨Q x, hQ.apply_self_eq_two_mul x⟩

/-- Whenever `(2 : R) = 0` (in characteristic `2` or in the zero ring), every bilinear form
admitting a quadratic potential is alternating. -/
theorem HasQuadraticPotential.isAlt_of_two_eq_zero (hB : HasQuadraticPotential B)
    (h2 : (2 : R) = 0) : B.IsAlt := fun x ↦ by
  obtain ⟨r, hr⟩ := hB.exists_apply_self_eq_two_mul x
  rw [hr, h2, zero_mul]

/-- In characteristic `2`, every bilinear form admitting a quadratic potential is alternating. -/
theorem HasQuadraticPotential.isAlt_of_charTwo [CharP R 2] (hB : HasQuadraticPotential B) :
    B.IsAlt :=
  hB.isAlt_of_two_eq_zero CharTwo.two_eq_zero

end PotentialPredicates

/-! ### Part B: Classification over Rings with `2` Invertible -/

section TwoInvertible

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable {B : LinearMap.BilinForm R M} {L : Submodule R (M × Module.Dual R M)}

/-- When `2` is invertible in `R` and `B` is symmetric, `(⅟(2 : R)) • B.toQuadraticMap` has polar
bilinear form equal to `B`. -/
theorem polarBilin_invOf_two_smul_toQuadraticMap [Invertible (2 : R)] (hB : B.IsSymm) :
    ((⅟(2 : R)) • B.toQuadraticMap).polarBilin = B := by
  ext x y
  simp [QuadraticMap.polar_smul, LinearMap.BilinMap.polar_toQuadraticMap, hB.eq y x, ← two_mul]

/-- When `2` is invertible in `R` and `B` is symmetric, `Q` is a quadratic potential for `B` if
and only if `Q = (⅟(2 : R)) • B.toQuadraticMap`. -/
theorem eq_invOf_two_smul_toQuadraticMap_iff_polarBilin_eq [Invertible (2 : R)] (hB : B.IsSymm)
    {Q : QuadraticForm R M} :
    Q.polarBilin = B ↔ Q = (⅟(2 : R)) • B.toQuadraticMap := by
  refine ⟨fun hQ ↦ ?_, fun hQ ↦ hQ ▸ polarBilin_invOf_two_smul_toQuadraticMap hB⟩
  refine eq_of_polarBilin_eq_of_two_mul_eq_zero
    (fun r hr ↦ by simpa [mul_assoc] using congrArg (⅟(2 : R) * ·) hr)
    (hQ.trans (polarBilin_invOf_two_smul_toQuadraticMap hB).symm)

/-- When `2` is invertible in `R`, every symmetric bilinear form admits a unique quadratic
potential. -/
theorem existsUnique_polarBilin_eq_of_isSymm [Invertible (2 : R)] (hB : B.IsSymm) :
    ∃! Q : QuadraticForm R M, Q.polarBilin = B :=
  ⟨(⅟(2 : R)) • B.toQuadraticMap, polarBilin_invOf_two_smul_toQuadraticMap hB,
    fun _ hQ ↦ (eq_invOf_two_smul_toQuadraticMap_iff_polarBilin_eq hB).mp hQ⟩

/-- When `2` is invertible in `R`, a bilinear form admits a quadratic potential if and only if it
is symmetric. -/
theorem hasQuadraticPotential_iff_isSymm [Invertible (2 : R)] :
    HasQuadraticPotential B ↔ B.IsSymm :=
  ⟨HasQuadraticPotential.isSymm,
    fun hB ↦ ⟨(⅟(2 : R)) • B.toQuadraticMap, polarBilin_invOf_two_smul_toQuadraticMap hB⟩⟩

/-- **Potential Lagrangian classification (`2` invertible)**: `L ≤ M × Module.Dual R M` is a
potential Lagrangian submodule if and only if `L` is Lagrangian for `cotangent R M` and
complementary to `cotangentFiber R M`. -/
theorem isPotentialLagrangian_iff_isLagrangian_and_isCompl [Invertible (2 : R)] :
    IsPotentialLagrangian L ↔ IsLagrangian (cotangent R M) L ∧ IsCompl L (cotangentFiber R M) := by
  refine ⟨fun hL ↦ ⟨hL.isLagrangian, hL.isCompl_cotangentFiber⟩, fun ⟨hLag, hC⟩ ↦ ?_⟩
  obtain ⟨A, hSymm, rfl⟩ := isLagrangian_and_isCompl_cotangentFiber_iff.mp ⟨hLag, hC⟩
  exact isPotentialLagrangian_graph_iff.mpr (hasQuadraticPotential_iff_isSymm.mpr hSymm)

/-- Unit-`2` version of `hasQuadraticPotential_iff_isSymm` taking `IsUnit (2 : R)`. -/
theorem hasQuadraticPotential_iff_isSymm_of_isUnit_two (h2 : IsUnit (2 : R)) :
    HasQuadraticPotential B ↔ B.IsSymm := by
  obtain ⟨_⟩ := h2.nonempty_invertible
  exact hasQuadraticPotential_iff_isSymm

/-- Unit-`2` version of `isPotentialLagrangian_iff_isLagrangian_and_isCompl` taking
`IsUnit (2 : R)`. -/
theorem isPotentialLagrangian_iff_of_isUnit_two (h2 : IsUnit (2 : R)) :
    IsPotentialLagrangian L ↔ IsLagrangian (cotangent R M) L ∧ IsCompl L (cotangentFiber R M) := by
  obtain ⟨_⟩ := h2.nonempty_invertible
  exact isPotentialLagrangian_iff_isLagrangian_and_isCompl

end TwoInvertible

end PaperLib.LinearMap.BilinForm

/-! ### Part C: Upper-Triangular Basis Potential and Free-Module Classification -/

namespace PaperLib.Module.Basis

section UpperTriangularPotential

variable {ι R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

private noncomputable def upperTriangularBilin (b : Module.Basis ι R M) (r : ι → ι → Prop)
    (B : LinearMap.BilinForm R M) (c : ι → R) : LinearMap.BilinForm R M :=
  b.constr R fun i ↦ b.constr R fun j ↦
    @ite _ (i = j) (Classical.propDecidable _) (c i)
      (@ite _ (r i j) (Classical.propDecidable _) (B (b i) (b j)) 0)

private lemma upperTriangularBilin_basis (b : Module.Basis ι R M) (r : ι → ι → Prop)
    (B : LinearMap.BilinForm R M) (c : ι → R) (i j : ι) [Decidable (i = j)] [Decidable (r i j)] :
    upperTriangularBilin b r B c (b i) (b j) =
      if i = j then c i else if r i j then B (b i) (b j) else 0 := by
  rw [upperTriangularBilin, b.constr_basis, b.constr_basis]
  congr

/-- Explicit upper-triangular quadratic potential associated to a basis `b : Module.Basis ι R M`,
a relation `r : ι → ι → Prop`, a bilinear form `B`, and diagonal half-values `c : ι → R`. -/
@[expose]
noncomputable def quadraticPotential (b : Module.Basis ι R M) (r : ι → ι → Prop)
    (B : LinearMap.BilinForm R M) (c : ι → R) : QuadraticForm R M :=
  LinearMap.BilinMap.toQuadraticMap <| b.constr R fun i ↦ b.constr R fun j ↦
    @ite _ (i = j) (Classical.propDecidable _) (c i)
      (@ite _ (r i j) (Classical.propDecidable _) (B (b i) (b j)) 0)

/-- Definitional formula unfolding `PaperLib.Module.Basis.quadraticPotential` as `toQuadraticMap`
of the upper-triangular bilinear form constructed on `b`. -/
lemma quadraticPotential_def (b : Module.Basis ι R M) (r : ι → ι → Prop)
    (B : LinearMap.BilinForm R M) (c : ι → R) :
    quadraticPotential b r B c =
      LinearMap.BilinMap.toQuadraticMap (b.constr R fun i ↦ b.constr R fun j ↦
        @ite _ (i = j) (Classical.propDecidable _) (c i)
          (@ite _ (r i j) (Classical.propDecidable _) (B (b i) (b j)) 0)) :=
  rfl

private lemma quadraticPotential_eq_toQuadraticMap (b : Module.Basis ι R M) (r : ι → ι → Prop)
    (B : LinearMap.BilinForm R M) (c : ι → R) :
    quadraticPotential b r B c = (upperTriangularBilin b r B c).toQuadraticMap := rfl

/-- Evaluating `quadraticPotential b r B c` on a basis vector `b i` returns `c i`. -/
@[simp, grind =]
theorem quadraticPotential_basis (b : Module.Basis ι R M) (r : ι → ι → Prop)
    (B : LinearMap.BilinForm R M) (c : ι → R) (i : ι) :
    quadraticPotential b r B c (b i) = c i := by
  classical
  simp [quadraticPotential_eq_toQuadraticMap, upperTriangularBilin_basis]

/-- Coordinate expansion of `quadraticPotential b r B c` on any finite linear combination
`∑ i ∈ s, x i • b i` into diagonal squares and strict upper-triangular cross terms. -/
theorem quadraticPotential_sum (b : Module.Basis ι R M) (r : ι → ι → Prop) [Std.Irrefl r]
    [∀ i j, Decidable (r i j)] (B : LinearMap.BilinForm R M) (c : ι → R)
    (s : Finset ι) (x : ι → R) :
    quadraticPotential b r B c (∑ i ∈ s, x i • b i) =
      (∑ i ∈ s, c i * x i ^ 2) +
        ∑ p ∈ (s ×ˢ s).filter (fun p ↦ r p.1 p.2), B (b p.1) (b p.2) * x p.1 * x p.2 := by
  classical
  let U := upperTriangularBilin b r B c
  have hU : quadraticPotential b r B c (∑ i ∈ s, x i • b i) =
      ∑ p ∈ s ×ˢ s, x p.1 * x p.2 * U (b p.1) (b p.2) := by
    change U (∑ i ∈ s, x i • b i) (∑ j ∈ s, x j • b j) = _
    rw [map_sum, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← LinearMap.flip_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.flip_apply, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  rw [hU]
  have hsplit :
      (∑ p ∈ s ×ˢ s, x p.1 * x p.2 * U (b p.1) (b p.2)) =
        (∑ p ∈ s ×ˢ s, if p.1 = p.2 then c p.1 * x p.1 ^ 2 else 0) +
          ∑ p ∈ s ×ˢ s, if r p.1 p.2 then B (b p.1) (b p.2) * x p.1 * x p.2 else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    rintro ⟨i, j⟩ _
    dsimp only [U]
    rw [upperTriangularBilin_basis]
    by_cases hp : i = j
    · subst hp
      have hirr : ¬ r i i := irrefl i
      simp [hirr]
      ring
    · by_cases hr : r i j
      · simp [hp, hr]
        ring
      · simp [hp, hr]
  rw [hsplit]
  congr 1
  · rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp [hi]
  · rw [Finset.sum_filter]

/-- Coordinate evaluation of `quadraticPotential b r B c` on an arbitrary vector `v : M` in terms
of the finitely supported basis coordinates `b.repr v`. -/
theorem quadraticPotential_apply (b : Module.Basis ι R M) (r : ι → ι → Prop) [Std.Irrefl r]
    [∀ i j, Decidable (r i j)] (B : LinearMap.BilinForm R M) (c : ι → R) (v : M) :
    quadraticPotential b r B c v =
      (∑ i ∈ (b.repr v).support, c i * b.repr v i ^ 2) +
        ∑ p ∈ ((b.repr v).support ×ˢ (b.repr v).support).filter (fun p ↦ r p.1 p.2),
          B (b p.1) (b p.2) * b.repr v p.1 * b.repr v p.2 := by
  conv_lhs => rw [← b.linearCombination_repr v, Finsupp.linearCombination_apply, Finsupp.sum]
  exact quadraticPotential_sum b r B c (b.repr v).support (b.repr v)

/-- Under a strict total order `r` on `ι` (in particular any well-ordering), if `B` is symmetric
and `B (b i) (b i) = 2 * c i` for every `i`, then `quadraticPotential b r B c` has polar bilinear
form `B`. -/
theorem polarBilin_quadraticPotential (b : Module.Basis ι R M) (r : ι → ι → Prop)
    [IsStrictTotalOrder ι r] {B : LinearMap.BilinForm R M} (hB : B.IsSymm)
    {c : ι → R} (hc : ∀ i, B (b i) (b i) = 2 * c i) :
    (quadraticPotential b r B c).polarBilin = B := by
  classical
  rw [quadraticPotential_eq_toQuadraticMap, LinearMap.BilinMap.polarBilin_toQuadraticMap]
  refine b.ext fun i ↦ b.ext fun j ↦ ?_
  simp only [LinearMap.add_apply, LinearMap.flip_apply, upperTriangularBilin_basis]
  rcases trichotomous_of r i j with hij | rfl | hji
  · have hne : i ≠ j := by rintro rfl; exact irrefl i hij
    have hnji : ¬ r j i := asymm hij
    simp [hne, hne.symm, hij, hnji]
  · simp [hc i, two_mul]
  · have hne : i ≠ j := by rintro rfl; exact irrefl i hji
    have hnij : ¬ r i j := asymm hji
    simp [hne, hne.symm, hji, hnij, hB.eq (b j) (b i)]

end UpperTriangularPotential

end PaperLib.Module.Basis

open PaperLib.Module.Basis

namespace PaperLib.LinearMap.BilinForm

section FreeModuleClassification

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Free R M]
variable {B : LinearMap.BilinForm R M}

/-- **Free-module quadratic potential theorem**: over any commutative ring `R` and any free
`R`-module `M` (of arbitrary rank and characteristic), `B` admits a quadratic potential if and
only if `B` is symmetric and every diagonal value `B x x` lies in `2 * R`. -/
theorem hasQuadraticPotential_iff_isSymm_and_even_of_free :
    HasQuadraticPotential B ↔ B.IsSymm ∧ ∀ x : M, ∃ r : R, B x x = 2 * r := by
  refine ⟨fun hB ↦ ⟨hB.isSymm, hB.exists_apply_self_eq_two_mul⟩, fun ⟨hSymm, heven⟩ ↦ ?_⟩
  let b := Module.Free.chooseBasis R M
  let c : Module.Free.ChooseBasisIndex R M → R := fun i ↦ (heven (b i)).choose
  have hc : ∀ i, B (b i) (b i) = 2 * c i := fun i ↦ (heven (b i)).choose_spec
  exact ⟨quadraticPotential b WellOrderingRel B c,
    polarBilin_quadraticPotential b WellOrderingRel hSymm hc⟩

/-- On a free `R`-module `M`, the graph `LinearMap.graph B` is a potential Lagrangian submodule if
and only if it is Lagrangian for `cotangent R M` and every `B x x` lies in `2 * R`. -/
theorem isPotentialLagrangian_graph_iff_of_free :
    IsPotentialLagrangian (LinearMap.graph B) ↔
      IsLagrangian (cotangent R M) (LinearMap.graph B) ∧ ∀ x : M, ∃ r : R, B x x = 2 * r := by
  rw [isPotentialLagrangian_graph_iff, hasQuadraticPotential_iff_isSymm_and_even_of_free,
    isLagrangian_cotangent_graph_iff]

end FreeModuleClassification

/-! ### Part D: Arithmetic and Characteristic-`2` Separation Witnesses -/

section Separation

/-- Over any commutative ring `R`, the multiplication bilinear form `LinearMap.mul R R` admits a
quadratic potential if and only if `2` is a unit in `R`. -/
theorem hasQuadraticPotential_mul_iff_isUnit_two {R : Type*} [CommRing R] :
    HasQuadraticPotential (LinearMap.mul R R : LinearMap.BilinForm R R) ↔ IsUnit (2 : R) := by
  refine ⟨fun h ↦ ?_, fun h2 ↦
    (hasQuadraticPotential_iff_isSymm_of_isUnit_two
      (B := (LinearMap.mul R R : LinearMap.BilinForm R R)) h2).mpr ⟨fun x y ↦ by simp [mul_comm]⟩⟩
  obtain ⟨r, hr⟩ := h.exists_apply_self_eq_two_mul (1 : R)
  have hmul : (2 : R) * r = 1 := by simpa using hr.symm
  exact IsUnit.of_mul_eq_one r hmul

/-- Over any commutative ring `R`, `LinearMap.graph (LinearMap.mul R R)` is a potential Lagrangian
submodule if and only if `2` is a unit in `R`. -/
theorem isPotentialLagrangian_graph_mul_iff_isUnit_two {R : Type*} [CommRing R] :
    IsPotentialLagrangian (LinearMap.graph (LinearMap.mul R R)) ↔ IsUnit (2 : R) :=
  (isPotentialLagrangian_graph_iff (B := (LinearMap.mul R R : LinearMap.BilinForm R R))).trans
    hasQuadraticPotential_mul_iff_isUnit_two

/-- **Arithmetic separation over `ℤ`**: `LinearMap.graph (LinearMap.mul ℤ ℤ)` is Lagrangian for
`cotangent ℤ ℤ` and complementary to `cotangentFiber ℤ ℤ`, yet is not a potential Lagrangian
submodule. -/
theorem not_isPotentialLagrangian_graph_mul_int :
    IsLagrangian (cotangent ℤ ℤ) (LinearMap.graph (LinearMap.mul ℤ ℤ)) ∧
      IsCompl (LinearMap.graph (LinearMap.mul ℤ ℤ)) (cotangentFiber ℤ ℤ) ∧
      ¬ IsPotentialLagrangian (LinearMap.graph (LinearMap.mul ℤ ℤ)) := by
  refine ⟨isLagrangian_cotangent_graph_iff.mpr ⟨fun x y ↦ by simp [mul_comm]⟩,
    isCompl_graph_cotangentFiber (LinearMap.mul ℤ ℤ), ?_⟩
  rw [isPotentialLagrangian_graph_mul_iff_isUnit_two, Int.isUnit_iff]
  omega

/-- **Characteristic-`2` separation over `ZMod 2`**: the graph of multiplication on `ZMod 2` is
Lagrangian for `cotangent (ZMod 2) (ZMod 2)` and complementary to
`cotangentFiber (ZMod 2) (ZMod 2)`, yet is not a potential Lagrangian submodule. -/
theorem not_isPotentialLagrangian_graph_mul_zmod_two :
    IsLagrangian (cotangent (ZMod 2) (ZMod 2))
        (LinearMap.graph (LinearMap.mul (ZMod 2) (ZMod 2))) ∧
      IsCompl (LinearMap.graph (LinearMap.mul (ZMod 2) (ZMod 2)))
        (cotangentFiber (ZMod 2) (ZMod 2)) ∧
      ¬ IsPotentialLagrangian (LinearMap.graph (LinearMap.mul (ZMod 2) (ZMod 2))) := by
  refine ⟨isLagrangian_cotangent_graph_iff.mpr ⟨fun x y ↦ by simp [mul_comm]⟩,
    isCompl_graph_cotangentFiber (LinearMap.mul (ZMod 2) (ZMod 2)), ?_⟩
  rw [isPotentialLagrangian_graph_mul_iff_isUnit_two]
  have h2 : (2 : ZMod 2) = 0 := rfl
  rw [h2]
  exact not_isUnit_zero

/-- Nontrivial positive witness: over every nontrivial commutative ring `R` (in any
characteristic, without assuming `2` invertible), `Fin 2 → R` carries a potential Lagrangian
submodule distinct from `cotangentZeroSection R (Fin 2 → R)`. -/
theorem exists_isPotentialLagrangian_ne_zeroSection (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ L : Submodule R ((Fin 2 → R) × Module.Dual R (Fin 2 → R)),
      IsPotentialLagrangian L ∧ L ≠ cotangentZeroSection R (Fin 2 → R) := by
  let Q : QuadraticForm R (Fin 2 → R) := QuadraticMap.proj (R := R) (A := R) 0 1
  refine ⟨potentialGraph Q, isPotentialLagrangian_potentialGraph Q, fun h ↦ ?_⟩
  let e₀ : Fin 2 → R := fun i ↦ if i = 0 then 1 else 0
  let e₁ : Fin 2 → R := fun i ↦ if i = 1 then 1 else 0
  have hmem : (e₀, Q.polarBilin e₀) ∈ cotangentZeroSection R (Fin 2 → R) :=
    h ▸ mem_potentialGraph_iff.mpr rfl
  have h0 : Q.polarBilin e₀ = 0 := mem_cotangentZeroSection_iff.mp hmem
  have hzero : Q.polarBilin e₀ e₁ = 0 := by rw [h0, LinearMap.zero_apply]
  have hone : Q.polarBilin e₀ e₁ = 1 := by
    simp [Q, e₀, e₁, QuadraticMap.polar]
  exact one_ne_zero (hone.symm.trans hzero)

/-- Nontrivial negative separation witness: over every commutative ring `R` in which `2` is not a
unit (such as `ℤ` or `ZMod 2`), there exists a cotangent submodule that is Lagrangian and
complementary to the cotangent fiber, yet is not a potential Lagrangian submodule. -/
theorem exists_isLagrangian_isCompl_not_isPotentialLagrangian
    {R : Type*} [CommRing R] (h2 : ¬ IsUnit (2 : R)) :
    ∃ L : Submodule R (R × Module.Dual R R),
      IsLagrangian (cotangent R R) L ∧ IsCompl L (cotangentFiber R R) ∧
        ¬ IsPotentialLagrangian L :=
  ⟨LinearMap.graph (LinearMap.mul R R),
    isLagrangian_cotangent_graph_iff.mpr ⟨fun x y ↦ by simp [mul_comm]⟩,
    isCompl_graph_cotangentFiber (LinearMap.mul R R),
    fun h ↦ h2 (isPotentialLagrangian_graph_mul_iff_isUnit_two.mp h)⟩

end Separation

end PaperLib.LinearMap.BilinForm
