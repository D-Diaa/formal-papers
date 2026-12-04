module

public import PaperLib.Algebra.Algebra.CrossedProduct.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import TauCeti.Algebra.CrossedProduct.Noncommutative.Restriction
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Units
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff

/-!
# Internal Gradings, Unique-Product Domains, and Trivial Units of Crossed Products

For a normalized crossed system `c : CrossedSystem k D G` over a commutative semiring `k` with
(possibly noncommutative) coefficient `k`-algebra `D`, this module develops internal gradings,
degree-neutral restricted crossed-product subalgebras, homogeneous unit characterizations,
Passman--Higman zero-divisor and trivial-units theorems, and torsion counterexamples:

1. **Fiber gradings and homogeneous projections (`gradeByD`, `gradeBy`, `gradeD`, `grade`,
   `gradeByMul`, `gradeProj`, `decomposeDLinearEquiv`)**: left `D`-submodules and `k`-submodules
   supported on fibers of `f : G → ι`, left `D`-linear fiber projections, idempotence and
   orthogonality, finite-support sum recovery, and left `D`-linear direct-sum decomposition.
2. **Internal graded-algebra structure, degree-neutral subalgebra, and homogeneous units**:
   `SetLike.GradedMonoid`, `DirectSum.IsInternal`, and `GradedAlgebra` instances for
   `gradeByMul c deg` (`deg : G →* M`), `gradeBy c (f ∘ Additive.ofMul)` (`f : Additive G →+ ι`),
   and `grade c`; injectivity and range of `comapHom` along `(MonoidHom.mker deg).subtype` and
   `deg.ker.subtype` with canonical `k`-algebra equivalences `gradeZeroMkerAlgEquiv` and
   `gradeZeroAlgEquiv`; and `TFAE` / `iff` characterizations of homogeneous units in `gradeD c g`
   over groups, explicit inverse formula, and `homogeneousUnitDegrees (grade c) = ⊤`.
3. **Passman--Higman zero-divisor and trivial-units theorems**: single-term coordinate formula
   `repr_mul_of_uniqueMul` at a `UniqueMul` pair; `NoZeroDivisors (Algebra c)` and
   `IsDomain (Algebra c)` under `[UniqueProds G]`; singleton support and unique monomial
   factorization `existsUnique_monomialUnit` of units under `[TwoUniqueProds G]`; the surjective
   unit degree homomorphism `unitDegree : (Algebra c)ˣ →* G` with kernel
   `(Units.map (inc c)).range`; and splitting `basisUnitHom` with semidirect-product isomorphism
   `unitsEquivSemidirectProduct` for `CrossedSystem.ofAlgAutHom σ`.
4. **Torsion counterexamples and noncommutative domain witness**: explicit zero divisors and a
   two-element-support unit in `Algebra (CrossedSystem.trivial ℚ ℚ (Multiplicative (ZMod 2)))`,
   contrasted with the noncommutative domain crossed product `Algebra ratPolyShiftSystem` over
   `ℚ[X]` and `Multiplicative ℤ` whose units are all monomials.

## Main declarations

- `PaperLib.CrossedSystem.Algebra.gradeByD`, `PaperLib.CrossedSystem.Algebra.gradeBy`,
  `PaperLib.CrossedSystem.Algebra.gradeD`, `PaperLib.CrossedSystem.Algebra.gradeByMul`,
  `PaperLib.CrossedSystem.Algebra.grade`, `PaperLib.CrossedSystem.Algebra.gradeProj`,
  `PaperLib.CrossedSystem.Algebra.decomposeDLinearEquiv`: fiber submodules, projections, and left
  `D`-linear direct-sum decomposition.
- `PaperLib.CrossedSystem.Algebra.isInternal_gradeByMul`,
  `PaperLib.CrossedSystem.Algebra.instGradedAlgebraGradeByMul`,
  `PaperLib.CrossedSystem.Algebra.isInternal_grade`,
  `PaperLib.CrossedSystem.Algebra.instGradedAlgebraGrade`,
  `PaperLib.CrossedSystem.Algebra.gradeZeroMkerAlgEquiv`,
  `PaperLib.CrossedSystem.Algebra.gradeZeroAlgEquiv`: internal graded-algebra instances and
  degree-zero restricted crossed-product equivalences.
- `PaperLib.CrossedSystem.Algebra.isUnit_iff_isUnit_repr_of_mem_gradeD`,
  `PaperLib.CrossedSystem.Algebra.isUnit_tfae_of_mem_gradeD`,
  `PaperLib.CrossedSystem.Algebra.val_inv_mem_gradeD_of_mem_gradeD`,
  `PaperLib.CrossedSystem.Algebra.val_inv_eq_of_mem_gradeD`,
  `PaperLib.CrossedSystem.Algebra.homogeneousUnitDegrees_grade`: homogeneous units in `gradeD c g`.
- `PaperLib.CrossedSystem.Algebra.repr_mul_of_uniqueMul`,
  `PaperLib.CrossedSystem.Algebra.instNoZeroDivisors`,
  `PaperLib.CrossedSystem.Algebra.instIsDomain`,
  `PaperLib.CrossedSystem.Algebra.card_support_repr_eq_one_of_mul_eq_one`,
  `PaperLib.CrossedSystem.Algebra.isUnit_iff_exists_monomialUnit`,
  `PaperLib.CrossedSystem.Algebra.existsUnique_monomialUnit`,
  `PaperLib.CrossedSystem.Algebra.unitDegree`,
  `PaperLib.CrossedSystem.Algebra.basisUnitHom`,
  `PaperLib.CrossedSystem.unitsMulAut`,
  `PaperLib.CrossedSystem.Algebra.unitsEquivSemidirectProduct`: Passman--Higman theorems and unit
  exact/semidirect structure.
- `PaperLib.CrossedSystem.Algebra.not_noZeroDivisors_trivial_zmod2`,
  `PaperLib.CrossedSystem.Algebra.zmod2NonMonomialUnit`,
  `PaperLib.CrossedSystem.Algebra.not_exists_monomialUnit_zmod2NonMonomialUnit`,
  `PaperLib.CrossedSystem.Algebra.ratPolyShiftSystem`,
  `PaperLib.CrossedSystem.Algebra.ratPolyShiftSystem_domain_noncomm_monomialUnits`: torsion
  counterexamples and noncommutative domain witness.
-/

public section

open DirectSum Polynomial

universe u v w z

namespace PaperLib.CrossedSystem

open _root_.TauCeti (CrossedSystem homogeneousUnitDegrees mem_homogeneousUnitDegrees_of_mem)

/-! ### 1. Induced unit-group action for skew crossed systems -/

section UnitsMulAut

variable {k : Type u} {D : Type v} {G : Type w}
  [CommSemiring k] [Semiring D] [_root_.Algebra k D] [Monoid G]

/-- Action `G →* MulAut Dˣ` on `Dˣ` induced by `σ : G →* (D ≃ₐ[k] D)`. -/
def unitsMulAut (σ : G →* (D ≃ₐ[k] D)) : G →* MulAut Dˣ :=
  ⟨⟨fun g ↦ Units.mapEquiv (σ g).toMulEquiv, by ext; simp⟩,
    fun _ _ ↦ by ext; simp [AlgEquiv.mul_apply]⟩

/-- Definitional unfolding of `CrossedSystem.unitsMulAut`. -/
theorem unitsMulAut_def (σ : G →* (D ≃ₐ[k] D)) :
    unitsMulAut σ = ⟨⟨fun g ↦ Units.mapEquiv (σ g).toMulEquiv, by ext; simp⟩,
      fun _ _ ↦ by ext; simp [AlgEquiv.mul_apply]⟩ := (rfl)

/-- Coercion of `unitsMulAut σ g u` to `D` equals `σ g u`. -/
@[grind =] theorem coe_unitsMulAut_apply (σ : G →* (D ≃ₐ[k] D)) (g : G) (u : Dˣ) :
    ((unitsMulAut σ g u : Dˣ) : D) = σ g u := (rfl)

/-- `unitsMulAut σ g` acts on `u : Dˣ` via `Units.map (σ g).toMonoidHom`. -/
@[simp] theorem unitsMulAut_apply (σ : G →* (D ≃ₐ[k] D)) (g : G) (u : Dˣ) :
    unitsMulAut σ g u = Units.map (σ g).toMonoidHom u := (rfl)

/-- Coercion of `(unitsMulAut σ g).symm u` to `D` equals `(σ g).symm u`. -/
@[simp] theorem coe_unitsMulAut_symm_apply (σ : G →* (D ≃ₐ[k] D)) (g : G) (u : Dˣ) :
    (((unitsMulAut σ g).symm u : Dˣ) : D) = (σ g).symm u := (rfl)

end UnitsMulAut

/-! ### 2. Fiber submodules, homogeneous projections, and internal gradings -/

namespace Algebra

open _root_.TauCeti.CrossedSystem (Algebra)
open _root_.TauCeti.CrossedSystem.Algebra

section FiberGrading

variable {k : Type u} {D : Type v} {G : Type w}
  [CommSemiring k] [Semiring D] [_root_.Algebra k D] [Monoid G]

/-- Left `D`-submodule of `Algebra c` supported on the fiber `{g : G | f g = i}` of `f : G → ι`. -/
noncomputable def gradeByD {ι : Type z} (c : CrossedSystem k D G) (f : G → ι) (i : ι) :
    Submodule D (Algebra c) where
  carrier := {a | ∀ g, (basis c).repr a g ≠ 0 → f g = i}
  zero_mem' _ h := (h (by simp)).elim
  add_mem' {a b} ha hb g hg := by
    rw [map_add, Finsupp.add_apply] at hg; by_contra hne
    exact hg (by rw [not_imp_comm.mp (ha g) hne, not_imp_comm.mp (hb g) hne, add_zero])
  smul_mem' _ _ ha g hg := by
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul] at hg; exact ha g (right_ne_zero_of_mul hg)

/-- Definitional unfolding of `CrossedSystem.Algebra.gradeByD`. -/
theorem gradeByD_def {ι : Type z} (c : CrossedSystem k D G) (f : G → ι) (i : ι) :
    gradeByD c f i =
      ⟨⟨⟨{a | ∀ g, (basis c).repr a g ≠ 0 → f g = i}, fun ha hb g hg ↦ by
        rw [map_add, Finsupp.add_apply] at hg; by_contra hne
        exact hg (by rw [not_imp_comm.mp (ha g) hne, not_imp_comm.mp (hb g) hne, add_zero])⟩,
        fun _ h ↦ (h (by simp)).elim⟩,
        fun _ _ ha g hg ↦ by
          rw [map_smul, Finsupp.smul_apply, smul_eq_mul] at hg
          exact ha g (right_ne_zero_of_mul hg)⟩ := (rfl)

/-- Membership in `gradeByD c f i`: every nonzero coordinate index `g` satisfies `f g = i`. -/
@[grind =] theorem mem_gradeByD_iff {ι : Type z} {c : CrossedSystem k D G} {f : G → ι}
    {i : ι} {a : Algebra c} : a ∈ gradeByD c f i ↔ ∀ g, (basis c).repr a g ≠ 0 → f g = i := Iff.rfl

/-- `a ∈ gradeByD c f i` iff all coordinates outside `f ⁻¹' {i}` vanish. -/
theorem mem_gradeByD_iff_repr_eq_zero {ι : Type z} {c : CrossedSystem k D G} {f : G → ι}
    {i : ι} {a : Algebra c} : a ∈ gradeByD c f i ↔ ∀ g, f g ≠ i → (basis c).repr a g = 0 := by
  simp_rw [mem_gradeByD_iff, not_imp_comm]

/-- `k`-submodule of `Algebra c` supported on the fiber `{g : G | f g = i}` of `f : G → ι`. -/
noncomputable def gradeBy {ι : Type z} (c : CrossedSystem k D G) (f : G → ι) (i : ι) :
    Submodule k (Algebra c) := (gradeByD c f i).restrictScalars k

/-- Definitional unfolding of `CrossedSystem.Algebra.gradeBy`. -/
theorem gradeBy_def {ι : Type z} (c : CrossedSystem k D G) (f : G → ι) (i : ι) :
    gradeBy c f i = (gradeByD c f i).restrictScalars k := (rfl)

/-- Membership in `gradeBy c f i`: every nonzero coordinate index `g` satisfies `f g = i`. -/
@[grind =] theorem mem_gradeBy_iff {ι : Type z} {c : CrossedSystem k D G} {f : G → ι}
    {i : ι} {a : Algebra c} : a ∈ gradeBy c f i ↔ ∀ g, (basis c).repr a g ≠ 0 → f g = i := Iff.rfl

/-- `a ∈ gradeBy c f i` iff all coordinates outside `f ⁻¹' {i}` vanish. -/
theorem mem_gradeBy_iff_repr_eq_zero {ι : Type z} {c : CrossedSystem k D G} {f : G → ι}
    {i : ι} {a : Algebra c} :
    a ∈ gradeBy c f i ↔ ∀ g, f g ≠ i → (basis c).repr a g = 0 := mem_gradeByD_iff_repr_eq_zero

/-- Any monomial `d • basis c g` belongs to the left `D`-submodule `gradeByD c f (f g)`. -/
theorem smul_basis_mem_gradeByD {ι : Type z} (c : CrossedSystem k D G) (f : G → ι) (g : G)
    (d : D) : d • basis c g ∈ gradeByD c f (f g) := fun _ hh ↦ by
  rw [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one] at hh
  rw [(Finsupp.single_apply_ne_zero.mp hh).1]

/-- Any monomial `d • basis c g` belongs to the `k`-submodule `gradeBy c f (f g)`. -/
theorem smul_basis_mem_gradeBy {ι : Type z} (c : CrossedSystem k D G) (f : G → ι) (g : G)
    (d : D) : d • basis c g ∈ gradeBy c f (f g) := smul_basis_mem_gradeByD c f g d

/-- Every basis element `basis c g` belongs to `gradeByD c f (f g)`. -/
theorem basis_mem_gradeByD {ι : Type z} (c : CrossedSystem k D G) (f : G → ι) (g : G) :
    basis c g ∈ gradeByD c f (f g) := by simpa only [one_smul] using smul_basis_mem_gradeByD c f g 1

/-- Every basis element `basis c g` belongs to `gradeBy c f (f g)`. -/
theorem basis_mem_gradeBy {ι : Type z} (c : CrossedSystem k D G) (f : G → ι) (g : G) :
    basis c g ∈ gradeBy c f (f g) := basis_mem_gradeByD c f g

/-- Degree-`g` left `D`-submodule `D[g]` in the canonical fine `G`-grading of `Algebra c`. -/
noncomputable def gradeD (c : CrossedSystem k D G) (g : G) : Submodule D (Algebra c) :=
  gradeByD c id g

/-- Definitional unfolding of `CrossedSystem.Algebra.gradeD`. -/
theorem gradeD_def (c : CrossedSystem k D G) (g : G) : gradeD c g = gradeByD c id g := (rfl)

/-- Membership in `gradeD c g`: every nonzero coordinate index `h` equals `g`. -/
@[grind =] theorem mem_gradeD_iff {c : CrossedSystem k D G} {g : G} {a : Algebra c} :
    a ∈ gradeD c g ↔ ∀ h, (basis c).repr a h ≠ 0 → h = g := Iff.rfl

/-- `a ∈ gradeD c g` iff `a = d • basis c g` for some `d : D`. -/
theorem mem_gradeD_iff_exists_smul_basis {c : CrossedSystem k D G} {g : G} {a : Algebra c} :
    a ∈ gradeD c g ↔ ∃ d : D, a = d • basis c g := by
  refine ⟨fun ha ↦ ⟨(basis c).repr a g, ?_⟩, fun ⟨d, hd⟩ ↦ hd ▸ smul_basis_mem_gradeByD c id g d⟩
  classical
  refine (basis c).repr.injective (Finsupp.ext fun h ↦ ?_)
  rw [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_apply]
  split_ifs with hgh
  · exact hgh ▸ rfl
  · exact not_imp_comm.mp (ha h) (Ne.symm hgh)

/-- Every element `a ∈ gradeD c g` equals `(basis c).repr a g • basis c g`. -/
theorem eq_repr_smul_basis_of_mem_gradeD {c : CrossedSystem k D G} {g : G} {a : Algebra c}
    (ha : a ∈ gradeD c g) : a = (basis c).repr a g • basis c g := by
  obtain ⟨d, rfl⟩ := mem_gradeD_iff_exists_smul_basis.mp ha; simp

/-- The identity-degree left `D`-submodule `gradeD c 1` has underlying set `Set.range (inc c)`. -/
theorem gradeD_one_eq_range_inc (c : CrossedSystem k D G) :
    (gradeD c 1 : Set (Algebra c)) = Set.range (inc c) := by
  ext a; simp only [SetLike.mem_coe, mem_gradeD_iff_exists_smul_basis, Set.mem_range, inc_apply]
  exact ⟨fun ⟨d, hd⟩ ↦ ⟨d, hd.symm⟩, fun ⟨d, hd⟩ ↦ ⟨d, hd.symm⟩⟩

/-- Grading of `Algebra c` by `Additive M` along a monoid homomorphism `deg : G →* M`. -/
noncomputable def gradeByMul {M : Type z} [Monoid M] (c : CrossedSystem k D G) (deg : G →* M) :
    Additive M → Submodule k (Algebra c) := gradeBy c (Additive.ofMul ∘ deg)

/-- Definitional unfolding of `CrossedSystem.Algebra.gradeByMul`. -/
theorem gradeByMul_def {M : Type z} [Monoid M] (c : CrossedSystem k D G) (deg : G →* M)
    (m : Additive M) : gradeByMul c deg m = gradeBy c (Additive.ofMul ∘ deg) m := (rfl)

/-- Membership in `gradeByMul c deg m`: every nonzero coordinate index `g` satisfies
`deg g = m.toMul`. -/
@[grind =] theorem mem_gradeByMul_iff {M : Type z} [Monoid M] {c : CrossedSystem k D G}
    {deg : G →* M} {m : Additive M} {a : Algebra c} :
    a ∈ gradeByMul c deg m ↔ ∀ g, (basis c).repr a g ≠ 0 → deg g = m.toMul :=
  ⟨fun h g hg ↦ by simpa using congrArg Additive.toMul (h g hg),
    fun h g hg ↦ by simpa using congrArg Additive.ofMul (h g hg)⟩

/-- Canonical fine `G`-grading of `Algebra c` indexed by `Additive G`. -/
noncomputable def grade (c : CrossedSystem k D G) : Additive G → Submodule k (Algebra c) :=
  gradeBy c Additive.ofMul

/-- Definitional unfolding of `CrossedSystem.Algebra.grade`. -/
theorem grade_def (c : CrossedSystem k D G) (g : Additive G) :
    grade c g = gradeBy c Additive.ofMul g := (rfl)

/-- The fine grading `grade c` equals `gradeByMul c (MonoidHom.id G)`. -/
theorem grade_eq_gradeByMul_id (c : CrossedSystem k D G) :
    grade c = gradeByMul c (MonoidHom.id G) := (rfl)

/-- Membership in `grade c g` is equivalent to membership in `gradeD c g.toMul`. -/
@[simp, grind =] theorem mem_grade_iff {c : CrossedSystem k D G} {g : Additive G}
    {a : Algebra c} : a ∈ grade c g ↔ a ∈ gradeD c g.toMul :=
  ⟨fun h x hx ↦ by simpa using congrArg Additive.toMul (h x hx),
    fun h x hx ↦ by simpa using congrArg Additive.ofMul (h x hx)⟩

/-- The degree-zero piece `grade c 0` of the fine `G`-grading has carrier `(inc c).range`. -/
theorem coe_grade_zero_eq_range_inc (c : CrossedSystem k D G) :
    (grade c 0 : Set (Algebra c)) = (inc c).range := by
  ext a
  rw [SetLike.mem_coe, mem_grade_iff, toMul_zero, ← SetLike.mem_coe, gradeD_one_eq_range_inc,
    AlgHom.coe_range]

private def finsuppFilterLinearMap (p : G → Prop) [DecidablePred p] : (G →₀ D) →ₗ[D] (G →₀ D) :=
  ⟨⟨Finsupp.filter p, fun _ _ ↦ Finsupp.filter_add⟩, fun _ _ ↦ Finsupp.filter_smul⟩

/-- Left `D`-linear homogeneous fiber projection `Π_i : Algebra c →ₗ[D] Algebra c` retaining
coordinates at indices `g : G` with `f g = i`. -/
noncomputable def gradeProj {ι : Type z} (c : CrossedSystem k D G) (f : G → ι) [DecidableEq ι]
    (i : ι) : Algebra c →ₗ[D] Algebra c :=
  (basis c).repr.symm.toLinearMap ∘ₗ finsuppFilterLinearMap (fun g ↦ f g = i) ∘ₗ
    (basis c).repr.toLinearMap

/-- Definitional unfolding of `CrossedSystem.Algebra.gradeProj`. -/
theorem gradeProj_def {ι : Type z} (c : CrossedSystem k D G) (f : G → ι) [DecidableEq ι]
    (i : ι) (a : Algebra c) :
    gradeProj c f i a = (basis c).repr.symm (((basis c).repr a).filter (fun g ↦ f g = i)) := (rfl)

/-- Coordinate formula for `gradeProj c f i a` at index `g : G`. -/
@[simp, grind =] theorem repr_gradeProj_apply {ι : Type z} (c : CrossedSystem k D G) (f : G → ι)
    [DecidableEq ι] (i : ι) (a : Algebra c) (g : G) :
    (basis c).repr (gradeProj c f i a) g = if f g = i then (basis c).repr a g else 0 := by
  simp [gradeProj_def, Finsupp.filter_apply]

/-- Action of `gradeProj c f i` on a monomial `d • basis c g`. -/
@[grind =] theorem gradeProj_smul_basis {ι : Type z} (c : CrossedSystem k D G) (f : G → ι)
    [DecidableEq ι] (i : ι) (g : G) (d : D) :
    gradeProj c f i (d • basis c g) = if f g = i then d • basis c g else 0 := by
  apply (basis c).repr.injective
  rw [gradeProj_def, LinearEquiv.apply_symm_apply, map_smul, Module.Basis.repr_self,
    Finsupp.smul_single, smul_eq_mul, mul_one]
  by_cases hfi : f g = i
  · rw [ite_eq_left hfi, Finsupp.filter_single_of_pos (p := fun h ↦ f h = i) hfi, map_smul,
      Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one]
  · rw [ite_eq_right hfi, Finsupp.filter_single_of_neg (p := fun h ↦ f h = i) hfi, map_zero]

/-- Action of `gradeProj c f i` on a basis element `basis c g`. -/
@[simp] theorem gradeProj_basis {ι : Type z} (c : CrossedSystem k D G) (f : G → ι) [DecidableEq ι]
    (i : ι) (g : G) : gradeProj c f i (basis c g) = if f g = i then basis c g else 0 := by
  simpa only [one_smul] using gradeProj_smul_basis c f i g 1

/-- The projection `gradeProj c f i a` lies in the left `D`-submodule `gradeByD c f i`. -/
theorem gradeProj_mem_gradeByD {ι : Type z} (c : CrossedSystem k D G) (f : G → ι) [DecidableEq ι]
    (i : ι) (a : Algebra c) : gradeProj c f i a ∈ gradeByD c f i := fun g hg ↦ by
  rw [repr_gradeProj_apply] at hg; by_contra hne; exact hg (ite_eq_right hne)

/-- The projection `gradeProj c f i a` lies in the `k`-submodule `gradeBy c f i`. -/
theorem gradeProj_mem_gradeBy {ι : Type z} (c : CrossedSystem k D G) (f : G → ι) [DecidableEq ι]
    (i : ι) (a : Algebra c) : gradeProj c f i a ∈ gradeBy c f i := gradeProj_mem_gradeByD c f i a

/-- `gradeProj c f i` acts as the identity on elements of `gradeByD c f i`. -/
theorem gradeProj_eq_self_of_mem {ι : Type z} {c : CrossedSystem k D G} {f : G → ι}
    [DecidableEq ι] {i : ι} {a : Algebra c} (ha : a ∈ gradeByD c f i) : gradeProj c f i a = a :=
  (basis c).repr.injective <| Finsupp.ext fun g ↦ by
    rw [repr_gradeProj_apply]
    split_ifs with hg
    · rfl
    · exact (not_imp_comm.mp (ha g) hg).symm

/-- `gradeProj c f j` annihilates elements of `gradeByD c f i` whenever `i ≠ j`. -/
theorem gradeProj_eq_zero_of_mem_ne {ι : Type z} {c : CrossedSystem k D G} {f : G → ι}
    [DecidableEq ι] {i j : ι} {a : Algebra c} (ha : a ∈ gradeByD c f i) (hij : i ≠ j) :
    gradeProj c f j a = 0 :=
  (basis c).repr.injective <| Finsupp.ext fun g ↦ by
    rw [repr_gradeProj_apply, map_zero, Finsupp.zero_apply]
    split_ifs with hg
    · exact not_imp_comm.mp (ha g) (hg ▸ hij.symm)
    · rfl

/-- Idempotence and orthogonality of the fiber projections `gradeProj`. -/
@[simp, grind =] theorem gradeProj_gradeProj {ι : Type z} (c : CrossedSystem k D G) (f : G → ι)
    [DecidableEq ι] (i j : ι) (a : Algebra c) :
    gradeProj c f i (gradeProj c f j a) = if i = j then gradeProj c f i a else 0 := by
  split_ifs with hij
  · exact hij ▸ gradeProj_eq_self_of_mem (gradeProj_mem_gradeByD c f i a)
  · exact gradeProj_eq_zero_of_mem_ne (gradeProj_mem_gradeByD c f j a) (Ne.symm hij)

/-- Every element `a : Algebra c` is the finite sum of its nonzero fiber projections over the image
of its support under `f`. -/
theorem sum_image_support_gradeProj {ι : Type z} (c : CrossedSystem k D G) (f : G → ι)
    [DecidableEq ι] (a : Algebra c) :
    ∑ i ∈ ((basis c).repr a).support.image f, gradeProj c f i a = a :=
  (basis c).repr.injective <| Finsupp.ext fun g ↦ by
    rw [map_sum, ← Finsupp.lapply_apply (R := D) g, map_sum]
    simp_rw [Finsupp.lapply_apply, repr_gradeProj_apply]
    rw [Finset.sum_ite_eq (((basis c).repr a).support.image f) (f g)]
    split_ifs with hg
    · rfl
    · exact (Finsupp.notMem_support_iff.mp fun hm ↦ hg (Finset.mem_image_of_mem f hm)).symm

private noncomputable def decomposeGen (c : CrossedSystem k D G) {ι σ : Type*} [DecidableEq ι]
    [SetLike σ (Algebra c)] [AddSubmonoidClass σ (Algebra c)] (f : G → ι) (𝒜 : ι → σ)
    (hmem : ∀ i a, a ∈ 𝒜 i ↔ a ∈ gradeByD c f i) (a : Algebra c) : ⨁ i : ι, 𝒜 i :=
  ∑ i ∈ ((basis c).repr a).support.image f,
    DirectSum.of (fun i ↦ 𝒜 i) i
      ⟨gradeProj c f i a, (hmem i _).mpr (gradeProj_mem_gradeByD c f i a)⟩

private theorem decomposeGen_apply (c : CrossedSystem k D G) {ι σ : Type*} [DecidableEq ι]
    [SetLike σ (Algebra c)] [AddSubmonoidClass σ (Algebra c)] (f : G → ι) (𝒜 : ι → σ)
    (hmem : ∀ i a, a ∈ 𝒜 i ↔ a ∈ gradeByD c f i) (a : Algebra c) (i : ι) :
    decomposeGen c f 𝒜 hmem a i =
      ⟨gradeProj c f i a, (hmem i _).mpr (gradeProj_mem_gradeByD c f i a)⟩ := by
  rw [decomposeGen, DFinsupp.finsetSum_apply]
  simp_rw [DirectSum.of_apply]
  rw [Finset.sum_dite_eq']
  split_ifs with hi
  · rfl
  · refine Subtype.ext <| ZeroMemClass.coe_zero (𝒜 i) ▸ ((basis c).repr.injective ?_).symm
    ext g; rw [repr_gradeProj_apply, map_zero, Finsupp.zero_apply]
    split_ifs with hfg
    · subst hfg; exact Finsupp.notMem_support_iff.mp fun hm ↦ hi (Finset.mem_image_of_mem f hm)
    · rfl

private theorem coe_decomposeGen (c : CrossedSystem k D G) {ι σ : Type*} [DecidableEq ι]
    [SetLike σ (Algebra c)] [AddSubmonoidClass σ (Algebra c)] (f : G → ι) (𝒜 : ι → σ)
    (hmem : ∀ i a, a ∈ 𝒜 i ↔ a ∈ gradeByD c f i) (a : Algebra c) :
    DirectSum.coeAddMonoidHom 𝒜 (decomposeGen c f 𝒜 hmem a) = a := by
  rw [decomposeGen, map_sum]; simp_rw [DirectSum.coeAddMonoidHom_of]
  exact sum_image_support_gradeProj c f a

private theorem decomposeGen_coe (c : CrossedSystem k D G) {ι σ : Type*} [DecidableEq ι]
    [SetLike σ (Algebra c)] [AddSubmonoidClass σ (Algebra c)] (f : G → ι) (𝒜 : ι → σ)
    (hmem : ∀ i a, a ∈ 𝒜 i ↔ a ∈ gradeByD c f i) (x : ⨁ i : ι, 𝒜 i) :
    decomposeGen c f 𝒜 hmem (DirectSum.coeAddMonoidHom 𝒜 x) = x := by
  ext i : 1; rw [decomposeGen_apply]
  induction x using DirectSum.induction_on with
  | zero => apply Subtype.ext; simp
  | of j y =>
    rw [DirectSum.coeAddMonoidHom_of, DirectSum.of_apply]
    split_ifs with hji
    · subst hji; exact Subtype.ext (gradeProj_eq_self_of_mem ((hmem j y).mp y.2))
    · exact Subtype.ext (gradeProj_eq_zero_of_mem_ne ((hmem j y).mp y.2) hji)
  | add x y hx hy =>
    rw [map_add, DirectSum.add_apply, ← hx, ← hy]; exact Subtype.ext (map_add (gradeProj c f i) _ _)

/-- `gradeByD c f` is an internal direct sum decomposition of `Algebra c`. -/
theorem isInternal_gradeByD {ι : Type z} (c : CrossedSystem k D G) (f : G → ι) [DecidableEq ι] :
    DirectSum.IsInternal (gradeByD c f) :=
  Function.bijective_iff_has_inverse.mpr ⟨decomposeGen c f (gradeByD c f) fun _ _ ↦ Iff.rfl,
    decomposeGen_coe c f (gradeByD c f) fun _ _ ↦ Iff.rfl,
    coe_decomposeGen c f (gradeByD c f) fun _ _ ↦ Iff.rfl⟩

/-- `gradeBy c f` is an internal direct sum decomposition of `Algebra c`. -/
theorem isInternal_gradeBy {ι : Type z} (c : CrossedSystem k D G) (f : G → ι) [DecidableEq ι] :
    DirectSum.IsInternal (gradeBy c f) :=
  Function.bijective_iff_has_inverse.mpr ⟨decomposeGen c f (gradeBy c f) fun _ _ ↦ Iff.rfl,
    decomposeGen_coe c f (gradeBy c f) fun _ _ ↦ Iff.rfl,
    coe_decomposeGen c f (gradeBy c f) fun _ _ ↦ Iff.rfl⟩

/-- Canonical left `D`-linear direct-sum decomposition `Algebra c ≃ₗ[D] ⨁ i, gradeByD c f i`
sending `a` to `(gradeProj c f i a)_i`. -/
noncomputable def decomposeDLinearEquiv {ι : Type z} (c : CrossedSystem k D G) (f : G → ι)
    [DecidableEq ι] : Algebra c ≃ₗ[D] ⨁ i : ι, gradeByD c f i :=
  (LinearEquiv.ofBijective (DirectSum.coeLinearMap (gradeByD c f))
    (isInternal_gradeByD c f)).symm

/-- The `i`-th component of `decomposeDLinearEquiv c f a` is `gradeProj c f i a`. -/
@[simp] theorem coe_decomposeDLinearEquiv_apply {ι : Type z} (c : CrossedSystem k D G)
    (f : G → ι) [DecidableEq ι] (a : Algebra c) (i : ι) :
    (decomposeDLinearEquiv c f a i : Algebra c) = gradeProj c f i a := by
  have h : decomposeDLinearEquiv c f a = decomposeGen c f (gradeByD c f) (fun _ _ ↦ Iff.rfl) a :=
    (isInternal_gradeByD c f).1 <| by
      change (decomposeDLinearEquiv c f).symm (decomposeDLinearEquiv c f a) =
        DirectSum.coeAddMonoidHom (gradeByD c f)
          (decomposeGen c f (gradeByD c f) (fun _ _ ↦ Iff.rfl) a)
      rw [LinearEquiv.symm_apply_apply, coe_decomposeGen]
  rw [h, decomposeGen_apply]

/-- `(decomposeDLinearEquiv c f).symm` maps a single summand `DirectSum.of _ i x` to `x`. -/
theorem decomposeDLinearEquiv_symm_of {ι : Type z} (c : CrossedSystem k D G)
    (f : G → ι) [DecidableEq ι] (i : ι) (x : gradeByD c f i) :
    (decomposeDLinearEquiv c f).symm (DirectSum.of (fun i ↦ gradeByD c f i) i x) = x :=
  DirectSum.coeLinearMap_of (gradeByD c f) i x

/-- `(decomposeDLinearEquiv c f).symm` is `DirectSum.coeLinearMap (gradeByD c f)`. -/
@[simp] theorem decomposeDLinearEquiv_symm_apply {ι : Type z} (c : CrossedSystem k D G)
    (f : G → ι) [DecidableEq ι] (x : ⨁ i : ι, gradeByD c f i) :
    (decomposeDLinearEquiv c f).symm x = DirectSum.coeLinearMap (gradeByD c f) x := (rfl)

/-! ### 3. Internal graded-algebra structure and degree-neutral subalgebra -/

private theorem mem_gradeByD_mul_of_map {ι : Type z} {c : CrossedSystem k D G} (f : G → ι)
    (op : ι → ι → ι) (hop : ∀ g h, f (g * h) = op (f g) (f h)) {i j : ι} {a b : Algebra c}
    (ha : a ∈ gradeByD c f i) (hb : b ∈ gradeByD c f j) : a * b ∈ gradeByD c f (op i j) := by
  classical
  rw [← gradeProj_eq_self_of_mem ha, ← gradeProj_eq_self_of_mem hb]
  have h1 : ∀ x : Algebra c, gradeProj c f i x * gradeProj c f j b ∈ gradeByD c f (op i j) := by
    intro x; induction x using induction_on with
    | zero => simp
    | add _ _ ih₁ ih₂ => rw [map_add, add_mul]; exact add_mem ih₁ ih₂
    | smul_basis g d =>
      rw [gradeProj_smul_basis]; split_ifs with hg
      · subst hg
        have h2 : ∀ y, (d • basis c g) * gradeProj c f j y ∈ gradeByD c f (op (f g) j) := by
          intro y; induction y using induction_on with
          | zero => simp
          | add _ _ ih₁ ih₂ => rw [map_add, mul_add]; exact add_mem ih₁ ih₂
          | smul_basis h e =>
            rw [gradeProj_smul_basis]; split_ifs with hh
            · subst hh; rw [smul_basis_mul_smul_basis, ← hop g h]
              exact smul_basis_mem_gradeByD c f (g * h) _
            · simp
        exact h2 b
      · simp
  exact h1 a

/-- Along any monoid homomorphism `deg : G →* M`, `gradeByMul c deg` is a `SetLike.GradedMonoid`. -/
instance instGradedMonoidGradeByMul {M : Type z} [Monoid M] (c : CrossedSystem k D G)
    (deg : G →* M) : SetLike.GradedMonoid (gradeByMul c deg) where
  one_mem := by
    rw [Algebra.one_def, ← one_smul D (basis c 1)]
    simpa [gradeByMul, Function.comp_apply, map_one] using
      smul_basis_mem_gradeBy c (Additive.ofMul ∘ deg) 1 1
  mul_mem _ _ _ _ ha hb := mem_gradeByD_mul_of_map (Additive.ofMul ∘ deg) (· + ·)
    (fun g h ↦ by simp [Function.comp_apply, map_mul, ofMul_mul]) ha hb

/-- The canonical fine `G`-grading `grade c` forms a `SetLike.GradedMonoid` on `Algebra c`. -/
instance instGradedMonoidGrade (c : CrossedSystem k D G) : SetLike.GradedMonoid (grade c) :=
  inferInstanceAs <| SetLike.GradedMonoid (gradeByMul c (MonoidHom.id G))

/-- Along `f : Additive G →+ ι`, `gradeBy c (f ∘ Additive.ofMul)` is a `SetLike.GradedMonoid`. -/
instance instGradedMonoidGradeByAdd {ι : Type z} [AddMonoid ι] (c : CrossedSystem k D G)
    (f : Additive G →+ ι) : SetLike.GradedMonoid (gradeBy c (f ∘ Additive.ofMul)) where
  one_mem := by
    rw [Algebra.one_def, ← one_smul D (basis c 1)]
    simpa [Function.comp_apply, map_zero] using smul_basis_mem_gradeBy c (f ∘ Additive.ofMul) 1 1
  mul_mem _ _ _ _ ha hb := mem_gradeByD_mul_of_map (f ∘ Additive.ofMul) (· + ·)
    (fun g h ↦ by simp [Function.comp_apply, ofMul_mul, map_add]) ha hb

/-- `gradeByMul c deg` is an internal direct-sum grading of `Algebra c`. -/
theorem isInternal_gradeByMul {M : Type z} [Monoid M] [DecidableEq M] (c : CrossedSystem k D G)
    (deg : G →* M) : DirectSum.IsInternal (gradeByMul c deg) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨decomposeGen c (Additive.ofMul ∘ deg) (gradeByMul c deg) fun _ _ ↦ Iff.rfl,
      decomposeGen_coe c (Additive.ofMul ∘ deg) (gradeByMul c deg) fun _ _ ↦ Iff.rfl,
      coe_decomposeGen c (Additive.ofMul ∘ deg) (gradeByMul c deg) fun _ _ ↦ Iff.rfl⟩

/-- `grade c` is an internal direct-sum grading of `Algebra c`. -/
theorem isInternal_grade [DecidableEq G] (c : CrossedSystem k D G) :
    DirectSum.IsInternal (grade c) := isInternal_gradeByMul c (MonoidHom.id G)

/-- Internal `Additive M`-graded `k`-algebra instance on `Algebra c` along `deg : G →* M`. -/
noncomputable instance instGradedAlgebraGradeByMul {M : Type z} [Monoid M] [DecidableEq M]
    (c : CrossedSystem k D G) (deg : G →* M) : GradedAlgebra (gradeByMul c deg) :=
  (isInternal_gradeByMul c deg).gradedAlgebra

/-- Internal `Additive G`-graded `k`-algebra instance on `Algebra c` for the fine `G`-grading. -/
noncomputable instance instGradedAlgebraGrade [DecidableEq G] (c : CrossedSystem k D G) :
    GradedAlgebra (grade c) := (isInternal_grade c).gradedAlgebra

/-- Internal `ι`-graded `k`-algebra instance on `Algebra c` along `f : Additive G →+ ι`. -/
noncomputable instance instGradedAlgebraGradeByAdd {ι : Type z} [AddMonoid ι] [DecidableEq ι]
    (c : CrossedSystem k D G) (f : Additive G →+ ι) :
    GradedAlgebra (gradeBy c (f ∘ Additive.ofMul)) :=
  (isInternal_gradeBy c (f ∘ Additive.ofMul)).gradedAlgebra

/-- The `m`-th component of `DirectSum.decompose (gradeByMul c deg) a` is
`gradeProj c deg m.toMul a`. -/
@[simp] theorem coe_decompose_gradeByMul {M : Type z} [Monoid M] [DecidableEq M]
    (c : CrossedSystem k D G) (deg : G →* M) (a : Algebra c) (m : Additive M) :
    (DirectSum.decompose (gradeByMul c deg) a m : Algebra c) = gradeProj c deg m.toMul a := by
  induction a using induction_on with
  | zero => simp
  | add _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | smul_basis g d =>
    have hmem : d • basis c g ∈ gradeByMul c deg (Additive.ofMul (deg g)) :=
      smul_basis_mem_gradeBy c (Additive.ofMul ∘ deg) g d
    rw [gradeProj_smul_basis]
    by_cases hm : deg g = m.toMul
    · have hm' : Additive.ofMul (deg g) = m := by rw [hm, ofMul_toMul]
      rw [ite_eq_left hm, ← hm', DirectSum.decompose_of_mem_same _ hmem]
    · have hm' : Additive.ofMul (deg g) ≠ m := fun h ↦ hm (by rw [← h, toMul_ofMul])
      rw [ite_eq_right hm, DirectSum.decompose_of_mem_ne _ hmem hm']

/-- `GradedAlgebra.proj (gradeByMul c deg) m` coincides with `gradeProj c deg m.toMul`. -/
theorem proj_gradeByMul_apply {M : Type z} [Monoid M] [DecidableEq M]
    (c : CrossedSystem k D G) (deg : G →* M) (m : Additive M) (a : Algebra c) :
    GradedAlgebra.proj (gradeByMul c deg) m a = gradeProj c deg m.toMul a :=
  coe_decompose_gradeByMul c deg a m

/-- The `g`-th component of `DirectSum.decompose (grade c) a` is `gradeProj c id g.toMul a`. -/
@[simp] theorem coe_decompose_grade [DecidableEq G] (c : CrossedSystem k D G) (a : Algebra c)
    (g : Additive G) :
    (DirectSum.decompose (grade c) a g : Algebra c) = gradeProj c id g.toMul a :=
  coe_decompose_gradeByMul c (MonoidHom.id G) a g

/-- `comapHom` along `(MonoidHom.mker deg).subtype` is injective. -/
theorem comapHom_mker_injective {M : Type z} [Monoid M] (c : CrossedSystem k D G) (deg : G →* M) :
    Function.Injective (comapHom c (MonoidHom.mker deg).subtype) :=
  comapHom_injective c (MonoidHom.mker deg).subtype Subtype.val_injective

/-- `(comapHom c (MonoidHom.mker deg).subtype).range` equals
`SetLike.GradeZero.subalgebra (gradeByMul c deg)`. -/
theorem range_comapHom_mker_eq_gradeZero {M : Type z} [Monoid M] (c : CrossedSystem k D G)
    (deg : G →* M) :
    (comapHom c (MonoidHom.mker deg).subtype).range =
      SetLike.GradeZero.subalgebra (gradeByMul c deg) := by
  ext a; rw [mem_range_comapHom_iff]
  change (∀ g ∉ Set.range (MonoidHom.mker deg).subtype, (basis c).repr a g = 0) ↔
    ∀ g, (basis c).repr a g ≠ 0 → Additive.ofMul (deg g) = 0
  simp only [Submonoid.coe_subtype, Subtype.range_coe_subtype, MonoidHom.mem_mker,
    Set.mem_ofPred_eq, ofMul_eq_zero, not_imp_comm]

/-- The carrier of `(comapHom c (MonoidHom.mker deg).subtype).range` is `gradeByMul c deg 0`. -/
theorem coe_range_comapHom_mker {M : Type z} [Monoid M] (c : CrossedSystem k D G) (deg : G →* M) :
    ((comapHom c (MonoidHom.mker deg).subtype).range : Set (Algebra c)) = gradeByMul c deg 0 :=
  congrArg (fun S : Subalgebra k (Algebra c) ↦ (S : Set (Algebra c)))
    (range_comapHom_mker_eq_gradeZero c deg)

private noncomputable def gradeZeroMkerInvFun {M : Type z} [Monoid M] (c : CrossedSystem k D G)
    (deg : G →* M) (x : SetLike.GradeZero.subalgebra (gradeByMul c deg)) :
    Algebra (c.comap (MonoidHom.mker deg).subtype) :=
  (basis (c.comap (MonoidHom.mker deg).subtype)).repr.symm
    (((basis c).repr (x : Algebra c)).subtypeDomain (· ∈ MonoidHom.mker deg))

private theorem comapHom_mker_gradeZeroInvFun {M : Type z} [Monoid M] (c : CrossedSystem k D G)
    (deg : G →* M) (x : SetLike.GradeZero.subalgebra (gradeByMul c deg)) :
    comapHom c (MonoidHom.mker deg).subtype (gradeZeroMkerInvFun c deg x) = (x : Algebra c) := by
  apply (basis c).repr.injective
  rw [repr_comapHom, gradeZeroMkerInvFun, LinearEquiv.apply_symm_apply, Submonoid.coe_subtype]
  ext g; by_cases hg : g ∈ MonoidHom.mker deg
  · let k₀ : MonoidHom.mker deg := ⟨g, hg⟩
    change Finsupp.mapDomain Subtype.val _ k₀.val = _
    rw [Finsupp.mapDomain_apply_of_injective Subtype.val_injective, Finsupp.subtypeDomain_apply]
  · have hx0 : (basis c).repr (x : Algebra c) g = 0 := by
      by_contra hne; exact hg (MonoidHom.mem_mker.mpr (ofMul_eq_zero.mp (x.2 g hne)))
    rw [hx0, Finsupp.mapDomain_of_notMem_range]; rintro ⟨⟨_, hh⟩, rfl⟩; exact hg hh

/-- Canonical `k`-algebra isomorphism between the crossed product restricted to the submonoid
kernel `MonoidHom.mker deg` and `SetLike.GradeZero.subalgebra (gradeByMul c deg)`. -/
noncomputable def gradeZeroMkerAlgEquiv {M : Type z} [Monoid M] (c : CrossedSystem k D G)
    (deg : G →* M) :
    Algebra (c.comap (MonoidHom.mker deg).subtype) ≃ₐ[k]
      SetLike.GradeZero.subalgebra (gradeByMul c deg) :=
  AlgEquiv.ofAlgHom
    ((comapHom c (MonoidHom.mker deg).subtype).codRestrict
      (SetLike.GradeZero.subalgebra (gradeByMul c deg))
      fun a ↦ range_comapHom_mker_eq_gradeZero c deg ▸ ⟨a, rfl⟩)
    { toFun := gradeZeroMkerInvFun c deg
      map_one' := comapHom_mker_injective c deg <| by
        rw [comapHom_mker_gradeZeroInvFun, map_one, OneMemClass.coe_one]
      map_mul' := fun _ _ ↦ comapHom_mker_injective c deg <| by
        rw [comapHom_mker_gradeZeroInvFun, map_mul, comapHom_mker_gradeZeroInvFun,
          comapHom_mker_gradeZeroInvFun, MulMemClass.coe_mul]
      map_zero' := comapHom_mker_injective c deg <| by
        rw [comapHom_mker_gradeZeroInvFun, map_zero, ZeroMemClass.coe_zero]
      map_add' := fun _ _ ↦ comapHom_mker_injective c deg <| by
        rw [comapHom_mker_gradeZeroInvFun, map_add, comapHom_mker_gradeZeroInvFun,
          comapHom_mker_gradeZeroInvFun, AddMemClass.coe_add]
      commutes' := fun _ ↦ comapHom_mker_injective c deg <| by
        rw [comapHom_mker_gradeZeroInvFun, AlgHom.commutes, _root_.Algebra.algebraMap_eq_smul_one,
          _root_.Algebra.algebraMap_eq_smul_one, SetLike.val_smul, OneMemClass.coe_one] }
    (AlgHom.ext fun x ↦ Subtype.ext (comapHom_mker_gradeZeroInvFun c deg x))
    (AlgHom.ext fun _ ↦ comapHom_mker_injective c deg (comapHom_mker_gradeZeroInvFun c deg _))

/-- Coercion of `gradeZeroMkerAlgEquiv c deg a` to `Algebra c` equals `comapHom c _ a`. -/
@[simp] theorem coe_gradeZeroMkerAlgEquiv_apply {M : Type z} [Monoid M] (c : CrossedSystem k D G)
    (deg : G →* M) (a : Algebra (c.comap (MonoidHom.mker deg).subtype)) :
    (gradeZeroMkerAlgEquiv c deg a : Algebra c) = comapHom c (MonoidHom.mker deg).subtype a := (rfl)

/-- `gradeZeroMkerAlgEquiv c deg` sends `basis _ h` to `basis c h`. -/
theorem coe_gradeZeroMkerAlgEquiv_basis {M : Type z} [Monoid M] (c : CrossedSystem k D G)
    (deg : G →* M) (h : MonoidHom.mker deg) :
    (gradeZeroMkerAlgEquiv c deg (basis (c.comap (MonoidHom.mker deg).subtype) h) : Algebra c) =
      basis c (h : G) := by
  rw [coe_gradeZeroMkerAlgEquiv_apply, comapHom_basis, Submonoid.coe_subtype]

/-- `gradeZeroMkerAlgEquiv c deg` sends `inc _ d` to `inc c d`. -/
theorem coe_gradeZeroMkerAlgEquiv_inc {M : Type z} [Monoid M] (c : CrossedSystem k D G)
    (deg : G →* M) (d : D) :
    (gradeZeroMkerAlgEquiv c deg (inc (c.comap (MonoidHom.mker deg).subtype) d) : Algebra c) =
      inc c d := by rw [coe_gradeZeroMkerAlgEquiv_apply, comapHom_inc]

/-- `gradeZeroMkerAlgEquiv c deg` commutes with left scalar multiplication by `D`. -/
theorem coe_gradeZeroMkerAlgEquiv_smul {M : Type z} [Monoid M] (c : CrossedSystem k D G)
    (deg : G →* M) (d : D) (a : Algebra (c.comap (MonoidHom.mker deg).subtype)) :
    (gradeZeroMkerAlgEquiv c deg (d • a) : Algebra c) =
      d • (gradeZeroMkerAlgEquiv c deg a : Algebra c) := comapHom_smul c _ d a

/-- Applying `comapHom c (MonoidHom.mker deg).subtype` to `(gradeZeroMkerAlgEquiv c deg).symm x`
recovers `(x : Algebra c)`. -/
@[simp] theorem comapHom_gradeZeroMkerAlgEquiv_symm {M : Type z} [Monoid M]
    (c : CrossedSystem k D G) (deg : G →* M)
    (x : SetLike.GradeZero.subalgebra (gradeByMul c deg)) :
    comapHom c (MonoidHom.mker deg).subtype ((gradeZeroMkerAlgEquiv c deg).symm x) =
      (x : Algebra c) := comapHom_mker_gradeZeroInvFun c deg x

end FiberGrading

section GroupDegreeZeroAndHomogeneousUnits

variable {k : Type u} {D : Type v} {G : Type w}
  [CommSemiring k] [Semiring D] [_root_.Algebra k D] [Group G]

/-- Over groups `G` and `M`, `comapHom c deg.ker.subtype` is injective. -/
theorem comapHom_ker_injective {M : Type z} [Group M] (c : CrossedSystem k D G) (deg : G →* M) :
    Function.Injective (comapHom c deg.ker.subtype) := comapHom_mker_injective c deg

/-- Over groups `G` and `M`, `(comapHom c deg.ker.subtype).range` equals
`SetLike.GradeZero.subalgebra (gradeByMul c deg)`. -/
theorem range_comapHom_ker_eq_gradeZero {M : Type z} [Group M] (c : CrossedSystem k D G)
    (deg : G →* M) :
    (comapHom c deg.ker.subtype).range = SetLike.GradeZero.subalgebra (gradeByMul c deg) :=
  range_comapHom_mker_eq_gradeZero c deg

/-- Canonical `k`-algebra isomorphism between `Algebra (c.comap deg.ker.subtype)` and
`SetLike.GradeZero.subalgebra (gradeByMul c deg)`. -/
noncomputable def gradeZeroAlgEquiv {M : Type z} [Group M] (c : CrossedSystem k D G)
    (deg : G →* M) :
    Algebra (c.comap deg.ker.subtype) ≃ₐ[k] SetLike.GradeZero.subalgebra (gradeByMul c deg) :=
  gradeZeroMkerAlgEquiv c deg

/-- Coercion of `gradeZeroAlgEquiv c deg a` to `Algebra c` equals `comapHom c deg.ker.subtype a`. -/
@[simp] theorem coe_gradeZeroAlgEquiv_apply {M : Type z} [Group M] (c : CrossedSystem k D G)
    (deg : G →* M) (a : Algebra (c.comap deg.ker.subtype)) :
    (gradeZeroAlgEquiv c deg a : Algebra c) = comapHom c deg.ker.subtype a := (rfl)

/-- `gradeZeroAlgEquiv c deg` sends `basis _ h` to `basis c h`. -/
theorem coe_gradeZeroAlgEquiv_basis {M : Type z} [Group M] (c : CrossedSystem k D G)
    (deg : G →* M) (h : deg.ker) :
    (gradeZeroAlgEquiv c deg (basis (c.comap deg.ker.subtype) h) : Algebra c) = basis c (h : G) :=
  coe_gradeZeroMkerAlgEquiv_basis c deg h

/-- `gradeZeroAlgEquiv c deg` sends `inc _ d` to `inc c d`. -/
theorem coe_gradeZeroAlgEquiv_inc {M : Type z} [Group M] (c : CrossedSystem k D G)
    (deg : G →* M) (d : D) :
    (gradeZeroAlgEquiv c deg (inc (c.comap deg.ker.subtype) d) : Algebra c) = inc c d :=
  coe_gradeZeroMkerAlgEquiv_inc c deg d

/-- `gradeZeroAlgEquiv c deg` commutes with left scalar multiplication by `D`. -/
theorem coe_gradeZeroAlgEquiv_smul {M : Type z} [Group M] (c : CrossedSystem k D G)
    (deg : G →* M) (d : D) (a : Algebra (c.comap deg.ker.subtype)) :
    (gradeZeroAlgEquiv c deg (d • a) : Algebra c) =
      d • (gradeZeroAlgEquiv c deg a : Algebra c) := coe_gradeZeroMkerAlgEquiv_smul c deg d a

/-- Applying `comapHom c deg.ker.subtype` to `(gradeZeroAlgEquiv c deg).symm x` recovers
`(x : Algebra c)`. -/
@[simp] theorem comapHom_gradeZeroAlgEquiv_symm {M : Type z} [Group M] (c : CrossedSystem k D G)
    (deg : G →* M) (x : SetLike.GradeZero.subalgebra (gradeByMul c deg)) :
    comapHom c deg.ker.subtype ((gradeZeroAlgEquiv c deg).symm x) = (x : Algebra c) :=
  comapHom_gradeZeroMkerAlgEquiv_symm c deg x

/-- Over a group `G`, `u ∈ gradeD c g` is a unit in `Algebra c` iff `(basis c).repr u g` is a unit
in `D`. -/
theorem isUnit_iff_isUnit_repr_of_mem_gradeD (c : CrossedSystem k D G) {g : G} {u : Algebra c}
    (hu : u ∈ gradeD c g) : IsUnit u ↔ IsUnit ((basis c).repr u g) := by
  conv_lhs => rw [eq_repr_smul_basis_of_mem_gradeD hu]
  exact isUnit_smul_basis_iff c ((basis c).repr u g) g

/-- Over a group `G`, `u ∈ gradeD c g` is a unit iff it has a two-sided inverse in
`gradeD c g⁻¹`. -/
theorem isUnit_iff_exists_inv_mem_gradeD (c : CrossedSystem k D G) {g : G} {u : Algebra c}
    (hu : u ∈ gradeD c g) : IsUnit u ↔ ∃ v ∈ gradeD c g⁻¹, u * v = 1 ∧ v * u = 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨v, _, huv, hvu⟩ ↦ ⟨⟨u, v, huv, hvu⟩, rfl⟩⟩
  have hd : IsUnit ((basis c).repr u g) := (isUnit_iff_isUnit_repr_of_mem_gradeD c hu).mp h
  let u₀ := monomialUnit c hd.unit g
  have hu_eq : u = (u₀ : Algebra c) := by
    rw [val_monomialUnit, IsUnit.unit_spec]; exact eq_repr_smul_basis_of_mem_gradeD hu
  exact ⟨(↑u₀⁻¹ : Algebra c), val_inv_monomialUnit c hd.unit g ▸ smul_basis_mem_gradeByD c id g⁻¹ _,
    hu_eq ▸ Units.mul_inv u₀, hu_eq ▸ Units.inv_mul u₀⟩

/-- Three-way equivalence (`List.TFAE`) for invertibility of `u ∈ gradeD c g` over a group `G`. -/
theorem isUnit_tfae_of_mem_gradeD (c : CrossedSystem k D G) {g : G} {u : Algebra c}
    (hu : u ∈ gradeD c g) :
    List.TFAE
      [IsUnit u, IsUnit ((basis c).repr u g), ∃ v ∈ gradeD c g⁻¹, u * v = 1 ∧ v * u = 1] := by
  tfae_have 1 ↔ 2 := isUnit_iff_isUnit_repr_of_mem_gradeD c hu
  tfae_have 1 ↔ 3 := isUnit_iff_exists_inv_mem_gradeD c hu
  tfae_finish

/-- Explicit inverse formula for a homogeneous unit `u : (Algebra c)ˣ` of degree `g ∈ G`:
`(↑u⁻¹ : Algebra c) = (α(g⁻¹, g)⁻¹ * σ_{g⁻¹}(d⁻¹)) • basis c g⁻¹` where `d = (basis c).repr u g`. -/
theorem val_inv_eq_of_mem_gradeD (c : CrossedSystem k D G) {g : G} (u : (Algebra c)ˣ)
    (hu : (u : Algebra c) ∈ gradeD c g) (hd : IsUnit ((basis c).repr (u : Algebra c) g)) :
    (↑u⁻¹ : Algebra c) =
      ((↑(c.factor g⁻¹ g)⁻¹ : D) * c.action g⁻¹ (↑hd.unit⁻¹ : D)) • basis c g⁻¹ := by
  have hu_eq : u = monomialUnit c hd.unit g := Units.ext <| by
    rw [val_monomialUnit, IsUnit.unit_spec]; exact eq_repr_smul_basis_of_mem_gradeD hu
  exact (congrArg (fun x : (Algebra c)ˣ ↦ (↑x⁻¹ : Algebra c)) hu_eq).trans
    (val_inv_monomialUnit c hd.unit g)

/-- If `u : (Algebra c)ˣ` lies in `gradeD c g`, then its inverse `u⁻¹` lies in `gradeD c g⁻¹`. -/
theorem val_inv_mem_gradeD_of_mem_gradeD (c : CrossedSystem k D G) {g : G} (u : (Algebra c)ˣ)
    (hu : (u : Algebra c) ∈ gradeD c g) : (↑u⁻¹ : Algebra c) ∈ gradeD c g⁻¹ := by
  rw [val_inv_eq_of_mem_gradeD c u hu ((isUnit_iff_isUnit_repr_of_mem_gradeD c hu).mp u.isUnit)]
  exact smul_basis_mem_gradeByD c id g⁻¹ _

/-- Over a group `G`, every degree in `Additive G` is realized by a homogeneous unit (`basisUnit`)
in `grade c`, so `TauCeti.homogeneousUnitDegrees (grade c) = ⊤`. -/
@[simp] theorem homogeneousUnitDegrees_grade (c : CrossedSystem k D G) :
    homogeneousUnitDegrees (grade c) = ⊤ :=
  eq_top_iff.mpr fun d _ ↦
    mem_homogeneousUnitDegrees_of_mem (u := basisUnit c d.toMul) <| by
      rw [val_basisUnit, mem_grade_iff]; exact basis_mem_gradeByD c id d.toMul

end GroupDegreeZeroAndHomogeneousUnits

/-! ### 4. Passman--Higman zero-divisor and trivial-units theorems -/

section UniqueProds

variable {k : Type u} {D : Type v} {G : Type w}
  [CommSemiring k] [Semiring D] [_root_.Algebra k D] [Monoid G]

/-- **Unique-product coefficient formula**: if `(g₀, h₀)` is a `UniqueMul` pair for the supports of
`a` and `b` in `Algebra c`, then the `g₀ * h₀`-coordinate of `a * b` is the single twisted product
`a_{g₀} * σ_{g₀}(b_{h₀}) * α(g₀, h₀)`. -/
theorem repr_mul_of_uniqueMul (c : CrossedSystem k D G) {a b : Algebra c} {g₀ h₀ : G}
    (h : UniqueMul ((basis c).repr a).support ((basis c).repr b).support g₀ h₀) :
    (basis c).repr (a * b) (g₀ * h₀) =
      (basis c).repr a g₀ * c.action g₀ ((basis c).repr b h₀) * (c.factor g₀ h₀ : D) := by
  classical
  rw [mul_def, Finsupp.sum, map_sum, ← Finsupp.lapply_apply (R := D) (g₀ * h₀), map_sum]
  simp_rw [Finsupp.sum, map_sum, Finsupp.lapply_apply, map_smul, Module.Basis.repr_self,
    Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply, ← Finset.sum_product']
  refine (Finset.sum_eq_single (g₀, h₀) ?_ ?_).trans (ite_eq_left rfl) <;>
    simp_rw [Finset.mem_product]
  · refine fun gh hgh hne ↦ ite_eq_right fun he ↦ hne <| Prod.ext ?_ ?_
    exacts [(h hgh.1 hgh.2 he).1, (h hgh.1 hgh.2 he).2]
  · refine fun hnotMem ↦ ite_eq_right_iff.mpr fun _ ↦ ?_
    rcases not_and_or.mp hnotMem with hg₀ | hh₀
    · rw [Finsupp.notMem_support_iff.mp hg₀, zero_mul, zero_mul]
    · rw [Finsupp.notMem_support_iff.mp hh₀, map_zero, mul_zero, zero_mul]

/-- **Passman's zero-divisor theorem**: if `D` has no zero divisors and `G` has unique products,
then `Algebra c` has no zero divisors. -/
instance instNoZeroDivisors [NoZeroDivisors D] [UniqueProds G] (c : CrossedSystem k D G) :
    NoZeroDivisors (Algebra c) where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} hab := by
    by_contra! hne
    have ha : ((basis c).repr a).support.Nonempty :=
      Finsupp.support_nonempty_iff.mpr fun h0 ↦ hne.1 ((basis c).repr.map_eq_zero_iff.mp h0)
    have hb : ((basis c).repr b).support.Nonempty :=
      Finsupp.support_nonempty_iff.mpr fun h0 ↦ hne.2 ((basis c).repr.map_eq_zero_iff.mp h0)
    obtain ⟨g₀, hg₀, h₀, hh₀, huniq⟩ := UniqueProds.uniqueMul_of_nonempty ha hb
    have hcoeff := repr_mul_of_uniqueMul c huniq
    rw [hab, map_zero, Finsupp.zero_apply] at hcoeff
    have hg₀' : (basis c).repr a g₀ ≠ 0 := Finsupp.mem_support_iff.mp hg₀
    have hh₀' : c.action g₀ ((basis c).repr b h₀) ≠ 0 :=
      (c.action g₀).map_ne_zero_iff.mpr (Finsupp.mem_support_iff.mp hh₀)
    exact mul_ne_zero hg₀' hh₀' <| by
      rw [← Units.mul_inv_cancel_right (_ * _) (c.factor g₀ h₀), ← hcoeff, zero_mul]

/-- If `R` is a domain and `G` is a monoid with unique products, then `Algebra c` is a domain. -/
instance instIsDomain {R : Type v} [Ring R] [IsDomain R] [_root_.Algebra k R] [UniqueProds G]
    (c : CrossedSystem k R G) : IsDomain (Algebra c) := NoZeroDivisors.to_isDomain (Algebra c)

end UniqueProds

section TrivialUnits

variable {k : Type u} {D : Type v} {G : Type w}
  [CommSemiring k] [Semiring D] [_root_.Algebra k D] [Group G]

/-- Multiplication law for monomial units in `(Algebra c)ˣ`. -/
theorem monomialUnit_mul (c : CrossedSystem k D G) (u₁ u₂ : Dˣ) (g₁ g₂ : G) :
    monomialUnit c u₁ g₁ * monomialUnit c u₂ g₂ =
      monomialUnit c (u₁ * Units.map (c.action g₁).toMonoidHom u₂ * c.factor g₁ g₂) (g₁ * g₂) :=
  Units.ext <| by
    rw [Units.val_mul, val_monomialUnit, val_monomialUnit, val_monomialUnit,
      smul_basis_mul_smul_basis]; rfl

/-- The monomial unit `monomialUnit c 1 1` is the identity unit `1`. -/
theorem monomialUnit_one_one (c : CrossedSystem k D G) : monomialUnit c 1 1 = 1 :=
  Units.ext <| by rw [val_monomialUnit, Units.val_one, one_smul, basis_one, Units.val_one]

/-- A monomial unit with coefficient `1` equals `basisUnit c g`. -/
@[simp] theorem monomialUnit_one_left (c : CrossedSystem k D G) (g : G) :
    monomialUnit c 1 g = basisUnit c g := by rw [monomialUnit_def, map_one, one_mul]

/-- A monomial unit at the identity group element equals `Units.map (inc c : D →* Algebra c) u`. -/
@[simp] theorem monomialUnit_one_right (c : CrossedSystem k D G) (u : Dˣ) :
    monomialUnit c u 1 = Units.map (inc c : D →* Algebra c) u :=
  Units.ext <| by rw [val_monomialUnit, Units.coe_map, MonoidHom.coe_ofClass, inc_apply]

/-- Over a nontrivial coefficient algebra `D`, `(u, g) ↦ monomialUnit c u g` is injective. -/
theorem monomialUnit_injective [Nontrivial D] (c : CrossedSystem k D G) :
    Function.Injective (Function.uncurry (monomialUnit c)) := by
  rintro ⟨u₁, g₁⟩ ⟨u₂, g₂⟩ h
  have hval : (u₁ : D) • basis c g₁ = (u₂ : D) • basis c g₂ := by
    simpa only [Function.uncurry_apply_pair, val_monomialUnit] using congrArg Units.val h
  have hg : g₁ = g₂ := by
    by_contra hne
    have hc := congrArg (fun a ↦ (basis c).repr a g₁) hval
    simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at hc
    exact u₁.ne_zero hc
  subst hg
  have hc := congrArg (fun a ↦ (basis c).repr a g₁) hval
  simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_eq_same] at hc
  exact Prod.ext (Units.ext hc) rfl

/-- The induced map `Units.map (inc c : D →* Algebra c) : Dˣ →* (Algebra c)ˣ` is injective. -/
theorem unitsMap_inc_injective (c : CrossedSystem k D G) :
    Function.Injective (Units.map (inc c : D →* Algebra c)) := fun _ _ h ↦
  Units.ext <| inc_injective <| by
    simpa only [Units.coe_map, MonoidHom.coe_ofClass] using congrArg Units.val h

/-- **Higman--Passman support-one lemma**: over a nontrivial zero-divisor-free `D` and a
two-unique-product group `G`, any right-invertible `u` (`u * w = 1`) has singleton support. -/
theorem card_support_repr_eq_one_of_mul_eq_one [Nontrivial D] [NoZeroDivisors D]
    [TwoUniqueProds G] (c : CrossedSystem k D G) {u w : Algebra c} (huw : u * w = 1) :
    ((basis c).repr u).support.card = 1 := by
  have hu0 : u ≠ 0 := fun h0 ↦ one_ne_zero (α := Algebra c) (by rw [← huw, h0, zero_mul])
  have hw0 : w ≠ 0 := fun h0 ↦ one_ne_zero (α := Algebra c) (by rw [← huw, h0, mul_zero])
  set S := ((basis c).repr u).support; set T := ((basis c).repr w).support
  have hS : 1 ≤ S.card := Finset.card_pos.mpr
    (Finsupp.support_nonempty_iff.mpr fun h0 ↦ hu0 ((basis c).repr.map_eq_zero_iff.mp h0))
  have hT : 1 ≤ T.card := Finset.card_pos.mpr
    (Finsupp.support_nonempty_iff.mpr fun h0 ↦ hw0 ((basis c).repr.map_eq_zero_iff.mp h0))
  have hle : S.card * T.card ≤ 1 := by
    by_contra! hgt
    obtain ⟨p₁, hp₁, p₂, hp₂, hne, hu₁, hu₂⟩ := TwoUniqueProds.uniqueMul_of_one_lt_card hgt
    rw [Finset.mem_product] at hp₁ hp₂
    have hne_coeff : ∀ {p : G × G}, p.1 ∈ S → p.2 ∈ T → UniqueMul S T p.1 p.2 → p.1 * p.2 = 1 := by
      intro p hpS hpT hup
      have hc := repr_mul_of_uniqueMul c hup
      have hnz : (basis c).repr u p.1 * c.action p.1 ((basis c).repr w p.2) *
          c.factor p.1 p.2 ≠ 0 := fun hzero ↦ by
        have h1 : (basis c).repr u p.1 ≠ 0 := Finsupp.mem_support_iff.mp hpS
        have h2 : c.action p.1 ((basis c).repr w p.2) ≠ 0 :=
          (c.action p.1).map_ne_zero_iff.mpr (Finsupp.mem_support_iff.mp hpT)
        exact mul_ne_zero h1 h2
          ((Units.mul_inv_cancel_right (_ * _) (c.factor p.1 p.2)).symm.trans
            (by rw [hzero, zero_mul]))
      rw [← hc, huw, Algebra.one_def, Module.Basis.repr_self] at hnz
      exact (Finsupp.single_apply_ne_zero.mp hnz).1
    exact hne (Prod.ext_iff.mpr
      (hu₁ hp₂.1 hp₂.2 ((hne_coeff hp₂.1 hp₂.2 hu₂).trans (hne_coeff hp₁.1 hp₁.2 hu₁).symm))).symm
  exact le_antisymm (le_trans (Nat.le_mul_of_pos_right S.card hT) hle) hS

/-- **Higman--Passman trivial-units theorem**: every unit of `Algebra c` over a nontrivial
zero-divisor-free `D` and a two-unique-product group `G` is a monomial unit `monomialUnit c v g`. -/
theorem exists_monomialUnit_of_unit [Nontrivial D] [NoZeroDivisors D] [TwoUniqueProds G]
    (c : CrossedSystem k D G) (u : (Algebra c)ˣ) :
    ∃ (v : Dˣ) (g : G), monomialUnit c v g = u := by
  obtain ⟨g, hg⟩ := Finset.card_eq_one.mp (card_support_repr_eq_one_of_mul_eq_one c u.mul_inv)
  have hu_mem : (u : Algebra c) ∈ gradeD c g := fun h hh ↦
    Finset.mem_singleton.mp (hg ▸ Finsupp.mem_support_iff.mpr hh)
  have hu_eq := eq_repr_smul_basis_of_mem_gradeD hu_mem
  have hd : IsUnit ((basis c).repr (u : Algebra c) g) :=
    (isUnit_smul_basis_iff c _ g).mp (hu_eq ▸ u.isUnit)
  exact ⟨hd.unit, g, Units.ext <| by rw [val_monomialUnit, IsUnit.unit_spec, ← hu_eq]⟩

/-- Characterization of units in `Algebra c` under `[Nontrivial D] [NoZeroDivisors D]` and
`[TwoUniqueProds G]`: `IsUnit a ↔ ∃ (v : Dˣ) (g : G), a = (v : D) • basis c g`. -/
theorem isUnit_iff_exists_monomialUnit [Nontrivial D] [NoZeroDivisors D] [TwoUniqueProds G]
    (c : CrossedSystem k D G) (a : Algebra c) :
    IsUnit a ↔ ∃ (v : Dˣ) (g : G), a = (v : D) • basis c g := by
  refine ⟨fun ha ↦ ?_, fun ⟨v, g, h⟩ ↦ h ▸ val_monomialUnit c v g ▸ (monomialUnit c v g).isUnit⟩
  obtain ⟨v, g, hvg⟩ := exists_monomialUnit_of_unit c ha.unit
  exact ⟨v, g, by rw [← ha.unit_spec, ← hvg, val_monomialUnit]⟩

/-- Unique monomial factorization of units in `(Algebra c)ˣ`: for every `u : (Algebra c)ˣ`, there
exists a unique pair `(v, g) : Dˣ × G` such that `monomialUnit c v g = u`. -/
theorem existsUnique_monomialUnit [Nontrivial D] [NoZeroDivisors D] [TwoUniqueProds G]
    (c : CrossedSystem k D G) (u : (Algebra c)ˣ) :
    ∃! p : Dˣ × G, monomialUnit c p.1 p.2 = u := by
  obtain ⟨v, g, hvg⟩ := exists_monomialUnit_of_unit c u
  exact ⟨(v, g), hvg, fun _ hp ↦ monomialUnit_injective c (hp.trans hvg.symm)⟩

private noncomputable def monomialUnitPair [Nontrivial D] [NoZeroDivisors D] [TwoUniqueProds G]
    (c : CrossedSystem k D G) (u : (Algebra c)ˣ) : Dˣ × G := (existsUnique_monomialUnit c u).choose

private theorem monomialUnitPair_spec [Nontrivial D] [NoZeroDivisors D] [TwoUniqueProds G]
    (c : CrossedSystem k D G) (u : (Algebra c)ˣ) :
    monomialUnit c (monomialUnitPair c u).1 (monomialUnitPair c u).2 = u :=
  (existsUnique_monomialUnit c u).choose_spec.1

private theorem monomialUnitPair_eq_of_eq [Nontrivial D] [NoZeroDivisors D] [TwoUniqueProds G]
    (c : CrossedSystem k D G) {u : (Algebra c)ˣ} {v : Dˣ} {g : G} (h : monomialUnit c v g = u) :
    monomialUnitPair c u = (v, g) := ((existsUnique_monomialUnit c u).choose_spec.2 (v, g) h).symm

/-- The degree group homomorphism `∂ : (Algebra c)ˣ →* G` sending `monomialUnit c v g ↦ g` when
`D` is nontrivial without zero divisors and `G` has two unique products. -/
noncomputable def unitDegree [Nontrivial D] [NoZeroDivisors D] [TwoUniqueProds G]
    (c : CrossedSystem k D G) : (Algebra c)ˣ →* G where
  toFun u := (monomialUnitPair c u).2
  map_one' := congrArg Prod.snd (monomialUnitPair_eq_of_eq c (monomialUnit_one_one c))
  map_mul' u₁ u₂ := by
    have hmul : monomialUnit c
        ((monomialUnitPair c u₁).1 *
          Units.map (c.action (monomialUnitPair c u₁).2).toMonoidHom (monomialUnitPair c u₂).1 *
          c.factor (monomialUnitPair c u₁).2 (monomialUnitPair c u₂).2)
        ((monomialUnitPair c u₁).2 * (monomialUnitPair c u₂).2) = u₁ * u₂ := by
      rw [← monomialUnit_mul, monomialUnitPair_spec, monomialUnitPair_spec]
    exact congrArg Prod.snd (monomialUnitPair_eq_of_eq c hmul)

/-- Definitional unfolding of `CrossedSystem.Algebra.unitDegree`. -/
theorem unitDegree_def [Nontrivial D] [NoZeroDivisors D] [TwoUniqueProds G]
    (c : CrossedSystem k D G) (u : (Algebra c)ˣ) :
    unitDegree c u = (existsUnique_monomialUnit c u).choose.2 := (rfl)

/-- The unit degree of `monomialUnit c v g` is `g`. -/
@[simp, grind =] theorem unitDegree_monomialUnit [Nontrivial D] [NoZeroDivisors D]
    [TwoUniqueProds G] (c : CrossedSystem k D G) (v : Dˣ) (g : G) :
    unitDegree c (monomialUnit c v g) = g := congrArg Prod.snd (monomialUnitPair_eq_of_eq c rfl)

/-- The unit degree of `basisUnit c g` is `g`. -/
@[simp] theorem unitDegree_basisUnit [Nontrivial D] [NoZeroDivisors D] [TwoUniqueProds G]
    (c : CrossedSystem k D G) (g : G) : unitDegree c (basisUnit c g) = g := by
  rw [← monomialUnit_one_left, unitDegree_monomialUnit]

/-- Units embedded from `Dˣ` via `inc c` have unit degree `1`. -/
@[simp] theorem unitDegree_unitsMap_inc [Nontrivial D] [NoZeroDivisors D] [TwoUniqueProds G]
    (c : CrossedSystem k D G) (v : Dˣ) :
    unitDegree c (Units.map (inc c : D →* Algebra c) v) = 1 := by
  rw [← monomialUnit_one_right, unitDegree_monomialUnit]

/-- `unitDegree c : (Algebra c)ˣ →* G` is surjective, split set-theoretically by `basisUnit c`. -/
theorem unitDegree_surjective [Nontrivial D] [NoZeroDivisors D] [TwoUniqueProds G]
    (c : CrossedSystem k D G) : Function.Surjective (unitDegree c) :=
  fun g ↦ ⟨basisUnit c g, unitDegree_basisUnit c g⟩

/-- Exactness at `(Algebra c)ˣ`: `(unitDegree c).ker` is `(Units.map (inc c : D →* _)).range`. -/
theorem ker_unitDegree [Nontrivial D] [NoZeroDivisors D] [TwoUniqueProds G]
    (c : CrossedSystem k D G) :
    (unitDegree c).ker = (Units.map (inc c : D →* Algebra c)).range := by
  ext u; rw [MonoidHom.mem_ker, MonoidHom.mem_range]
  refine ⟨fun hu ↦ ?_, fun ⟨v, hv⟩ ↦ by rw [← hv, unitDegree_unitsMap_inc]⟩
  obtain ⟨v, g, rfl⟩ := exists_monomialUnit_of_unit c u
  rw [unitDegree_monomialUnit] at hu; subst hu; exact ⟨v, (monomialUnit_one_right c v).symm⟩

/-- For `CrossedSystem.ofAlgAutHom σ` (`α = 1`), `g ↦ basisUnit _ g` is a group homomorphism. -/
noncomputable def basisUnitHom (σ : G →* (D ≃ₐ[k] D)) :
    G →* (Algebra (CrossedSystem.ofAlgAutHom σ))ˣ :=
  ⟨⟨basisUnit (CrossedSystem.ofAlgAutHom σ),
      Units.ext (by rw [val_basisUnit, basis_one, Units.val_one])⟩,
    fun g h ↦ Units.ext <| by
      rw [Units.val_mul, val_basisUnit, val_basisUnit, val_basisUnit, basis_mul_basis,
        CrossedSystem.ofAlgAutHom_factor, Units.val_one, map_one, one_mul]⟩

/-- Definitional unfolding of `CrossedSystem.Algebra.basisUnitHom`. -/
theorem basisUnitHom_def (σ : G →* (D ≃ₐ[k] D)) :
    basisUnitHom σ = ⟨⟨basisUnit (CrossedSystem.ofAlgAutHom σ),
      Units.ext (by rw [val_basisUnit, basis_one, Units.val_one])⟩,
      fun g h ↦ Units.ext <| by
        rw [Units.val_mul, val_basisUnit, val_basisUnit, val_basisUnit, basis_mul_basis,
          CrossedSystem.ofAlgAutHom_factor, Units.val_one, map_one, one_mul]⟩ := (rfl)

/-- Evaluating `basisUnitHom σ` at `g` yields `basisUnit (CrossedSystem.ofAlgAutHom σ) g`. -/
@[simp, grind =] theorem basisUnitHom_apply (σ : G →* (D ≃ₐ[k] D)) (g : G) :
    basisUnitHom σ g = basisUnit (CrossedSystem.ofAlgAutHom σ) g := (rfl)

/-- `basisUnitHom σ` splits `unitDegree (CrossedSystem.ofAlgAutHom σ)`. -/
@[simp] theorem unitDegree_comp_basisUnitHom [Nontrivial D] [NoZeroDivisors D] [TwoUniqueProds G]
    (σ : G →* (D ≃ₐ[k] D)) :
    (unitDegree (CrossedSystem.ofAlgAutHom σ)).comp (basisUnitHom σ) = MonoidHom.id G := by
  ext g; simp

private theorem unitsMap_inc_comp_unitsMulAut (σ : G →* (D ≃ₐ[k] D)) (g : G) :
    (Units.map (inc (CrossedSystem.ofAlgAutHom σ) : D →* _)).comp
        (CrossedSystem.unitsMulAut σ g).toMonoidHom =
      (MulAut.conj (basisUnitHom σ g)).toMonoidHom.comp
        (Units.map (inc (CrossedSystem.ofAlgAutHom σ) : D →* _)) := by
  ext v : 1; apply Units.ext
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Units.coe_map, MonoidHom.coe_ofClass,
    CrossedSystem.coe_unitsMulAut_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply, Units.val_mul, Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass,
    basisUnitHom_apply, val_basisUnit, ← CrossedSystem.ofAlgAutHom_action σ g]
  symm; rw [basis_mul_inc, mul_assoc, ← val_basisUnit _ g, Units.mul_inv, mul_one]

private noncomputable def fromSemidirectProduct (σ : G →* (D ≃ₐ[k] D)) :
    Dˣ ⋊[CrossedSystem.unitsMulAut σ] G →* (Algebra (CrossedSystem.ofAlgAutHom σ))ˣ :=
  SemidirectProduct.lift (Units.map (inc (CrossedSystem.ofAlgAutHom σ) : D →* _))
    (basisUnitHom σ) (unitsMap_inc_comp_unitsMulAut σ)

private theorem fromSemidirectProduct_apply (σ : G →* (D ≃ₐ[k] D))
    (p : Dˣ ⋊[CrossedSystem.unitsMulAut σ] G) :
    fromSemidirectProduct σ p = monomialUnit (CrossedSystem.ofAlgAutHom σ) p.left p.right := by
  rw [fromSemidirectProduct, SemidirectProduct.lift, MonoidHom.coe_mk, OneHom.coe_mk,
    basisUnitHom_apply, monomialUnit_def]

/-- Canonical group isomorphism `(Algebra (CrossedSystem.ofAlgAutHom σ))ˣ ≃*
Dˣ ⋊[CrossedSystem.unitsMulAut σ] G` when `D` is nontrivial without zero divisors and `G` has two
unique products. -/
noncomputable def unitsEquivSemidirectProduct [Nontrivial D] [NoZeroDivisors D] [TwoUniqueProds G]
    (σ : G →* (D ≃ₐ[k] D)) :
    (Algebra (CrossedSystem.ofAlgAutHom σ))ˣ ≃* Dˣ ⋊[CrossedSystem.unitsMulAut σ] G :=
  MulEquiv.symm
    { fromSemidirectProduct σ with
      invFun := fun u ↦ ⟨(monomialUnitPair (CrossedSystem.ofAlgAutHom σ) u).1,
        (monomialUnitPair (CrossedSystem.ofAlgAutHom σ) u).2⟩
      left_inv := fun p ↦ by
        have hp := monomialUnitPair_eq_of_eq (CrossedSystem.ofAlgAutHom σ)
          (fromSemidirectProduct_apply σ p).symm
        exact SemidirectProduct.ext (congrArg Prod.fst hp) (congrArg Prod.snd hp)
      right_inv := fun u ↦ (fromSemidirectProduct_apply σ _).trans
        (monomialUnitPair_spec (CrossedSystem.ofAlgAutHom σ) u) }

/-- `unitsEquivSemidirectProduct σ` maps `monomialUnit _ v g` to `⟨v, g⟩`. -/
@[simp] theorem unitsEquivSemidirectProduct_monomialUnit [Nontrivial D] [NoZeroDivisors D]
    [TwoUniqueProds G] (σ : G →* (D ≃ₐ[k] D)) (v : Dˣ) (g : G) :
    unitsEquivSemidirectProduct σ (monomialUnit (CrossedSystem.ofAlgAutHom σ) v g) = ⟨v, g⟩ := by
  have hp := monomialUnitPair_eq_of_eq (CrossedSystem.ofAlgAutHom σ)
    (rfl : monomialUnit (CrossedSystem.ofAlgAutHom σ) v g = _)
  exact SemidirectProduct.ext (congrArg Prod.fst hp) (congrArg Prod.snd hp)

/-- The right projection of `unitsEquivSemidirectProduct σ u` equals `unitDegree _ u`. -/
@[simp] theorem unitsEquivSemidirectProduct_right [Nontrivial D] [NoZeroDivisors D]
    [TwoUniqueProds G] (σ : G →* (D ≃ₐ[k] D))
    (u : (Algebra (CrossedSystem.ofAlgAutHom σ))ˣ) :
    (unitsEquivSemidirectProduct σ u).right = unitDegree (CrossedSystem.ofAlgAutHom σ) u := (rfl)

/-- `(unitsEquivSemidirectProduct σ).symm` maps `p` to `monomialUnit _ p.left p.right`. -/
@[simp] theorem unitsEquivSemidirectProduct_symm_apply [Nontrivial D] [NoZeroDivisors D]
    [TwoUniqueProds G] (σ : G →* (D ≃ₐ[k] D)) (p : Dˣ ⋊[CrossedSystem.unitsMulAut σ] G) :
    (unitsEquivSemidirectProduct σ).symm p =
      monomialUnit (CrossedSystem.ofAlgAutHom σ) p.left p.right := fromSemidirectProduct_apply σ p

end TrivialUnits

/-! ### 5. Torsion counterexamples and noncommutative domain witness -/

section Witnesses

/-- Explicit nonzero zero divisors `([1] - [s]) * ([1] + [s]) = 0` in
`Algebra (CrossedSystem.trivial ℚ ℚ (Multiplicative (ZMod 2)))`. -/
private theorem zmod2_zero_divisors_witness :
    ∃ a b : Algebra (CrossedSystem.trivial ℚ ℚ (Multiplicative (ZMod 2))),
      a ≠ 0 ∧ b ≠ 0 ∧ a * b = 0 := by
  let s : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have hs1 : (1 : Multiplicative (ZMod 2)) ≠ s := by decide
  have hss : s * s = 1 := by decide
  let b1 := basis (CrossedSystem.trivial ℚ ℚ (Multiplicative (ZMod 2))) 1
  let bs := basis (CrossedSystem.trivial ℚ ℚ (Multiplicative (ZMod 2))) s
  refine ⟨b1 - bs, b1 + bs, fun h0 ↦ ?_, fun h0 ↦ ?_, ?_⟩
  · have hc := congrArg (fun x ↦ (basis _).repr x 1) h0
    rw [map_sub, map_zero, Finsupp.sub_apply, Finsupp.zero_apply, Module.Basis.repr_self,
      Module.Basis.repr_self, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hs1] at hc
    norm_num at hc
  · have hc := congrArg (fun x ↦ (basis _).repr x 1) h0
    rw [map_add, map_zero, Finsupp.add_apply, Finsupp.zero_apply, Module.Basis.repr_self,
      Module.Basis.repr_self, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hs1] at hc
    norm_num at hc
  · dsimp only [b1, bs]
    simp only [sub_mul, mul_add, basis_mul_basis, CrossedSystem.trivial_factor,
      Units.val_one, map_one, one_mul, mul_one, hss]; abel

/-- `Algebra (CrossedSystem.trivial ℚ ℚ (Multiplicative (ZMod 2)))` fails `NoZeroDivisors`. -/
theorem not_noZeroDivisors_trivial_zmod2 :
    ¬ NoZeroDivisors (Algebra (CrossedSystem.trivial ℚ ℚ (Multiplicative (ZMod 2)))) := fun _ ↦ by
  obtain ⟨a, b, ha, hb, hab⟩ := zmod2_zero_divisors_witness
  exact (eq_zero_or_eq_zero_of_mul_eq_zero hab).elim ha hb

/-- Explicit non-monomial unit `u = (3/2)[1] - (1/2)[s] = e_+ + 2 e_-` in
`Algebra (CrossedSystem.trivial ℚ ℚ (Multiplicative (ZMod 2)))`. -/
noncomputable def zmod2NonMonomialUnit :
    (Algebra (CrossedSystem.trivial ℚ ℚ (Multiplicative (ZMod 2))))ˣ := by
  let s : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have hss : s * s = 1 := by decide
  let b1 := basis (CrossedSystem.trivial ℚ ℚ (Multiplicative (ZMod 2))) 1
  let bs := basis (CrossedSystem.trivial ℚ ℚ (Multiplicative (ZMod 2))) s
  refine ⟨(3 / 2 : ℚ) • b1 + (-1 / 2 : ℚ) • bs, (3 / 4 : ℚ) • b1 + (1 / 4 : ℚ) • bs, ?_, ?_⟩
  · dsimp only [b1, bs]
    simp only [add_mul, mul_add, smul_basis_mul_smul_basis, CrossedSystem.trivial_action,
      AlgEquiv.coe_refl, id_eq, CrossedSystem.trivial_factor, Units.val_one, mul_one, one_mul, hss]
    calc
      ((3 / 2 : ℚ) * (3 / 4)) • b1 + ((-1 / 2 : ℚ) * (3 / 4)) • bs +
          (((3 / 2 : ℚ) * (1 / 4)) • bs + ((-1 / 2 : ℚ) * (1 / 4)) • b1)
        = ((3 / 2 : ℚ) * (3 / 4) + (-1 / 2) * (1 / 4)) • b1 +
            ((-1 / 2 : ℚ) * (3 / 4) + (3 / 2) * (1 / 4)) • bs := by rw [add_smul, add_smul]; abel
      _ = (1 : ℚ) • b1 + (0 : ℚ) • bs := by norm_num
      _ = 1 := by rw [one_smul, zero_smul, add_zero]; exact basis_one
  · dsimp only [b1, bs]
    simp only [add_mul, mul_add, smul_basis_mul_smul_basis, CrossedSystem.trivial_action,
      AlgEquiv.coe_refl, id_eq, CrossedSystem.trivial_factor, Units.val_one, mul_one, one_mul, hss]
    calc
      ((3 / 4 : ℚ) * (3 / 2)) • b1 + ((1 / 4 : ℚ) * (3 / 2)) • bs +
          (((3 / 4 : ℚ) * (-1 / 2)) • bs + ((1 / 4 : ℚ) * (-1 / 2)) • b1)
        = ((3 / 4 : ℚ) * (3 / 2) + (1 / 4) * (-1 / 2)) • b1 +
            ((1 / 4 : ℚ) * (3 / 2) + (3 / 4) * (-1 / 2)) • bs := by rw [add_smul, add_smul]; abel
      _ = (1 : ℚ) • b1 + (0 : ℚ) • bs := by norm_num
      _ = 1 := by rw [one_smul, zero_smul, add_zero]; exact basis_one

/-- `zmod2NonMonomialUnit` has two-element support `{1, s}` in `Multiplicative (ZMod 2)`. -/
theorem card_support_zmod2NonMonomialUnit :
    ((basis (CrossedSystem.trivial ℚ ℚ (Multiplicative (ZMod 2)))).repr
      (zmod2NonMonomialUnit :
        Algebra (CrossedSystem.trivial ℚ ℚ (Multiplicative (ZMod 2))))).support.card = 2 := by
  let s : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have hs1 : (1 : Multiplicative (ZMod 2)) ≠ s := by decide
  have hs : s ≠ 1 := hs1.symm
  have hsupp : ((basis (CrossedSystem.trivial ℚ ℚ (Multiplicative (ZMod 2)))).repr
      (zmod2NonMonomialUnit :
        Algebra (CrossedSystem.trivial ℚ ℚ (Multiplicative (ZMod 2))))).support = {1, s} := by
    ext g; rw [Finset.mem_insert, Finset.mem_singleton, Finsupp.mem_support_iff]
    change (basis (CrossedSystem.trivial ℚ ℚ (Multiplicative (ZMod 2)))).repr
      ((3 / 2 : ℚ) • basis _ 1 + (-1 / 2 : ℚ) • basis _ s) g ≠ 0 ↔ _
    have hg : g = 1 ∨ g = s := by revert g; decide
    rcases hg with rfl | rfl
    · rw [map_add, map_smul, map_smul, Finsupp.add_apply, Module.Basis.repr_self,
        Module.Basis.repr_self, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul,
        smul_eq_mul, mul_one, mul_one, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hs1]
      simp only [true_or, iff_true]; norm_num
    · rw [map_add, map_smul, map_smul, Finsupp.add_apply, Module.Basis.repr_self,
        Module.Basis.repr_self, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul,
        smul_eq_mul, mul_one, mul_one, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hs]
      simp only [or_true, iff_true]; norm_num
  rw [hsupp, Finset.card_pair hs1]

/-- `zmod2NonMonomialUnit` is not of the form `monomialUnit _ v g`. -/
theorem not_exists_monomialUnit_zmod2NonMonomialUnit :
    ¬ ∃ (v : ℚˣ) (g : Multiplicative (ZMod 2)),
      monomialUnit (CrossedSystem.trivial ℚ ℚ (Multiplicative (ZMod 2))) v g =
        zmod2NonMonomialUnit := by
  rintro ⟨v, g, hvg⟩
  have hcard := card_support_zmod2NonMonomialUnit
  rw [← hvg, val_monomialUnit, map_smul, Module.Basis.repr_self, Finsupp.smul_single,
    smul_eq_mul, mul_one, Finsupp.support_single g v.ne_zero, Finset.card_singleton] at hcard
  omega

private noncomputable def ratPolyShiftAutHom : Multiplicative ℤ →* (ℚ[X] ≃ₐ[ℚ] ℚ[X]) :=
  ⟨⟨fun g ↦ taylorEquiv (g.toAdd : ℚ), AlgEquiv.ext fun p ↦ taylor_zero p⟩,
    fun g h ↦ AlgEquiv.ext fun p ↦ by
      change taylor ((g * h).toAdd : ℚ) p = taylor (g.toAdd : ℚ) (taylor (h.toAdd : ℚ) p)
      rw [toAdd_mul, Int.cast_add, taylor_taylor]⟩

/-- Skew-action crossed system `(ℚ[X], Multiplicative ℤ, n ↦ (X ↦ X + n), 1)` over `ℚ`. -/
noncomputable def ratPolyShiftSystem : CrossedSystem ℚ ℚ[X] (Multiplicative ℤ) :=
  CrossedSystem.ofAlgAutHom ratPolyShiftAutHom

/-- Concrete nontrivial witness on `Algebra ratPolyShiftSystem`: `ℚ[X]` is a domain and
`Multiplicative ℤ` has two unique products, yielding a genuinely noncommutative domain crossed
product whose units are all uniquely monomials. -/
theorem ratPolyShiftSystem_domain_noncomm_monomialUnits :
    IsDomain (Algebra ratPolyShiftSystem) ∧
      (∃ x y : Algebra ratPolyShiftSystem, x * y ≠ y * x) ∧
      (∀ u : (Algebra ratPolyShiftSystem)ˣ,
        ∃! p : ℚ[X]ˣ × Multiplicative ℤ, monomialUnit ratPolyShiftSystem p.1 p.2 = u) := by
  refine ⟨inferInstance, ?_, existsUnique_monomialUnit ratPolyShiftSystem⟩
  let t : Multiplicative ℤ := Multiplicative.ofAdd 1
  refine ⟨inc ratPolyShiftSystem X, basis ratPolyShiftSystem t, fun hcomm ↦ ?_⟩
  rw [basis_mul_inc] at hcomm
  have hact : ratPolyShiftSystem.action t X = X + 1 := by
    rw [ratPolyShiftSystem, CrossedSystem.ofAlgAutHom_action]
    change taylor ((Multiplicative.ofAdd (1 : ℤ)).toAdd : ℚ) X = X + 1
    rw [toAdd_ofAdd, Int.cast_one, taylor_X, map_one]
  rw [hact, ← smul_def, ← smul_def] at hcomm
  have hc := congrArg (fun a ↦ ((basis ratPolyShiftSystem).repr a t).coeff 0) hcomm
  simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_eq_same, coeff_X_zero, coeff_add, AddMonoidAlgebra.coeff_one_zero,
    zero_add] at hc
  exact zero_ne_one hc

end Witnesses

end Algebra

end PaperLib.CrossedSystem
