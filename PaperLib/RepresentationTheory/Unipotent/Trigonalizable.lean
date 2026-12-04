module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.RepresentationTheory.Intertwining
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic

import TauCeti.LinearAlgebra.ExtensionBasis
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Nilpotent
import TauCeti.RepresentationTheory.Unipotent.DerivedEigenvector
import TauCeti.RepresentationTheory.Unipotent.Quotient
import TauCeti.RepresentationTheory.Unipotent.Solvable

/-!
# Trigonalizable Representations and Unipotence of the Commutator Subgroup

This module develops trigonalizable linear representations over commutative rings and algebraically
closed fields, relating simultaneous upper-triangularization to diagonal character projections and
the unipotency, nilpotency, and solvability of the commutator subgroup:

1. **Trigonalizable representations**: `Representation.IsTrigonalizable` characterizes `K`-linear
   representations admitting a `Fin n`-indexed `K`-basis in which every `ρ g` is upper triangular,
   with functoriality, `Equiv` invariance, and the bridge from unipotent representations.
2. **Diagonal characters and derived unipotency**: in an upper-triangular basis `b`, diagonal
   entries form characters `Representation.trigonalDiagChar` and `Representation.trigonalDiagHom`
   whose kernel acts upper-unitriangularly (`(ρ g - 1) ^ n = 0`) and contains `commutator G`.
3. **Faithful solvability and derived nilpotency**: restricting to `(trigonalDiagHom ρ b hb).ker`
   into `TauCeti.upperUnitriangularGroup (Fin n) K` shows that faithful trigonalizable groups are
   solvable with `Group.nilpotencyClass (commutator G) ≤ n - 1`.
4. **Derived-subgroup equivalence over algebraically closed fields**: over `[IsAlgClosed K]`, a
   finite-dimensional group representation is trigonalizable iff `commutator G` acts unipotently.
5. **Sharpness witnesses**: `Representation.zmodTwoSignRat` (trigonalizable, non-unipotent),
   `Representation.zmodFourQuarterTurn` (abelian, non-trigonalizable over `ℚ`), and
   `Representation.standardGL (Fin 2) K` (non-trigonalizable over every field `K`).

## Main declarations

* `Representation.IsTrigonalizable`: simultaneous upper-triangularizability in a `Fin n`-basis,
  with `isTrigonalizable_trivial`, `IsTrigonalizable.comp`, `isTrigonalizable_comp_surjective_iff`,
  `Equiv.isTrigonalizable_iff`, and `isTrigonalizable_of_forall_isNilpotent_sub_one`.
* `Representation.trigonalDiagChar`, `Representation.trigonalDiagHom`,
  `Representation.kerTrigonalDiagToUpperUnitriangular`: diagonal characters, unitriangular kernel,
  commutator unipotency (`IsTrigonalizable.isNilpotent_sub_one_commutator`), derived nilpotency
  (`isNilpotent_commutator_of_injective_of_isTrigonalizable`), and solvability
  (`isSolvable_of_injective_of_isTrigonalizable`).
* `Representation.isTrigonalizable_iff_commutator_isUnipotent`,
  `Representation.isTrigonalizable_tfae`, `Representation.isTrigonalizable_of_isMulCommutative`:
  derived-subgroup characterization and abelian Lie--Kolchin theorem over `[IsAlgClosed K]`.
* `Representation.zmodTwoSignRat`, `Representation.zmodFourQuarterTurn`,
  `Representation.standardGL`: sharpness and separation witnesses.
-/

@[expose] public section

open scoped Matrix

namespace Representation

/-! ### Trigonalizable representations and structural functoriality -/

section Basic

variable {K G H V W : Type*} [CommRing K] [Monoid G] [Monoid H]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- A `K`-linear representation `ρ` of a monoid `G` on a `K`-module `V` is *trigonalizable* if
there exist `n : ℕ` and a `K`-basis `b` of `V` indexed by `Fin n` in which every operator `ρ g`
has an upper-triangular matrix. -/
def IsTrigonalizable (ρ : Representation K G V) : Prop :=
  ∃ (n : ℕ) (b : Module.Basis (Fin n) K V),
    ∀ g : G, (LinearMap.toMatrixAlgEquiv b (ρ g)).IsUpperTriangular

/-- Characterization of `Representation.IsTrigonalizable`: `ρ` is trigonalizable if and only if
some `Fin n`-indexed `K`-basis of `V` makes every operator `ρ g` upper triangular. -/
@[grind =]
theorem isTrigonalizable_iff (ρ : Representation K G V) :
    IsTrigonalizable ρ ↔
      ∃ (n : ℕ) (b : Module.Basis (Fin n) K V),
        ∀ g : G, (LinearMap.toMatrixAlgEquiv b (ρ g)).IsUpperTriangular := Iff.rfl

/-- The trivial representation of any monoid `G` on a finite free `K`-module `V` is
trigonalizable. -/
@[simp]
theorem isTrigonalizable_trivial [Module.Free K V] [Module.Finite K V] :
    IsTrigonalizable (Representation.trivial K G V) := by
  let ι := Module.Free.ChooseBasisIndex K V
  refine ⟨Fintype.card ι,
    (Module.Free.chooseBasis K V).reindex (Fintype.equivFin ι), fun g ↦ ?_⟩
  have h1 : Representation.trivial K G V g = 1 := rfl
  rw [h1, map_one]
  exact Matrix.blockTriangular_one

/-- Precomposing a trigonalizable representation `ρ` with any monoid homomorphism `f : H →* G`
preserves trigonalizability in the same basis. -/
theorem IsTrigonalizable.comp {ρ : Representation K G V} (hρ : IsTrigonalizable ρ) (f : H →* G) :
    IsTrigonalizable (ρ.comp f) := by
  rcases hρ with ⟨n, b, hb⟩
  exact ⟨n, b, fun h ↦ hb (f h)⟩

/-- Along a surjective monoid homomorphism `f : H →* G`, `ρ.comp f` is trigonalizable if and only
if `ρ` is trigonalizable. -/
theorem isTrigonalizable_comp_surjective_iff {ρ : Representation K G V} {f : H →* G}
    (hf : Function.Surjective f) :
    IsTrigonalizable (ρ.comp f) ↔ IsTrigonalizable ρ := by
  refine ⟨fun ⟨n, b, hb⟩ ↦ ⟨n, b, fun g ↦ ?_⟩, fun hρ ↦ hρ.comp f⟩
  obtain ⟨h, rfl⟩ := hf g
  exact hb h

private theorem Equiv.isTrigonalizable {ρ : Representation K G V} {σ : Representation K G W}
    (e : ρ.Equiv σ) (hρ : IsTrigonalizable ρ) : IsTrigonalizable σ := by
  rcases hρ with ⟨n, b, hb⟩
  refine ⟨n, b.map e.toLinearEquiv, fun g ↦ ?_⟩
  have hmat : LinearMap.toMatrixAlgEquiv (b.map e.toLinearEquiv) (σ g) =
      LinearMap.toMatrixAlgEquiv b (ρ g) := by
    ext i j
    simp only [LinearMap.toMatrixAlgEquiv_apply, Module.Basis.map_apply,
      Module.Basis.map_repr, LinearEquiv.trans_apply]
    have he := LinearMap.congr_fun (e.isIntertwining' g) (b j)
    change e.toLinearEquiv (ρ g (b j)) = σ g (e.toLinearEquiv (b j)) at he
    rw [← he, e.toLinearEquiv.symm_apply_apply]
  rw [hmat]
  exact hb g

/-- Trigonalizability is invariant under `K`-linear equivalence of representations. -/
theorem Equiv.isTrigonalizable_iff {ρ : Representation K G V} {σ : Representation K G W}
    (e : ρ.Equiv σ) : IsTrigonalizable ρ ↔ IsTrigonalizable σ :=
  ⟨e.isTrigonalizable, e.symm.isTrigonalizable⟩

/-- In a basis indexed by `Fin (n + 1)` in which `ρ` acts by upper-triangular matrices, the first
basis vector `b 0` is a joint eigenvector of `ρ` with eigenvalue given by the `(0, 0)` matrix
entry. -/
theorem apply_basis_zero_eq_smul_of_isUpperTriangular {n : ℕ} (ρ : Representation K G V)
    (b : Module.Basis (Fin (n + 1)) K V)
    (hb : ∀ g : G, (LinearMap.toMatrixAlgEquiv b (ρ g)).IsUpperTriangular) (g : G) :
    ρ g (b 0) = (LinearMap.toMatrixAlgEquiv b (ρ g) 0 0) • b 0 := by
  apply b.repr.injective
  ext i
  rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, smul_eq_mul]
  by_cases hi : i = 0
  · subst hi; simp [LinearMap.toMatrixAlgEquiv_apply]
  · have h0i : (0 : Fin (n + 1)) < i := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi)
    have hlow := hb g h0i
    rw [Finsupp.single_eq_of_ne hi, mul_zero]
    simpa [LinearMap.toMatrixAlgEquiv_apply] using hlow

end Basic

section FieldUnipotent

variable {K G V : Type*} [Field K] [Monoid G] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Every finite-dimensional monoid representation over a field `K` in which each `ρ g - 1` is
nilpotent is trigonalizable, via Kolchin's simultaneous upper-unitriangularization theorem. -/
theorem isTrigonalizable_of_forall_isNilpotent_sub_one {ρ : Representation K G V}
    (hunip : ∀ g : G, IsNilpotent (ρ g - 1)) : IsTrigonalizable ρ := by
  obtain ⟨n, b, hb⟩ := ρ.exists_basis_isUpperUnitriangular_of_isUnipotent hunip
  exact ⟨n, b, fun g ↦ (hb g).isUpperTriangular⟩

end FieldUnipotent

/-! ### Diagonal characters, commutator unipotency, and faithful solvability -/

section CommRingGroup

variable {K G V : Type*} [CommRing K] [Group G] [AddCommGroup V] [Module K V] {n : ℕ}

/-- Given a `K`-basis `b : Module.Basis (Fin n) K V` in which a group representation `ρ` is upper
triangular, the `i`-th diagonal entry `g ↦ M_b(ρ g)_{i, i}` defines a multiplicative character
`G →* Kˣ`. -/
noncomputable def trigonalDiagChar (ρ : Representation K G V) (b : Module.Basis (Fin n) K V)
    (hb : ∀ g : G, (LinearMap.toMatrixAlgEquiv b (ρ g)).IsUpperTriangular) (i : Fin n) :
    G →* Kˣ :=
  MonoidHom.toHomUnits
    { toFun := fun g ↦ LinearMap.toMatrixAlgEquiv b (ρ g) i i
      map_one' := by simp
      map_mul' := fun g h ↦ by
        rw [map_mul, map_mul, Matrix.mul_apply_diag_of_isUpperTriangular (hb g) (hb h) i] }

/-- Definitional formula for the `i`-th diagonal character `trigonalDiagChar ρ b hb i`. -/
theorem trigonalDiagChar_def (ρ : Representation K G V) (b : Module.Basis (Fin n) K V)
    (hb : ∀ g : G, (LinearMap.toMatrixAlgEquiv b (ρ g)).IsUpperTriangular) (i : Fin n) :
    trigonalDiagChar ρ b hb i =
      MonoidHom.toHomUnits
        { toFun := fun g ↦ LinearMap.toMatrixAlgEquiv b (ρ g) i i
          map_one' := by simp
          map_mul' := fun g h ↦ by
            rw [map_mul, map_mul,
              Matrix.mul_apply_diag_of_isUpperTriangular (hb g) (hb h) i] } := rfl

/-- The underlying scalar value of `trigonalDiagChar ρ b hb i g` in `K` is the `(i, i)` entry of
the matrix of `ρ g` in the upper-triangular basis `b`. -/
@[simp, grind =]
theorem coe_trigonalDiagChar_apply (ρ : Representation K G V) (b : Module.Basis (Fin n) K V)
    (hb : ∀ g : G, (LinearMap.toMatrixAlgEquiv b (ρ g)).IsUpperTriangular)
    (i : Fin n) (g : G) :
    (trigonalDiagChar ρ b hb i g : K) = LinearMap.toMatrixAlgEquiv b (ρ g) i i := rfl

/-- The assembled diagonal character homomorphism `Δ_{ρ, b} : G →* (Fin n → Kˣ)` sending `g` to
its tuple of diagonal entries in the upper-triangular basis `b`. -/
noncomputable def trigonalDiagHom (ρ : Representation K G V) (b : Module.Basis (Fin n) K V)
    (hb : ∀ g : G, (LinearMap.toMatrixAlgEquiv b (ρ g)).IsUpperTriangular) :
    G →* (Fin n → Kˣ) :=
  MonoidHom.pi fun i ↦ trigonalDiagChar ρ b hb i

/-- Definitional formula for the diagonal character homomorphism `trigonalDiagHom ρ b hb`. -/
theorem trigonalDiagHom_def (ρ : Representation K G V) (b : Module.Basis (Fin n) K V)
    (hb : ∀ g : G, (LinearMap.toMatrixAlgEquiv b (ρ g)).IsUpperTriangular) :
    trigonalDiagHom ρ b hb = MonoidHom.pi fun i ↦ trigonalDiagChar ρ b hb i := rfl

/-- Evaluation of `trigonalDiagHom ρ b hb g` at coordinate `i : Fin n`. -/
@[simp, grind =]
theorem trigonalDiagHom_apply (ρ : Representation K G V) (b : Module.Basis (Fin n) K V)
    (hb : ∀ g : G, (LinearMap.toMatrixAlgEquiv b (ρ g)).IsUpperTriangular)
    (g : G) (i : Fin n) :
    trigonalDiagHom ρ b hb g i = trigonalDiagChar ρ b hb i g := rfl

/-- In an upper-triangular basis `b`, the matrix of `ρ g` is upper unitriangular if and only if `g`
lies in the kernel of the diagonal homomorphism `trigonalDiagHom ρ b hb`. -/
theorem isUpperUnitriangular_iff_mem_ker_trigonalDiagHom (ρ : Representation K G V)
    (b : Module.Basis (Fin n) K V)
    (hb : ∀ g : G, (LinearMap.toMatrixAlgEquiv b (ρ g)).IsUpperTriangular) (g : G) :
    (LinearMap.toMatrixAlgEquiv b (ρ g)).IsUpperUnitriangular ↔
      g ∈ (trigonalDiagHom ρ b hb).ker := by
  rw [Matrix.isUpperUnitriangular_def, MonoidHom.mem_ker, funext_iff]
  refine ⟨fun ⟨_, hdiag⟩ i ↦ Units.ext (by simp [hdiag i]), fun h ↦ ⟨hb g, fun i ↦ ?_⟩⟩
  simpa using congrArg (Units.val : Kˣ → K) (h i)

/-- Every element `g ∈ (trigonalDiagHom ρ b hb).ker` satisfies `(ρ g - 1) ^ n = 0`. -/
theorem sub_one_pow_eq_zero_of_mem_ker_trigonalDiagHom (ρ : Representation K G V)
    (b : Module.Basis (Fin n) K V)
    (hb : ∀ g : G, (LinearMap.toMatrixAlgEquiv b (ρ g)).IsUpperTriangular)
    {g : G} (hg : g ∈ (trigonalDiagHom ρ b hb).ker) :
    (ρ g - 1) ^ n = 0 := by
  have hu := (isUpperUnitriangular_iff_mem_ker_trigonalDiagHom ρ b hb g).mpr hg
  apply (LinearMap.toMatrixAlgEquiv b).injective
  rw [map_pow, map_sub, map_one, map_zero]
  simpa [Fintype.card_fin] using
    Matrix.pow_card_eq_zero_of_isUpperTriangular_of_diag_eq_zero
      hu.isUpperTriangular_sub_one hu.sub_one_apply_diag

/-- Every element `g ∈ (trigonalDiagHom ρ b hb).ker` acts unipotently on `V`. -/
theorem isNilpotent_sub_one_of_mem_ker_trigonalDiagHom (ρ : Representation K G V)
    (b : Module.Basis (Fin n) K V)
    (hb : ∀ g : G, (LinearMap.toMatrixAlgEquiv b (ρ g)).IsUpperTriangular)
    {g : G} (hg : g ∈ (trigonalDiagHom ρ b hb).ker) :
    IsNilpotent (ρ g - 1) :=
  ⟨n, sub_one_pow_eq_zero_of_mem_ker_trigonalDiagHom ρ b hb hg⟩

/-- Because `Fin n → Kˣ` is commutative, the commutator subgroup `_root_.commutator G` is contained
in the kernel of `trigonalDiagHom ρ b hb`. -/
theorem commutator_le_ker_trigonalDiagHom (ρ : Representation K G V)
    (b : Module.Basis (Fin n) K V)
    (hb : ∀ g : G, (LinearMap.toMatrixAlgEquiv b (ρ g)).IsUpperTriangular) :
    _root_.commutator G ≤ (trigonalDiagHom ρ b hb).ker :=
  Group.Abelianization.commutator_le_ker (trigonalDiagHom ρ b hb)

/-- In an upper-triangular basis indexed by `Fin n`, every element of the commutator subgroup
`_root_.commutator G` satisfies the uniform unipotency bound `(ρ c - 1) ^ n = 0`. -/
theorem sub_one_pow_commutator_eq_zero_of_isUpperTriangular (ρ : Representation K G V)
    (b : Module.Basis (Fin n) K V)
    (hb : ∀ g : G, (LinearMap.toMatrixAlgEquiv b (ρ g)).IsUpperTriangular)
    (c : _root_.commutator G) :
    (ρ c - 1) ^ n = 0 :=
  sub_one_pow_eq_zero_of_mem_ker_trigonalDiagHom ρ b hb
    (commutator_le_ker_trigonalDiagHom ρ b hb c.2)

/-- Over any commutative ring `K`, the restriction of a trigonalizable group representation `ρ` to
the commutator subgroup `_root_.commutator G` acts unipotently on `V`. -/
theorem IsTrigonalizable.isNilpotent_sub_one_commutator {ρ : Representation K G V}
    (hρ : IsTrigonalizable ρ) (c : _root_.commutator G) :
    IsNilpotent (ρ c - 1) := by
  rcases hρ with ⟨n, b, hb⟩
  exact ⟨n, sub_one_pow_commutator_eq_zero_of_isUpperTriangular ρ b hb c⟩

/-- Restricting a group representation with upper-triangular basis `b` to the diagonal kernel
`(trigonalDiagHom ρ b hb).ker` yields a group homomorphism into the upper-unitriangular matrix
group `TauCeti.upperUnitriangularGroup (Fin n) K`. -/
noncomputable def kerTrigonalDiagToUpperUnitriangular (ρ : Representation K G V)
    (b : Module.Basis (Fin n) K V)
    (hb : ∀ g : G, (LinearMap.toMatrixAlgEquiv b (ρ g)).IsUpperTriangular) :
    (trigonalDiagHom ρ b hb).ker →* TauCeti.upperUnitriangularGroup (Fin n) K :=
  (((Units.map (LinearMap.toMatrixAlgEquiv b).toMonoidHom).comp
      ρ.asGroupHom).domRestrict (trigonalDiagHom ρ b hb).ker).codRestrict
    (TauCeti.upperUnitriangularGroup (Fin n) K) fun g ↦ by
      rw [TauCeti.UpperUnitriangularGroup.mem_iff, MonoidHom.domRestrict_apply,
        MonoidHom.comp_apply, Units.coe_map]
      change (LinearMap.toMatrixAlgEquiv b ↑(ρ.asGroupHom g.1)).IsUpperUnitriangular
      rw [Representation.asGroupHom_apply]
      exact (isUpperUnitriangular_iff_mem_ker_trigonalDiagHom ρ b hb g.1).mpr g.2

/-- The underlying matrix in `Matrix (Fin n) (Fin n) K` of
`kerTrigonalDiagToUpperUnitriangular ρ b hb g` is the matrix of `ρ g.1` in the basis `b`. -/
@[simp, grind =]
theorem coe_kerTrigonalDiagToUpperUnitriangular_apply (ρ : Representation K G V)
    (b : Module.Basis (Fin n) K V)
    (hb : ∀ g : G, (LinearMap.toMatrixAlgEquiv b (ρ g)).IsUpperTriangular)
    (g : (trigonalDiagHom ρ b hb).ker) :
    ((kerTrigonalDiagToUpperUnitriangular ρ b hb g :
        Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      LinearMap.toMatrixAlgEquiv b (ρ g.1) := by
  change (LinearMap.toMatrixAlgEquiv b) ↑(ρ.asGroupHom g.1) =
    LinearMap.toMatrixAlgEquiv b (ρ g.1)
  rw [Representation.asGroupHom_apply]

/-- When `ρ` is faithful (`Function.Injective ρ.asGroupHom`), the homomorphism
`kerTrigonalDiagToUpperUnitriangular ρ b hb` into `U_n(K)` is injective. -/
theorem kerTrigonalDiagToUpperUnitriangular_injective_of_injective
    {ρ : Representation K G V} (b : Module.Basis (Fin n) K V)
    (hb : ∀ g : G, (LinearMap.toMatrixAlgEquiv b (ρ g)).IsUpperTriangular)
    (hinj : Function.Injective ρ.asGroupHom) :
    Function.Injective (kerTrigonalDiagToUpperUnitriangular ρ b hb) := by
  intro g₁ g₂ h
  refine Subtype.ext <| hinj <| Units.ext ?_
  rw [Representation.asGroupHom_apply, Representation.asGroupHom_apply]
  exact (LinearMap.toMatrixAlgEquiv b).injective <| by
    simpa using congrArg (fun x : TauCeti.upperUnitriangularGroup (Fin n) K ↦
      ((x : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K)) h

/-- For a faithful representation `ρ` with upper-triangular basis `b : Module.Basis (Fin n) K V`,
the kernel `(trigonalDiagHom ρ b hb).ker` is a nilpotent group. -/
theorem isNilpotent_ker_trigonalDiagHom_of_injective
    {ρ : Representation K G V} (b : Module.Basis (Fin n) K V)
    (hb : ∀ g : G, (LinearMap.toMatrixAlgEquiv b (ρ g)).IsUpperTriangular)
    (hinj : Function.Injective ρ.asGroupHom) :
    Group.IsNilpotent (trigonalDiagHom ρ b hb).ker := by
  let f := kerTrigonalDiagToUpperUnitriangular ρ b hb
  have hf := kerTrigonalDiagToUpperUnitriangular_injective_of_injective b hb hinj
  have : Group.IsNilpotent f.range := inferInstance
  exact Group.nilpotent_of_mulEquiv (MonoidHom.ofInjective hf).symm

/-- For a faithful representation `ρ` with upper-triangular basis `b : Module.Basis (Fin n) K V`,
the nilpotency class of `(trigonalDiagHom ρ b hb).ker` is at most `n - 1`. -/
theorem nilpotencyClass_ker_trigonalDiagHom_le_of_injective
    {ρ : Representation K G V} (b : Module.Basis (Fin n) K V)
    (hb : ∀ g : G, (LinearMap.toMatrixAlgEquiv b (ρ g)).IsUpperTriangular)
    (hinj : Function.Injective ρ.asGroupHom) :
    Group.nilpotencyClass (trigonalDiagHom ρ b hb).ker ≤ n - 1 := by
  let f := kerTrigonalDiagToUpperUnitriangular ρ b hb
  have hf := kerTrigonalDiagToUpperUnitriangular_injective_of_injective b hb hinj
  have : Group.IsNilpotent (trigonalDiagHom ρ b hb).ker :=
    isNilpotent_ker_trigonalDiagHom_of_injective b hb hinj
  have : Group.IsNilpotent f.range := inferInstance
  calc
    Group.nilpotencyClass (trigonalDiagHom ρ b hb).ker ≤ Group.nilpotencyClass f.range :=
      Group.nilpotencyClass_le_of_surjective (MonoidHom.ofInjective hf).symm.toMonoidHom
        (MonoidHom.ofInjective hf).symm.surjective
    _ ≤ Group.nilpotencyClass (TauCeti.upperUnitriangularGroup (Fin n) K) :=
      Subgroup.nilpotencyClass_le f.range
    _ ≤ Fintype.card (Fin n) - 1 := TauCeti.UpperUnitriangularGroup.nilpotencyClass_le
    _ = n - 1 := by rw [Fintype.card_fin]

/-- Over any commutative ring `K`, if `G` admits a faithful trigonalizable representation, then the
commutator subgroup `_root_.commutator G` is nilpotent. -/
theorem isNilpotent_commutator_of_injective_of_isTrigonalizable
    {ρ : Representation K G V} (hinj : Function.Injective ρ.asGroupHom)
    (hρ : IsTrigonalizable ρ) :
    Group.IsNilpotent (_root_.commutator G) := by
  rcases hρ with ⟨n, b, hb⟩
  have : Group.IsNilpotent (trigonalDiagHom ρ b hb).ker :=
    isNilpotent_ker_trigonalDiagHom_of_injective b hb hinj
  exact Group.nilpotent_of_mulEquiv
    (Subgroup.subgroupOfEquivOfLe (commutator_le_ker_trigonalDiagHom ρ b hb))

/-- Over any commutative ring `K`, if `ρ` is a faithful representation of `G` with an
upper-triangular basis indexed by `Fin n`, then `_root_.commutator G` has nilpotency class at most
`n - 1` (equal to `0` when `n ≤ 1`). -/
theorem nilpotencyClass_commutator_le_of_injective
    {ρ : Representation K G V} (b : Module.Basis (Fin n) K V)
    (hb : ∀ g : G, (LinearMap.toMatrixAlgEquiv b (ρ g)).IsUpperTriangular)
    (hinj : Function.Injective ρ.asGroupHom) :
    Group.nilpotencyClass (_root_.commutator G) ≤ n - 1 := by
  have : Group.IsNilpotent (trigonalDiagHom ρ b hb).ker :=
    isNilpotent_ker_trigonalDiagHom_of_injective b hb hinj
  let H := (_root_.commutator G).subgroupOf (trigonalDiagHom ρ b hb).ker
  let e : H ≃* _root_.commutator G :=
    Subgroup.subgroupOfEquivOfLe (commutator_le_ker_trigonalDiagHom ρ b hb)
  calc
    Group.nilpotencyClass (_root_.commutator G) ≤ Group.nilpotencyClass H :=
      Group.nilpotencyClass_le_of_surjective e.toMonoidHom e.surjective
    _ ≤ Group.nilpotencyClass (trigonalDiagHom ρ b hb).ker := Subgroup.nilpotencyClass_le H
    _ ≤ n - 1 := nilpotencyClass_ker_trigonalDiagHom_le_of_injective b hb hinj

/-- Over a nontrivial commutative ring `K`, if `ρ` is a faithful trigonalizable representation of
`G` on `V`, then `_root_.commutator G` has nilpotency class at most `Module.finrank K V - 1`. -/
theorem nilpotencyClass_commutator_le_finrank_of_injective_of_isTrigonalizable
    [Nontrivial K] {ρ : Representation K G V} (hinj : Function.Injective ρ.asGroupHom)
    (hρ : IsTrigonalizable ρ) :
    Group.nilpotencyClass (_root_.commutator G) ≤ Module.finrank K V - 1 := by
  rcases hρ with ⟨n, b, hb⟩
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  exact nilpotencyClass_commutator_le_of_injective b hb hinj

/-- Over any commutative ring `K`, a group admitting a faithful trigonalizable representation is
solvable. -/
theorem isSolvable_of_injective_of_isTrigonalizable
    {ρ : Representation K G V} (hinj : Function.Injective ρ.asGroupHom)
    (hρ : IsTrigonalizable ρ) :
    Group.IsSolvable G := by
  have : Group.IsNilpotent (_root_.commutator G) :=
    isNilpotent_commutator_of_injective_of_isTrigonalizable hinj hρ
  exact Group.isSolvable_commutator_iff.mp inferInstance

/-- Variant of `isSolvable_of_injective_of_isTrigonalizable` phrased via `MonoidHom.ker ρ = ⊥`. -/
theorem isSolvable_of_ker_eq_bot_of_isTrigonalizable
    {ρ : Representation K G V} (hker : MonoidHom.ker ρ = ⊥)
    (hρ : IsTrigonalizable ρ) :
    Group.IsSolvable G :=
  isSolvable_of_injective_of_isTrigonalizable
    (fun _ _ h ↦ (MonoidHom.ker_eq_bot_iff ρ).mp hker (congrArg Units.val h)) hρ

end CommRingGroup

/-! ### Two-way derived-subgroup criterion over algebraically closed fields -/

section AlgClosed

variable {K G V : Type*} [Field K] [IsAlgClosed K] [Group G]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Over an algebraically closed field `K`, if a subgroup `N ≤ G` contains `_root_.commutator G`
and acts unipotently on a finite-dimensional `K`-vector space `V`, then `ρ` is trigonalizable. -/
theorem isTrigonalizable_of_commutator_le_of_isUnipotent {ρ : Representation K G V}
    (N : Subgroup G) (hcomm : _root_.commutator G ≤ N)
    (hunip : ∀ n : N, IsNilpotent (ρ n - 1)) :
    IsTrigonalizable ρ := by
  generalize hdim : Module.finrank K V = d
  induction d using Nat.strong_induction_on generalizing V with
  | ind d ih =>
    rcases subsingleton_or_nontrivial V with _ | _
    · exact ⟨0, Module.finBasisOfFinrankEq K V Module.finrank_zero_of_subsingleton,
        fun _ i ↦ i.elim0⟩
    · obtain ⟨χ, v, hv, heigen⟩ :=
        exists_unitHom_jointEigenvector_of_commutator_le_of_isUnipotent ρ N hcomm hunip
      let p : Submodule K V := K ∙ v
      have hact (g : G) (x : V) (hx : x ∈ p) : ρ g x = (χ g : K) • x := by
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
        rw [map_smul, heigen g, smul_comm]
      have hp (g : G) : p ≤ p.comap (ρ g) := fun x hx ↦
        Submodule.mem_comap.mpr (hact g x hx ▸ p.smul_mem (χ g : K) hx)
      have hpdim : Module.finrank K p = 1 := finrank_span_singleton hv
      have hqdim : Module.finrank K (V ⧸ p) < d := by
        have := p.finrank_quotient_add_finrank; omega
      obtain ⟨m, bq, hbq⟩ := ih (Module.finrank K (V ⧸ p)) hqdim (ρ := ρ.quotient p hp)
        (fun n ↦ ρ.isNilpotent_quotient_sub_one p hp (hunip n)) rfl
      let bp : Module.Basis (Fin 1) K p := Module.finBasisOfFinrankEq K p hpdim
      refine ⟨1 + m, TauCeti.extensionBasis p bp bq, fun g ↦ ?_⟩
      refine TauCeti.toMatrixAlgEquiv_extensionBasis_isUpperTriangular p bp bq (hp g) ?_ ?_
      · intro i j hji; fin_cases i; fin_cases j; omega
      · simpa only [Representation.quotient_apply] using hbq g

/-- **Derived-subgroup criterion for trigonalizability**: over an algebraically closed field `K`,
a finite-dimensional group representation `ρ` is trigonalizable if and only if every element of the
commutator subgroup `_root_.commutator G` acts unipotently. -/
theorem isTrigonalizable_iff_commutator_isUnipotent (ρ : Representation K G V) :
    IsTrigonalizable ρ ↔ ∀ c : _root_.commutator G, IsNilpotent (ρ c - 1) :=
  ⟨fun hρ ↦ hρ.isNilpotent_sub_one_commutator,
   fun hc ↦ isTrigonalizable_of_commutator_le_of_isUnipotent (_root_.commutator G) le_rfl hc⟩

/-- Three-way equivalence for finite-dimensional group representations over an algebraically closed
field `K`:
1. `ρ` is trigonalizable;
2. some subgroup `N ≤ G` containing `_root_.commutator G` acts unipotently;
3. the commutator subgroup `_root_.commutator G` acts unipotently. -/
theorem isTrigonalizable_tfae (ρ : Representation K G V) :
    [IsTrigonalizable ρ,
     ∃ N : Subgroup G, _root_.commutator G ≤ N ∧ ∀ n : N, IsNilpotent (ρ n - 1),
     ∀ c : _root_.commutator G, IsNilpotent (ρ c - 1)].TFAE := by
  tfae_have 1 → 3 := fun hρ ↦ hρ.isNilpotent_sub_one_commutator
  tfae_have 3 → 2 := fun hc ↦ ⟨_root_.commutator G, le_rfl, hc⟩
  tfae_have 2 → 1 := fun ⟨N, hcomm, hunip⟩ ↦
    isTrigonalizable_of_commutator_le_of_isUnipotent N hcomm hunip
  tfae_finish

/-- Over an algebraically closed field `K`, every finite-dimensional representation of a
commutative group `G` is trigonalizable. -/
theorem isTrigonalizable_of_isMulCommutative [IsMulCommutative G]
    (ρ : Representation K G V) : IsTrigonalizable ρ := by
  rw [isTrigonalizable_iff_commutator_isUnipotent]
  rintro ⟨c, hc⟩
  rw [commutator_eq_bot (G := G), Subgroup.mem_bot] at hc; subst hc; simp

end AlgClosed

/-! ### Sharpness and separation witnesses -/

section Witnesses

/-- The 1-dimensional sign representation of `Multiplicative (ZMod 2)` on `ℚ`, sending the
generator `Multiplicative.ofAdd 1` to `-1`. -/
def zmodTwoSignRat : Representation ℚ (Multiplicative (ZMod 2)) ℚ where
  toFun g := (-1 : Module.End ℚ ℚ) ^ (Multiplicative.toAdd g).val
  map_one' := rfl
  map_mul' g h := by
    change (-1 : Module.End ℚ ℚ) ^ (Multiplicative.toAdd g + Multiplicative.toAdd h).val =
      (-1 : Module.End ℚ ℚ) ^ (Multiplicative.toAdd g).val *
        (-1 : Module.End ℚ ℚ) ^ (Multiplicative.toAdd h).val
    rw [ZMod.val_add, ← pow_eq_pow_mod _ (by ext; simp [sq] : (-1 : Module.End ℚ ℚ) ^ 2 = 1),
      pow_add]

/-- Definitional formula for the rational sign representation `zmodTwoSignRat` at `g`. -/
theorem zmodTwoSignRat_def (g : Multiplicative (ZMod 2)) :
    zmodTwoSignRat g = (-1 : Module.End ℚ ℚ) ^ (Multiplicative.toAdd g).val := rfl

/-- The generator `Multiplicative.ofAdd 1` acts as negation on `ℚ` under `zmodTwoSignRat`. -/
@[simp, grind =]
theorem zmodTwoSignRat_ofAdd_one_apply (x : ℚ) :
    zmodTwoSignRat (Multiplicative.ofAdd 1) x = -x := by
  change ((-1 : Module.End ℚ ℚ) ^ (1 : ℕ)) x = -x
  simp

/-- The rational sign representation `zmodTwoSignRat` of `Multiplicative (ZMod 2)` is
trigonalizable (`1 × 1` matrices are vacuously upper triangular). -/
theorem isTrigonalizable_zmodTwoSignRat : IsTrigonalizable zmodTwoSignRat := by
  refine ⟨1, Module.Basis.singleton (Fin 1) ℚ, fun _ i j hji ↦ ?_⟩
  fin_cases i; fin_cases j; omega

/-- The rational sign representation `zmodTwoSignRat` is not unipotent because the generator acts
with `(-1 - 1)^k = (-2)^k ≠ 0` in characteristic zero. -/
theorem not_forall_isNilpotent_sub_one_zmodTwoSignRat :
    ¬ ∀ g : Multiplicative (ZMod 2), IsNilpotent (zmodTwoSignRat g - 1) := by
  intro h
  obtain ⟨m, hm⟩ := h (Multiplicative.ofAdd 1)
  have hpow : ∀ k : ℕ,
      ((zmodTwoSignRat (Multiplicative.ofAdd 1) - 1) ^ k) (1 : ℚ) = (-2 : ℚ) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, pow_succ']
      change zmodTwoSignRat (Multiplicative.ofAdd 1) ((-2 : ℚ) ^ k) - (-2 : ℚ) ^ k =
        -2 * (-2 : ℚ) ^ k
      rw [zmodTwoSignRat_ofAdd_one_apply]; ring
  have h0 : (-2 : ℚ) ^ m = 0 := by rw [← hpow m, hm, LinearMap.zero_apply]
  exact pow_ne_zero m (by norm_num : (-2 : ℚ) ≠ 0) h0

/-- The quarter-turn `ℚ`-linear endomorphism `(x, y) ↦ (-y, x)` on `ℚ × ℚ`. -/
def quarterTurnEnd : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) where
  toFun p := (-p.2, p.1)
  map_add' p q := Prod.ext (neg_add p.2 q.2) rfl
  map_smul' c p := Prod.ext (smul_neg c p.2).symm rfl

/-- Action of the quarter-turn endomorphism `quarterTurnEnd` on a pair `p : ℚ × ℚ`. -/
@[simp, grind =]
theorem quarterTurnEnd_apply (p : ℚ × ℚ) : quarterTurnEnd p = (-p.2, p.1) := rfl

private theorem quarterTurnEnd_pow_four : quarterTurnEnd ^ 4 = 1 := by ext <;> simp [pow_succ]

/-- The 2-dimensional quarter-turn representation of `Multiplicative (ZMod 4)` on `ℚ × ℚ` sending
the generator `Multiplicative.ofAdd 1` to `(x, y) ↦ (-y, x)`. -/
def zmodFourQuarterTurn : Representation ℚ (Multiplicative (ZMod 4)) (ℚ × ℚ) where
  toFun g := quarterTurnEnd ^ (Multiplicative.toAdd g).val
  map_one' := rfl
  map_mul' g h := by
    change quarterTurnEnd ^ (Multiplicative.toAdd g + Multiplicative.toAdd h).val =
      quarterTurnEnd ^ (Multiplicative.toAdd g).val *
        quarterTurnEnd ^ (Multiplicative.toAdd h).val
    rw [ZMod.val_add, ← pow_eq_pow_mod _ quarterTurnEnd_pow_four, pow_add]

/-- Definitional formula for the quarter-turn representation `zmodFourQuarterTurn` at `g`. -/
theorem zmodFourQuarterTurn_def (g : Multiplicative (ZMod 4)) :
    zmodFourQuarterTurn g = quarterTurnEnd ^ (Multiplicative.toAdd g).val := rfl

/-- The generator `Multiplicative.ofAdd 1` acts as `(x, y) ↦ (-y, x)` under
`zmodFourQuarterTurn`. -/
@[simp, grind =]
theorem zmodFourQuarterTurn_ofAdd_one_apply (p : ℚ × ℚ) :
    zmodFourQuarterTurn (Multiplicative.ofAdd 1) p = (-p.2, p.1) := by
  change (quarterTurnEnd ^ (1 : ℕ)) p = (-p.2, p.1)
  rw [pow_one, quarterTurnEnd_apply]

/-- Every element of `_root_.commutator (Multiplicative (ZMod 4))` acts unipotently under
`zmodFourQuarterTurn`. -/
theorem forall_commutator_isNilpotent_zmodFourQuarterTurn :
    ∀ c : _root_.commutator (Multiplicative (ZMod 4)),
      IsNilpotent (zmodFourQuarterTurn c - 1) := by
  rintro ⟨c, hc⟩
  rw [commutator_eq_bot (G := Multiplicative (ZMod 4)), Subgroup.mem_bot] at hc
  subst hc; simp

/-- The quarter-turn representation `zmodFourQuarterTurn` is not trigonalizable over `ℚ`, showing
that `[IsAlgClosed K]` in `isTrigonalizable_iff_commutator_isUnipotent` cannot be omitted. -/
theorem not_isTrigonalizable_zmodFourQuarterTurn : ¬ IsTrigonalizable zmodFourQuarterTurn := by
  rintro ⟨n, b, hb⟩
  have hn : n = 2 := by
    have hcard := Module.finrank_eq_card_basis b
    simpa [Module.finrank_prod, Module.finrank_self, Fintype.card_fin] using hcard.symm
  subst hn
  let g1 : Multiplicative (ZMod 4) := Multiplicative.ofAdd 1
  let v : ℚ × ℚ := b 0
  have heigen := apply_basis_zero_eq_smul_of_isUpperTriangular zmodFourQuarterTurn b hb g1
  set c : ℚ := LinearMap.toMatrixAlgEquiv b (zmodFourQuarterTurn g1) 0 0
  have h1 : -v.2 = c * v.1 := by simpa [g1, v] using congrArg Prod.fst heigen
  have h2 : v.1 = c * v.2 := by simpa [g1, v] using congrArg Prod.snd heigen
  have hv2 : (1 + c ^ 2) * v.2 = 0 := by linear_combination -h1 - c * h2
  have hv2_zero : v.2 = 0 := (mul_eq_zero.mp hv2).resolve_left (by positivity)
  have hv1_zero : v.1 = 0 := by rw [h2, hv2_zero, mul_zero]
  exact b.ne_zero 0 (Prod.ext hv1_zero hv2_zero)

/-- The standard defining `K`-linear representation of `Matrix.GeneralLinearGroup n K` on `n → K`
acting by matrix-vector multiplication. -/
def standardGL (n K : Type*) [Fintype n] [DecidableEq n] [CommRing K] :
    Representation K (Matrix.GeneralLinearGroup n K) (n → K) :=
  (MonoidHom.ofClass (Matrix.toLinAlgEquiv' (R := K) (n := n))).comp
    (Units.coeHom (Matrix n n K))

/-- Definitional formula for the standard representation `standardGL n K`. -/
theorem standardGL_def (n K : Type*) [Fintype n] [DecidableEq n] [CommRing K] :
    standardGL n K =
      (MonoidHom.ofClass (Matrix.toLinAlgEquiv' (R := K) (n := n))).comp
        (Units.coeHom (Matrix n n K)) := rfl

/-- Each element `g : Matrix.GeneralLinearGroup n K` acts under `standardGL n K` as
`Matrix.mulVecLin (g : Matrix n n K)`. -/
@[simp, grind =]
theorem standardGL_apply (n K : Type*) [Fintype n] [DecidableEq n] [CommRing K]
    (g : Matrix.GeneralLinearGroup n K) :
    standardGL n K g = Matrix.mulVecLin (g : Matrix n n K) := rfl

/-- Action of `standardGL n K g` on a vector `v : n → K` by matrix-vector multiplication. -/
@[simp, grind =]
theorem standardGL_apply_apply (n K : Type*) [Fintype n] [DecidableEq n] [CommRing K]
    (g : Matrix.GeneralLinearGroup n K) (v : n → K) :
    standardGL n K g v = (g : Matrix n n K) *ᵥ v := rfl

/-- Over any field `K` (including algebraically closed fields), the standard representation of
`Matrix.GeneralLinearGroup (Fin 2) K` on `Fin 2 → K` is not trigonalizable because no nonzero
vector is a common eigenvector of both upper and lower elementary transvections. -/
theorem not_isTrigonalizable_standardGL_fin_two {K : Type*} [Field K] :
    ¬ IsTrigonalizable (standardGL (Fin 2) K) := by
  rintro ⟨m, b, hb⟩
  have hm : m = 2 := by
    have hcard := Module.finrank_eq_card_basis b
    simpa [Module.finrank_fin_fun, Fintype.card_fin] using hcard.symm
  subst hm
  let v : Fin 2 → K := b 0
  let u01 : Matrix.GeneralLinearGroup (Fin 2) K :=
    TauCeti.transvectionUnit (by decide : (0 : Fin 2) ≠ 1) (1 : K)
  let u10 : Matrix.GeneralLinearGroup (Fin 2) K :=
    TauCeti.transvectionUnit (by decide : (1 : Fin 2) ≠ 0) (1 : K)
  have hu01 := apply_basis_zero_eq_smul_of_isUpperTriangular (standardGL (Fin 2) K) b hb u01
  have hu10 := apply_basis_zero_eq_smul_of_isUpperTriangular (standardGL (Fin 2) K) b hb u10
  set c01 : K := LinearMap.toMatrixAlgEquiv b (standardGL (Fin 2) K u01) 0 0
  set c10 : K := LinearMap.toMatrixAlgEquiv b (standardGL (Fin 2) K u10) 0 0
  have h_u01_0 : v 0 + v 1 = c01 * v 0 := by
    simpa [v, u01, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transvection,
      Matrix.single_apply] using congrFun hu01 0
  have h_u01_1 : v 1 = c01 * v 1 := by
    simpa [v, u01, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transvection,
      Matrix.single_apply] using congrFun hu01 1
  have h_u10_1 : v 1 + v 0 = c10 * v 1 := by
    simpa [v, u10, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transvection,
      Matrix.single_apply] using congrFun hu10 1
  have hv1 : v 1 = 0 := by
    by_contra hv1_ne
    have hc01 : c01 = 1 := mul_right_cancel₀ hv1_ne (by linear_combination -h_u01_1)
    rw [hc01, one_mul] at h_u01_0
    exact hv1_ne (by linear_combination h_u01_0)
  have hv0_eq : v 0 = 0 := by rwa [hv1, zero_add, mul_zero] at h_u10_1
  exact b.ne_zero 0 (funext fun i ↦ by fin_cases i; exacts [hv0_eq, hv1])

/-- Nontrivial positive separation witness: there exist a nontrivial group `G`, a nontrivial
finite-dimensional `ℚ`-vector space `V`, and a representation `ρ : Representation ℚ G V` that is
trigonalizable yet not unipotent. -/
theorem exists_isTrigonalizable_and_not_unipotent_rat :
    ∃ (G V : Type) (_ : Group G) (_ : AddCommGroup V) (_ : Module ℚ V)
      (_ : Nontrivial G) (_ : Nontrivial V) (ρ : Representation ℚ G V),
      IsTrigonalizable ρ ∧ ¬ ∀ g : G, IsNilpotent (ρ g - 1) :=
  ⟨Multiplicative (ZMod 2), ℚ, inferInstance, inferInstance, inferInstance,
    @Multiplicative.instNontrivial _ (ZMod.nontrivial_iff.mpr (by decide)), inferInstance,
    zmodTwoSignRat, isTrigonalizable_zmodTwoSignRat, not_forall_isNilpotent_sub_one_zmodTwoSignRat⟩

/-- Nontrivial negative separation witness over a non-algebraically-closed field: there exist a
nontrivial group `G`, a nontrivial finite-dimensional `ℚ`-vector space `V`, and a representation
`ρ : Representation ℚ G V` whose commutator subgroup acts unipotently yet `ρ` is not
trigonalizable. -/
theorem exists_commutator_unipotent_and_not_isTrigonalizable_rat :
    ∃ (G V : Type) (_ : Group G) (_ : AddCommGroup V) (_ : Module ℚ V)
      (_ : Nontrivial G) (_ : Nontrivial V) (ρ : Representation ℚ G V),
      (∀ c : _root_.commutator G, IsNilpotent (ρ c - 1)) ∧ ¬ IsTrigonalizable ρ :=
  ⟨Multiplicative (ZMod 4), ℚ × ℚ, inferInstance, inferInstance, inferInstance,
    @Multiplicative.instNontrivial _ (ZMod.nontrivial_iff.mpr (by decide)), inferInstance,
    zmodFourQuarterTurn, forall_commutator_isNilpotent_zmodFourQuarterTurn,
    not_isTrigonalizable_zmodFourQuarterTurn⟩

/-- Nontrivial negative witness over any field `K` (including algebraically closed fields): there
exist a nontrivial group `G`, a nontrivial finite-dimensional `K`-vector space `V`, and a
representation `ρ : Representation K G V` that is not trigonalizable. -/
theorem exists_not_isTrigonalizable_of_field.{u} (K : Type u) [Field K] :
    ∃ (G V : Type u) (_ : Group G) (_ : AddCommGroup V) (_ : Module K V)
      (_ : FiniteDimensional K V) (_ : Nontrivial G) (_ : Nontrivial V)
      (ρ : Representation K G V), ¬ IsTrigonalizable ρ :=
  ⟨Matrix.GeneralLinearGroup (Fin 2) K, Fin 2 → K, inferInstance, inferInstance, inferInstance,
    inferInstance,
    (TauCeti.transvectionUnit_injective (A := K) (by decide : (0 : Fin 2) ≠ 1)).nontrivial,
    inferInstance, standardGL (Fin 2) K, not_isTrigonalizable_standardGL_fin_two⟩

end Witnesses

end Representation
