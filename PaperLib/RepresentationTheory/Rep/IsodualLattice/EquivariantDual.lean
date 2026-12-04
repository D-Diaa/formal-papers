module

public import TauCeti.Algebra.Module.ZLattice.Dual
public import TauCeti.LinearAlgebra.BilinearForm.Dual.Lattice
public import TauCeti.RepresentationTheory.InvariantForm
public import TauCeti.RepresentationTheory.RestrictScalars

/-!
# Equivariant Bilinear Duality of Representation Lattices

Given a group representation `ρ : Representation S G V` over a field `S` preserving a bilinear form
`B : LinearMap.BilinForm S V` and a commutative subring `R` acting compatibly through an `R`-algebra
structure on `S`, the bilinear dual `B.dualSubmodule L.toSubmodule` of any `G`-stable `R`-submodule
`L : Subrepresentation (ρ.restrictScalars R)` is again `G`-stable, and the canonical pairing
intertwines it with the contragredient `R`-representation `L.toRepresentation.dual`. When `B` is
nondegenerate and `L` is a full `R`-lattice over a fraction field `S`, this intertwining map is an
equivalence of `R`-representations and double duality holds on free full lattices.

Specializing to a real inner product space `E` and `R = ℤ` upgrades an `innerₗ E`-invariant real
representation to orthogonal operators `E ≃ₗᵢ[ℝ] E` and equips full `G`-invariant `ℤ`-lattices with
an involutive Euclidean dual `PaperLib.Subrepresentation.zLatticeDual hρ L` canonically isomorphic
as a `ℤ[G]`-representation to `L.toRepresentation.dual`.

## Main declarations

* `PaperLib.Subrepresentation.dualSubmodule`: the `G`-stable dual `R`-submodule of a `G`-stable
  `R`-submodule with respect to a `ρ`-invariant bilinear form `B`.
* `PaperLib.Subrepresentation.dualSubmodule_dualSubmodule_flip` and
  `PaperLib.Subrepresentation.dualSubmodule_dualSubmodule`: double duality for free full `G`-stable
  `R`-lattices.
* `PaperLib.Subrepresentation.dualSubmoduleToDualIntertwiningMap`: the canonical `G`-equivariant
  pairing from `dualSubmodule hB L` into the contragredient `L.toRepresentation.dual`.
* `PaperLib.Subrepresentation.dualSubmoduleEquivDual`: the canonical equivalence of
  `R`-representations between `dualSubmodule hB L` and `L.toRepresentation.dual` for a full
  `R`-lattice over a fraction field.
* `PaperLib.Representation.IsInvariantForm.linearIsometryEquiv`: each group element of an
  `innerₗ E`-invariant real representation packaged as a linear isometry equivalence `E ≃ₗᵢ[ℝ] E`.
* `PaperLib.ZLattice.dualSubmoduleEquivDual`: the canonical `ℤ`-linear equivalence between
  `BilinForm.dualSubmodule (innerₗ E) M` and `Module.Dual ℤ M` for a full `ℤ`-lattice `M` in a
  finite-dimensional real inner product space.
* `PaperLib.Subrepresentation.zLatticeDual` and
  `PaperLib.Subrepresentation.zLatticeDualEquivDual`: the Euclidean dual of a `G`-stable
  `ℤ`-submodule and its contragredient equivalence on full `ℤ`-lattices.
* `PaperLib.Subrepresentation.exists_zLatticeDual_eq_self` and
  `PaperLib.Subrepresentation.exists_zLatticeDual_ne_self`: non-vacuity and non-tautology witnesses
  for `PaperLib.Subrepresentation.zLatticeDual` under a nontrivial orthogonal group action.

## Source correspondence

* `\label{def:equivariant-dual-lattice}` — `PaperLib.Subrepresentation.dualSubmodule`,
  `PaperLib.Subrepresentation.zLatticeDual`
* `\label{thm:equivariant-dual-contragredient}` —
  `PaperLib.Subrepresentation.dualSubmoduleToDualIntertwiningMap`,
  `PaperLib.Subrepresentation.dualSubmoduleEquivDual`,
  `PaperLib.Subrepresentation.dualSubmodule_dualSubmodule_flip`,
  `PaperLib.Subrepresentation.dualSubmodule_dualSubmodule`
* `\label{cor:orthogonal-rep-euclidean-dual}` —
  `PaperLib.Representation.IsInvariantForm.linearIsometryEquiv`,
  `PaperLib.Subrepresentation.zLatticeDual_zLatticeDual`,
  `PaperLib.Subrepresentation.zLatticeDualEquivDual`,
  `PaperLib.Subrepresentation.exists_zLatticeDual_eq_self`,
  `PaperLib.Subrepresentation.exists_zLatticeDual_ne_self`
-/

public section

open Module Submodule
open LinearMap (BilinForm)
open scoped RealInnerProductSpace

namespace PaperLib.Subrepresentation

open _root_.Subrepresentation _root_.Representation _root_.ZLattice

section General

variable {R S G V : Type*} [CommRing R] [Field S] [Algebra R S] [Group G]
  [AddCommGroup V] [Module R V] [Module S V] [IsScalarTower R S V]
  {ρ : _root_.Representation S G V} {B : LinearMap.BilinForm S V}

/-- For a representation `ρ` over a field `S` preserving a bilinear form `B`, the bilinear dual
`B.dualSubmodule L.toSubmodule` of any `G`-stable `R`-submodule `L` is again `G`-stable. -/
@[expose] def dualSubmodule (hB : TauCeti.Representation.IsInvariantForm ρ B)
    (L : _root_.Subrepresentation (ρ.restrictScalars R)) :
    _root_.Subrepresentation (ρ.restrictScalars R) where
  toSubmodule := B.dualSubmodule L.toSubmodule
  apply_mem_toSubmodule g {x} hx y hy := by
    rw [_root_.Representation.restrictScalars_apply, hB.apply_left]
    exact hx (ρ g⁻¹ y) (by simpa using L.apply_mem_toSubmodule g⁻¹ hy)

/-- Explicit constructor description of `PaperLib.Subrepresentation.dualSubmodule`. -/
theorem dualSubmodule_def (hB : TauCeti.Representation.IsInvariantForm ρ B)
    (L : _root_.Subrepresentation (ρ.restrictScalars R)) :
    dualSubmodule hB L =
      ⟨B.dualSubmodule L.toSubmodule, (dualSubmodule hB L).apply_mem_toSubmodule⟩ :=
  (rfl)

/-- The underlying `R`-submodule of `dualSubmodule hB L` is `B.dualSubmodule L.toSubmodule`. -/
@[simp, grind =]
theorem toSubmodule_dualSubmodule (hB : TauCeti.Representation.IsInvariantForm ρ B)
    (L : _root_.Subrepresentation (ρ.restrictScalars R)) :
    (dualSubmodule hB L).toSubmodule = B.dualSubmodule L.toSubmodule :=
  (rfl)

/-- Membership criterion for `PaperLib.Subrepresentation.dualSubmodule`. -/
@[simp, grind =]
theorem mem_dualSubmodule {L : _root_.Subrepresentation (ρ.restrictScalars R)}
    (hB : TauCeti.Representation.IsInvariantForm ρ B) {x : V} :
    x ∈ dualSubmodule hB L ↔ ∀ y ∈ L, B x y ∈ (1 : Submodule R S) := by
  simp only [← mem_toSubmodule, toSubmodule_dualSubmodule, LinearMap.BilinForm.mem_dualSubmodule]

/-- Taking bilinear dual subrepresentations reverses inclusions. -/
theorem dualSubmodule_anti (hB : TauCeti.Representation.IsInvariantForm ρ B)
    {L₁ L₂ : _root_.Subrepresentation (ρ.restrictScalars R)} (h : L₁ ≤ L₂) :
    dualSubmodule hB L₂ ≤ dualSubmodule hB L₁ := by
  rw [← toSubmodule_le_toSubmodule, toSubmodule_dualSubmodule, toSubmodule_dualSubmodule]
  exact B.dualSubmodule_anti (toSubmodule_le_toSubmodule.mpr h)

/-- `L₁` lies in the `B.flip`-dual of `L₂` if and only if `L₂` lies in the `B`-dual of `L₁`. -/
theorem le_dualSubmodule_flip_iff (hB : TauCeti.Representation.IsInvariantForm ρ B)
    {L₁ L₂ : _root_.Subrepresentation (ρ.restrictScalars R)} :
    L₁ ≤ dualSubmodule hB.flip L₂ ↔ L₂ ≤ dualSubmodule hB L₁ := by
  rw [← toSubmodule_le_toSubmodule, ← toSubmodule_le_toSubmodule,
    toSubmodule_dualSubmodule, toSubmodule_dualSubmodule,
    LinearMap.BilinForm.le_flip_dualSubmodule]

end General

section DoubleDuality

variable {R S G V : Type*} [CommRing R] [Field S] [Algebra R S] [Group G]
  [AddCommGroup V] [Module R V] [Module S V] [IsScalarTower R S V]
  {ρ : _root_.Representation S G V} {B : LinearMap.BilinForm S V}

/-- Taking the `B.flip`-dual followed by the `B`-dual recovers any free full `G`-stable
`R`-lattice with respect to a nondegenerate `ρ`-invariant bilinear form `B`. -/
theorem dualSubmodule_dualSubmodule_flip (hB : TauCeti.Representation.IsInvariantForm ρ B)
    (hBnd : B.Nondegenerate) (L : _root_.Subrepresentation (ρ.restrictScalars R))
    [L.toSubmodule.IsFullLattice S] [Module.Free R L.toSubmodule] :
    dualSubmodule hB (dualSubmodule hB.flip L) = L := by
  apply toSubmodule_injective
  rw [toSubmodule_dualSubmodule, toSubmodule_dualSubmodule]
  exact B.dualSubmodule_dualSubmodule_flip hBnd L.toSubmodule

/-- Taking the `B`-dual twice recovers any free full `G`-stable `R`-lattice with respect to a
nondegenerate symmetric `ρ`-invariant bilinear form `B`. -/
theorem dualSubmodule_dualSubmodule (hB : TauCeti.Representation.IsInvariantForm ρ B)
    (hBnd : B.Nondegenerate) (hBsymm : B.IsSymm)
    (L : _root_.Subrepresentation (ρ.restrictScalars R))
    [L.toSubmodule.IsFullLattice S] [Module.Free R L.toSubmodule] :
    dualSubmodule hB (dualSubmodule hB L) = L := by
  apply toSubmodule_injective
  rw [toSubmodule_dualSubmodule, toSubmodule_dualSubmodule]
  conv_lhs =>
    arg 2
    rw [← BilinForm.isSymm_iff_flip.mp hBsymm]
  exact B.dualSubmodule_dualSubmodule_flip hBnd L.toSubmodule

end DoubleDuality

section Intertwining

variable {R S G V : Type*} [CommRing R] [IsDomain R] [Field S] [Algebra R S]
  [Module.IsTorsionFree R S] [Group G] [AddCommGroup V] [Module R V] [Module S V]
  [IsScalarTower R S V] {ρ : _root_.Representation S G V} {B : LinearMap.BilinForm S V}

/-- The canonical pairing `B.dualSubmoduleToDual L.toSubmodule` intertwines the dual
subrepresentation `(dualSubmodule hB L).toRepresentation` with the contragredient representation
`L.toRepresentation.dual`. -/
noncomputable def dualSubmoduleToDualIntertwiningMap
    (hB : TauCeti.Representation.IsInvariantForm ρ B)
    (L : _root_.Subrepresentation (ρ.restrictScalars R)) :
    _root_.Representation.IntertwiningMap (dualSubmodule hB L).toRepresentation
      L.toRepresentation.dual :=
  (B.dualSubmoduleToDual L.toSubmodule).intertwiningMap_of_isIntertwiningMap
    (dualSubmodule hB L).toRepresentation L.toRepresentation.dual fun g x ↦ by
    ext y
    apply FaithfulSMul.algebraMap_injective R S
    have hlhs :
        algebraMap R S
            (B.dualSubmoduleToDual L.toSubmodule
              (((dualSubmodule hB L).toRepresentation g) x) y) =
          B (ρ g x) y := by
      have hspec :=
        B.dualSubmodulePairing_spec (((dualSubmodule hB L).toRepresentation g) x) y
      rw [_root_.Subrepresentation.toRepresentation_apply, LinearMap.coe_restrict_apply,
        _root_.Representation.restrictScalars_apply] at hspec
      exact hspec
    have hrhs :
        algebraMap R S
            ((L.toRepresentation.dual g) (B.dualSubmoduleToDual L.toSubmodule x) y) =
          B x (ρ g⁻¹ y) := by
      rw [_root_.Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply]
      have hspec := B.dualSubmodulePairing_spec x ((L.toRepresentation g⁻¹) y)
      rw [_root_.Subrepresentation.toRepresentation_apply, LinearMap.coe_restrict_apply,
        _root_.Representation.restrictScalars_apply] at hspec
      exact hspec
    exact (hlhs.trans (hB.apply_left g x y)).trans hrhs.symm

/-- The underlying `R`-linear map of `dualSubmoduleToDualIntertwiningMap hB L` is
`B.dualSubmoduleToDual L.toSubmodule`. -/
@[simp]
theorem dualSubmoduleToDualIntertwiningMap_toLinearMap
    (hB : TauCeti.Representation.IsInvariantForm ρ B)
    (L : _root_.Subrepresentation (ρ.restrictScalars R)) :
    (dualSubmoduleToDualIntertwiningMap hB L).toLinearMap =
      B.dualSubmoduleToDual L.toSubmodule :=
  (rfl)

/-- Mapping `dualSubmoduleToDualIntertwiningMap hB L x y` into `S` recovers `B x y`. -/
@[simp]
theorem algebraMap_dualSubmoduleToDualIntertwiningMap_apply
    (hB : TauCeti.Representation.IsInvariantForm ρ B)
    (L : _root_.Subrepresentation (ρ.restrictScalars R))
    (x : (dualSubmodule hB L).toSubmodule) (y : L.toSubmodule) :
    algebraMap R S (dualSubmoduleToDualIntertwiningMap hB L x y) = B x y :=
  B.dualSubmodulePairing_spec x y

end Intertwining

section EquivDual

variable {R S G V : Type*} [CommRing R] [IsDomain R] [Field S] [Algebra R S]
  [IsFractionRing R S] [Module.IsTorsionFree R S] [Group G] [AddCommGroup V] [Module R V]
  [Module S V] [IsScalarTower R S V] {ρ : _root_.Representation S G V}
  {B : LinearMap.BilinForm S V}

/-- For a nondegenerate `ρ`-invariant bilinear form `B` over the fraction field `S` of `R` and a
full `G`-stable `R`-lattice `L`, the dual subrepresentation `dualSubmodule hB L` is canonically
equivalent as an `R`-representation to the contragredient `L.toRepresentation.dual`. -/
noncomputable def dualSubmoduleEquivDual (hB : TauCeti.Representation.IsInvariantForm ρ B)
    (hBnd : B.Nondegenerate) (L : _root_.Subrepresentation (ρ.restrictScalars R))
    [L.toSubmodule.IsFullLattice S] :
    (dualSubmodule hB L).toRepresentation.Equiv L.toRepresentation.dual :=
  .mk (B.dualSubmoduleEquivDual hBnd L.toSubmodule) fun g ↦ by
    have heq : (B.dualSubmoduleEquivDual hBnd L.toSubmodule).toLinearMap =
        (dualSubmoduleToDualIntertwiningMap hB L).toLinearMap :=
      LinearMap.ext fun x ↦ B.dualSubmoduleEquivDual_apply hBnd L.toSubmodule x
    simpa only [heq] using (dualSubmoduleToDualIntertwiningMap hB L).isIntertwining' g

/-- The underlying `R`-linear equivalence of `dualSubmoduleEquivDual hB hBnd L` is
`B.dualSubmoduleEquivDual hBnd L.toSubmodule`. -/
@[simp]
theorem dualSubmoduleEquivDual_toLinearEquiv (hB : TauCeti.Representation.IsInvariantForm ρ B)
    (hBnd : B.Nondegenerate) (L : _root_.Subrepresentation (ρ.restrictScalars R))
    [L.toSubmodule.IsFullLattice S] :
    (dualSubmoduleEquivDual hB hBnd L).toLinearEquiv =
      B.dualSubmoduleEquivDual hBnd L.toSubmodule :=
  (rfl)

/-- The underlying intertwining map of `dualSubmoduleEquivDual hB hBnd L` is
`dualSubmoduleToDualIntertwiningMap hB L`. -/
@[simp]
theorem dualSubmoduleEquivDual_toIntertwiningMap (hB : TauCeti.Representation.IsInvariantForm ρ B)
    (hBnd : B.Nondegenerate) (L : _root_.Subrepresentation (ρ.restrictScalars R))
    [L.toSubmodule.IsFullLattice S] :
    (dualSubmoduleEquivDual hB hBnd L).toIntertwiningMap =
      dualSubmoduleToDualIntertwiningMap hB L :=
  _root_.Representation.IntertwiningMap.ext <|
    LinearMap.ext fun x ↦ B.dualSubmoduleEquivDual_apply hBnd L.toSubmodule x

/-- Mapping `dualSubmoduleEquivDual hB hBnd L x y` into `S` recovers `B x y`. -/
@[simp]
theorem algebraMap_dualSubmoduleEquivDual_apply (hB : TauCeti.Representation.IsInvariantForm ρ B)
    (hBnd : B.Nondegenerate) (L : _root_.Subrepresentation (ρ.restrictScalars R))
    [L.toSubmodule.IsFullLattice S] (x : (dualSubmodule hB L).toSubmodule) (y : L.toSubmodule) :
    algebraMap R S (dualSubmoduleEquivDual hB hBnd L x y) = B x y := by
  have hx : dualSubmoduleEquivDual hB hBnd L x = B.dualSubmoduleToDual L.toSubmodule x :=
    B.dualSubmoduleEquivDual_apply hBnd L.toSubmodule x
  rw [hx]
  exact B.dualSubmodulePairing_spec x y

end EquivDual

end PaperLib.Subrepresentation

namespace PaperLib.Representation.IsInvariantForm

open _root_.Representation

section Orthogonal

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : _root_.Representation ℝ G E}

/-- When a group representation `ρ` on a real inner product space `E` preserves `innerₗ E`, each
operator `ρ g` is a linear isometry equivalence `E ≃ₗᵢ[ℝ] E`. -/
@[expose] def linearIsometryEquiv (hρ : TauCeti.Representation.IsInvariantForm ρ (innerₗ E))
    (g : G) : E ≃ₗᵢ[ℝ] E where
  toLinearEquiv := LinearEquiv.ofLinearMap (ρ g) (ρ g⁻¹)
    (LinearMap.ext <| ρ.self_inv_apply g) (LinearMap.ext <| ρ.inv_self_apply g)
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simpa only [LinearEquiv.coe_ofLinearMap, innerₗ_apply_apply,
      real_inner_self_eq_norm_sq] using hρ.apply g x x

/-- Explicit constructor description of
`PaperLib.Representation.IsInvariantForm.linearIsometryEquiv`. -/
theorem linearIsometryEquiv_def (hρ : TauCeti.Representation.IsInvariantForm ρ (innerₗ E))
    (g : G) :
    linearIsometryEquiv hρ g =
      ⟨LinearEquiv.ofLinearMap (ρ g) (ρ g⁻¹)
        (LinearMap.ext <| ρ.self_inv_apply g) (LinearMap.ext <| ρ.inv_self_apply g),
        (linearIsometryEquiv hρ g).norm_map'⟩ :=
  (rfl)

/-- Pointwise evaluation of `linearIsometryEquiv`. -/
@[simp, grind =]
theorem linearIsometryEquiv_apply (hρ : TauCeti.Representation.IsInvariantForm ρ (innerₗ E))
    (g : G) (x : E) :
    linearIsometryEquiv hρ g x = ρ g x :=
  (rfl)

/-- Pointwise evaluation of `(linearIsometryEquiv hρ g).toLinearEquiv`. -/
theorem linearIsometryEquiv_toLinearEquiv_apply
    (hρ : TauCeti.Representation.IsInvariantForm ρ (innerₗ E)) (g : G) (x : E) :
    (linearIsometryEquiv hρ g).toLinearEquiv x = ρ g x :=
  (rfl)

/-- The underlying `ℝ`-linear map of `linearIsometryEquiv hρ g` is `ρ g`. -/
@[simp]
theorem linearIsometryEquiv_toLinearMap (hρ : TauCeti.Representation.IsInvariantForm ρ (innerₗ E))
    (g : G) :
    (linearIsometryEquiv hρ g).toLinearEquiv.toLinearMap = ρ g :=
  (rfl)

/-- The inverse of `linearIsometryEquiv hρ g` is `linearIsometryEquiv hρ g⁻¹`. -/
@[simp]
theorem linearIsometryEquiv_symm (hρ : TauCeti.Representation.IsInvariantForm ρ (innerₗ E))
    (g : G) :
    (linearIsometryEquiv hρ g).symm = linearIsometryEquiv hρ g⁻¹ := by
  ext x
  exact (rfl)

/-- At the identity element `1 : G`, `linearIsometryEquiv hρ` is the identity isometry. -/
@[simp]
theorem linearIsometryEquiv_one (hρ : TauCeti.Representation.IsInvariantForm ρ (innerₗ E)) :
    linearIsometryEquiv hρ 1 = LinearIsometryEquiv.refl ℝ E := by
  ext x
  simp

/-- `linearIsometryEquiv hρ` sends products in `G` to compositions of linear isometries. -/
@[simp]
theorem linearIsometryEquiv_mul (hρ : TauCeti.Representation.IsInvariantForm ρ (innerₗ E))
    (g₁ g₂ : G) :
    linearIsometryEquiv hρ (g₁ * g₂) =
      (linearIsometryEquiv hρ g₂).trans (linearIsometryEquiv hρ g₁) := by
  ext x
  simp

end Orthogonal

end PaperLib.Representation.IsInvariantForm

namespace PaperLib.ZLattice

open _root_.ZLattice

section EquivDual

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- For a full `ℤ`-lattice `M` in a finite-dimensional real inner product space `E`, the canonical
pairing `BilinForm.dualSubmoduleToDual (innerₗ E) M` is surjective onto `Module.Dual ℤ M`. -/
theorem dualSubmoduleToDual_innerₗ_surjective (M : Submodule ℤ E) [DiscreteTopology M]
    [IsZLattice ℝ M] :
    Function.Surjective (BilinForm.dualSubmoduleToDual (innerₗ E) M) := by
  classical
  have : Module.Free ℤ M := _root_.ZLattice.module_free ℝ M
  let b₀ := Module.Free.chooseBasis ℤ M
  let b := b₀.ofZLatticeBasis ℝ M
  intro f
  let fℝ : Module.Dual ℝ E := b.constr ℝ fun i ↦ (f (b₀ i) : ℝ)
  let x : E := (BilinForm.toDual (innerₗ E) TauCeti.nondegenerate_inner).symm fℝ
  have hxy : ∀ y : M, innerₗ E x y = algebraMap ℤ ℝ (f y) := by
    have hmap : ((innerₗ E x).restrictScalars ℤ).comp M.subtype =
        (Algebra.linearMap ℤ ℝ).comp f := by
      apply b₀.ext
      intro i
      simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, Submodule.subtype_apply,
        Algebra.linearMap_apply, algebraMap_int_eq, eq_intCast, ← b₀.ofZLatticeBasis_apply ℝ M i,
        BilinForm.apply_toDual_symm_apply, fℝ, x]
      exact b.constr_basis ℝ (fun j ↦ (f (b₀ j) : ℝ)) i
    exact fun y ↦ DFunLike.congr_fun hmap y
  have hx : x ∈ BilinForm.dualSubmodule (innerₗ E) M := fun y hy ↦
    Submodule.mem_one.mpr ⟨f ⟨y, hy⟩, (hxy ⟨y, hy⟩).symm⟩
  refine ⟨⟨x, hx⟩, ?_⟩
  ext y
  apply FaithfulSMul.algebraMap_injective ℤ ℝ
  rw [BilinForm.dualSubmoduleToDual_apply_apply, BilinForm.dualSubmodulePairing_spec]
  exact hxy y

/-- The canonical `ℤ`-linear equivalence between `BilinForm.dualSubmodule (innerₗ E) M` and
`Module.Dual ℤ M` for a full `ℤ`-lattice `M` in a finite-dimensional real inner product space `E`.
-/
noncomputable def dualSubmoduleEquivDual (M : Submodule ℤ E) [DiscreteTopology M]
    [IsZLattice ℝ M] :
    BilinForm.dualSubmodule (innerₗ E) M ≃ₗ[ℤ] Module.Dual ℤ M :=
  LinearEquiv.ofBijective (BilinForm.dualSubmoduleToDual (innerₗ E) M)
    ⟨BilinForm.dualSubmoduleToDual_injective (innerₗ E) TauCeti.nondegenerate_inner M
        (IsZLattice.span_top (K := ℝ) (L := M)),
      dualSubmoduleToDual_innerₗ_surjective M⟩

/-- Pointwise evaluation of `PaperLib.ZLattice.dualSubmoduleEquivDual`. -/
@[simp]
theorem dualSubmoduleEquivDual_apply (M : Submodule ℤ E) [DiscreteTopology M] [IsZLattice ℝ M]
    (x : BilinForm.dualSubmodule (innerₗ E) M) :
    dualSubmoduleEquivDual M x = BilinForm.dualSubmoduleToDual (innerₗ E) M x :=
  LinearEquiv.ofBijective_apply (BilinForm.dualSubmoduleToDual (innerₗ E) M) x

end EquivDual

end PaperLib.ZLattice

namespace PaperLib.Subrepresentation

open _root_.Subrepresentation _root_.Representation _root_.ZLattice

section ZLatticeDual

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : _root_.Representation ℝ G E}

/-- The Euclidean dual lattice of a `G`-stable `ℤ`-submodule `L` under an `innerₗ E`-invariant real
representation `ρ`, packaged as a `G`-stable `ℤ`-submodule. -/
@[expose] noncomputable def zLatticeDual
    (hρ : TauCeti.Representation.IsInvariantForm ρ (innerₗ E))
    (L : _root_.Subrepresentation (ρ.restrictScalars ℤ)) :
    _root_.Subrepresentation (ρ.restrictScalars ℤ) :=
  dualSubmodule hρ L

/-- `PaperLib.Subrepresentation.zLatticeDual` is `PaperLib.Subrepresentation.dualSubmodule` for
`innerₗ E`. -/
theorem zLatticeDual_def (hρ : TauCeti.Representation.IsInvariantForm ρ (innerₗ E))
    (L : _root_.Subrepresentation (ρ.restrictScalars ℤ)) :
    zLatticeDual hρ L = dualSubmodule hρ L :=
  (rfl)

/-- The underlying `ℤ`-submodule of `zLatticeDual hρ L` is `ZLattice.dual L.toSubmodule`. -/
@[simp, grind =]
theorem toSubmodule_zLatticeDual (hρ : TauCeti.Representation.IsInvariantForm ρ (innerₗ E))
    (L : _root_.Subrepresentation (ρ.restrictScalars ℤ)) :
    (zLatticeDual hρ L).toSubmodule = _root_.ZLattice.dual L.toSubmodule :=
  (_root_.ZLattice.dual_def L.toSubmodule).symm

/-- Membership criterion for `PaperLib.Subrepresentation.zLatticeDual`. -/
@[simp]
theorem mem_zLatticeDual {L : _root_.Subrepresentation (ρ.restrictScalars ℤ)}
    (hρ : TauCeti.Representation.IsInvariantForm ρ (innerₗ E)) {x : E} :
    x ∈ zLatticeDual hρ L ↔ ∀ y ∈ L, ∃ m : ℤ, ⟪x, y⟫ = m := by
  rw [← mem_toSubmodule, toSubmodule_zLatticeDual, _root_.ZLattice.mem_dual]
  simp only [mem_toSubmodule]

/-- Taking Euclidean dual `G`-subrepresentations reverses inclusions. -/
theorem zLatticeDual_anti (hρ : TauCeti.Representation.IsInvariantForm ρ (innerₗ E))
    {L₁ L₂ : _root_.Subrepresentation (ρ.restrictScalars ℤ)} (h : L₁ ≤ L₂) :
    zLatticeDual hρ L₂ ≤ zLatticeDual hρ L₁ :=
  dualSubmodule_anti hρ h

/-- The canonical `G`-equivariant pairing from the Euclidean dual `zLatticeDual hρ L` into the
contragredient `ℤ`-representation `L.toRepresentation.dual`. -/
noncomputable def zLatticeDualToDualIntertwiningMap
    (hρ : TauCeti.Representation.IsInvariantForm ρ (innerₗ E))
    (L : _root_.Subrepresentation (ρ.restrictScalars ℤ)) :
    _root_.Representation.IntertwiningMap (zLatticeDual hρ L).toRepresentation
      L.toRepresentation.dual :=
  dualSubmoduleToDualIntertwiningMap hρ L

/-- The underlying `ℤ`-linear map of `zLatticeDualToDualIntertwiningMap hρ L` is
`BilinForm.dualSubmoduleToDual (innerₗ E) L.toSubmodule`. -/
@[simp]
theorem zLatticeDualToDualIntertwiningMap_toLinearMap
    (hρ : TauCeti.Representation.IsInvariantForm ρ (innerₗ E))
    (L : _root_.Subrepresentation (ρ.restrictScalars ℤ)) :
    (zLatticeDualToDualIntertwiningMap hρ L).toLinearMap =
      BilinForm.dualSubmoduleToDual (innerₗ E) L.toSubmodule :=
  (rfl)

/-- Casting `zLatticeDualToDualIntertwiningMap hρ L x y` to `ℝ` recovers the inner product
`⟪(x : E), (y : E)⟫`. -/
@[simp]
theorem intCast_zLatticeDualToDualIntertwiningMap_apply
    (hρ : TauCeti.Representation.IsInvariantForm ρ (innerₗ E))
    (L : _root_.Subrepresentation (ρ.restrictScalars ℤ))
    (x : (zLatticeDual hρ L).toSubmodule) (y : L.toSubmodule) :
    ((zLatticeDualToDualIntertwiningMap hρ L x y : ℤ) : ℝ) = ⟪(x : E), (y : E)⟫ := by
  have h := algebraMap_dualSubmoduleToDualIntertwiningMap_apply hρ L x y
  rw [algebraMap_int_eq, eq_intCast, innerₗ_apply_apply] at h
  exact h

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- Taking the Euclidean dual `G`-subrepresentation twice recovers any full discrete `G`-stable
`ℤ`-lattice `L`. -/
@[simp]
theorem zLatticeDual_zLatticeDual (hρ : TauCeti.Representation.IsInvariantForm ρ (innerₗ E))
    (L : _root_.Subrepresentation (ρ.restrictScalars ℤ)) [DiscreteTopology L.toSubmodule] :
    zLatticeDual hρ (zLatticeDual hρ L) = L := by
  apply toSubmodule_injective
  rw [toSubmodule_zLatticeDual, toSubmodule_zLatticeDual]
  exact _root_.ZLattice.dual_dual L.toSubmodule

/-- For a full `G`-stable `ℤ`-lattice `L` in a finite-dimensional real inner product space `E`,
the Euclidean dual `(zLatticeDual hρ L).toRepresentation` is canonically equivalent as a
`ℤ`-representation to the contragredient `L.toRepresentation.dual`. -/
noncomputable def zLatticeDualEquivDual
    (hρ : TauCeti.Representation.IsInvariantForm ρ (innerₗ E))
    (L : _root_.Subrepresentation (ρ.restrictScalars ℤ))
    [DiscreteTopology L.toSubmodule] [IsZLattice ℝ L.toSubmodule] :
    (zLatticeDual hρ L).toRepresentation.Equiv L.toRepresentation.dual :=
  .mk (PaperLib.ZLattice.dualSubmoduleEquivDual L.toSubmodule) fun g ↦ by
    have heq : (PaperLib.ZLattice.dualSubmoduleEquivDual L.toSubmodule).toLinearMap =
        (zLatticeDualToDualIntertwiningMap hρ L).toLinearMap :=
      LinearMap.ext fun x ↦ PaperLib.ZLattice.dualSubmoduleEquivDual_apply L.toSubmodule x
    simpa only [heq] using (zLatticeDualToDualIntertwiningMap hρ L).isIntertwining' g

/-- The underlying `ℤ`-linear equivalence of `zLatticeDualEquivDual hρ L` is
`PaperLib.ZLattice.dualSubmoduleEquivDual L.toSubmodule`. -/
@[simp]
theorem zLatticeDualEquivDual_toLinearEquiv
    (hρ : TauCeti.Representation.IsInvariantForm ρ (innerₗ E))
    (L : _root_.Subrepresentation (ρ.restrictScalars ℤ))
    [DiscreteTopology L.toSubmodule] [IsZLattice ℝ L.toSubmodule] :
    (zLatticeDualEquivDual hρ L).toLinearEquiv =
      PaperLib.ZLattice.dualSubmoduleEquivDual L.toSubmodule :=
  (rfl)

/-- The underlying intertwining map of `zLatticeDualEquivDual hρ L` is
`zLatticeDualToDualIntertwiningMap hρ L`. -/
@[simp]
theorem zLatticeDualEquivDual_toIntertwiningMap
    (hρ : TauCeti.Representation.IsInvariantForm ρ (innerₗ E))
    (L : _root_.Subrepresentation (ρ.restrictScalars ℤ))
    [DiscreteTopology L.toSubmodule] [IsZLattice ℝ L.toSubmodule] :
    (zLatticeDualEquivDual hρ L).toIntertwiningMap =
      zLatticeDualToDualIntertwiningMap hρ L :=
  _root_.Representation.IntertwiningMap.ext <|
    LinearMap.ext fun x ↦ PaperLib.ZLattice.dualSubmoduleEquivDual_apply L.toSubmodule x

/-- Casting `zLatticeDualEquivDual hρ L x y` to `ℝ` recovers the inner product
`⟪(x : E), (y : E)⟫`. -/
@[simp]
theorem intCast_zLatticeDualEquivDual_apply
    (hρ : TauCeti.Representation.IsInvariantForm ρ (innerₗ E))
    (L : _root_.Subrepresentation (ρ.restrictScalars ℤ))
    [DiscreteTopology L.toSubmodule] [IsZLattice ℝ L.toSubmodule]
    (x : (zLatticeDual hρ L).toSubmodule) (y : L.toSubmodule) :
    ((zLatticeDualEquivDual hρ L x y : ℤ) : ℝ) = ⟪(x : E), (y : E)⟫ := by
  have hx : zLatticeDualEquivDual hρ L x = zLatticeDualToDualIntertwiningMap hρ L x :=
    PaperLib.ZLattice.dualSubmoduleEquivDual_apply L.toSubmodule x
  rw [hx]
  exact intCast_zLatticeDualToDualIntertwiningMap_apply hρ L x y

end FiniteDimensional

end ZLatticeDual

section Witnesses

/-- The orthogonal representation of `ℤˣ` on a real vector space `E` acting by `±1`-scalars. -/
def unitsIntRepresentation (E : Type*) [AddCommGroup E] [Module ℝ E] :
    _root_.Representation ℝ ℤˣ E where
  toFun u := (u : ℤ) • LinearMap.id
  map_one' := by ext; simp
  map_mul' u v := by ext; simp [mul_smul]

/-- Pointwise evaluation of `unitsIntRepresentation E`. -/
@[simp]
theorem unitsIntRepresentation_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (u : ℤˣ) (x : E) :
    unitsIntRepresentation E u x = (u : ℤ) • x :=
  (rfl)

/-- On any nontrivial real vector space `E`, `unitsIntRepresentation E` acts nontrivially. -/
theorem exists_unitsIntRepresentation_ne_id (E : Type*) [AddCommGroup E] [Module ℝ E]
    [Nontrivial E] :
    ∃ u : ℤˣ, unitsIntRepresentation E u ≠ LinearMap.id := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨-1, fun h ↦ ?_⟩
  have hv' : (-v : E) = v := by
    simpa [unitsIntRepresentation_apply] using DFunLike.congr_fun h v
  have h2 : (2 : ℝ) • v = 0 := by
    rw [two_smul]
    simpa [neg_add_cancel] using (congrArg (· + v) hv').symm
  exact hv ((smul_eq_zero.mp h2).resolve_left two_ne_zero)

/-- The `±1`-action `unitsIntRepresentation E` preserves the real inner product `innerₗ E`. -/
theorem isInvariantForm_unitsIntRepresentation (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    TauCeti.Representation.IsInvariantForm (unitsIntRepresentation E) (innerₗ E) := by
  rw [TauCeti.Representation.isInvariantForm_iff]
  intro u x y
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- Every nontrivial finite-dimensional real inner product space `E` carries a full discrete
`ℤˣ`-stable `ℤ`-lattice equal to its own Euclidean dual (positive witness). -/
theorem exists_zLatticeDual_eq_self (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] :
    ∃ L : _root_.Subrepresentation ((unitsIntRepresentation E).restrictScalars ℤ),
      L ≠ ⊥ ∧ ∃ (_ : DiscreteTopology L.toSubmodule),
        IsZLattice ℝ L.toSubmodule ∧
          zLatticeDual (isInvariantForm_unitsIntRepresentation E) L = L := by
  let b := stdOrthonormalBasis ℝ E
  let L : _root_.Subrepresentation ((unitsIntRepresentation E).restrictScalars ℤ) :=
    { toSubmodule := Submodule.span ℤ (Set.range b)
      apply_mem_toSubmodule u {x} hx := by
        rw [_root_.Representation.restrictScalars_apply, unitsIntRepresentation_apply]
        exact (Submodule.span ℤ (Set.range b)).smul_mem (u : ℤ) hx }
  have i₀ : Fin (Module.finrank ℝ E) := ⟨0, Module.finrank_pos⟩
  refine ⟨L, fun hbot ↦ ?_, inferInstance, inferInstance, ?_⟩
  · have hbi₀_mem : b i₀ ∈ L.toSubmodule := Submodule.subset_span ⟨i₀, rfl⟩
    have hbot_sub : L.toSubmodule = ⊥ := congrArg _root_.Subrepresentation.toSubmodule hbot
    rw [hbot_sub, Submodule.mem_bot] at hbi₀_mem
    exact b.orthonormal.ne_zero i₀ hbi₀_mem
  · apply toSubmodule_injective
    rw [toSubmodule_zLatticeDual]
    exact _root_.ZLattice.dual_span_orthonormalBasis b

/-- Every nontrivial finite-dimensional real inner product space `E` carries a full discrete
`ℤˣ`-stable `ℤ`-lattice distinct from its Euclidean dual (negative / non-tautology witness). -/
theorem exists_zLatticeDual_ne_self (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] :
    ∃ L : _root_.Subrepresentation ((unitsIntRepresentation E).restrictScalars ℤ),
      ∃ (_ : DiscreteTopology L.toSubmodule),
        IsZLattice ℝ L.toSubmodule ∧
          zLatticeDual (isInvariantForm_unitsIntRepresentation E) L ≠ L := by
  let b := stdOrthonormalBasis ℝ E
  let b₂ : Basis (Fin (Module.finrank ℝ E)) ℝ E :=
    b.toBasis.isUnitSMul fun _ ↦ (two_ne_zero' ℝ).isUnit
  let M₁ : Submodule ℤ E := Submodule.span ℤ (Set.range b)
  let M₂ : Submodule ℤ E := Submodule.span ℤ (Set.range b₂)
  let L : _root_.Subrepresentation ((unitsIntRepresentation E).restrictScalars ℤ) :=
    { toSubmodule := M₂
      apply_mem_toSubmodule u {x} hx := by
        rw [_root_.Representation.restrictScalars_apply, unitsIntRepresentation_apply]
        exact M₂.smul_mem (u : ℤ) hx }
  refine ⟨L, inferInstance, inferInstance, fun hEq ↦ ?_⟩
  have hDualEq : _root_.ZLattice.dual M₂ = M₂ := by
    simpa only [toSubmodule_zLatticeDual] using
      congrArg _root_.Subrepresentation.toSubmodule hEq
  have i₀ : Fin (Module.finrank ℝ E) := ⟨0, Module.finrank_pos⟩
  have hM₂_le_M₁ : M₂ ≤ M₁ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    have hbj : b j ∈ M₁ := Submodule.subset_span ⟨j, rfl⟩
    have hb₂j : b₂ j = b j + b j := by
      simp [b₂, Basis.isUnitSMul_apply, two_smul]
    rw [hb₂j]
    exact add_mem hbj hbj
  have hbi₀_dual : b i₀ ∈ _root_.ZLattice.dual M₂ := by
    have hbi₀_M₁ : b i₀ ∈ _root_.ZLattice.dual M₁ := by
      rw [_root_.ZLattice.dual_span_orthonormalBasis b]
      exact Submodule.subset_span ⟨i₀, rfl⟩
    exact _root_.ZLattice.dual_anti hM₂_le_M₁ hbi₀_M₁
  have hbi₀_M₂ : b i₀ ∈ M₂ := hDualEq ▸ hbi₀_dual
  have heven : ∀ x ∈ M₂, ∃ k : ℤ, ⟪b i₀, x⟫ = 2 * (k : ℝ) := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨j, rfl⟩
      have hb₂j : b₂ j = b j + b j := by
        simp [b₂, Basis.isUnitSMul_apply, two_smul]
      rw [hb₂j, inner_add_right, ← two_mul, b.inner_eq_ite i₀ j]
      by_cases hij : i₀ = j
      · exact ⟨1, by simp [hij]⟩
      · exact ⟨0, by simp [hij]⟩
    · exact ⟨0, by simp⟩
    · rintro x y - - ⟨kx, hkx⟩ ⟨ky, hky⟩
      exact ⟨kx + ky, by rw [inner_add_right, hkx, hky]; push_cast; ring⟩
    · rintro n x - ⟨kx, hkx⟩
      refine ⟨n * kx, ?_⟩
      rw [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right, hkx]
      push_cast
      ring
  obtain ⟨k, hk⟩ := heven (b i₀) hbi₀_M₂
  rw [b.inner_eq_one i₀] at hk
  have hk_int : (1 : ℤ) = 2 * k := by exact_mod_cast hk
  omega

end Witnesses

end PaperLib.Subrepresentation
