module

public import PaperLib.Analysis.VonNeumannAlgebra.FiniteDimensional
public import PaperLib.RepresentationTheory.PositiveDefinite.Commutant
public import PaperLib.RepresentationTheory.PositiveDefinite.GroupAlgebraState
public import PaperLib.RepresentationTheory.Rep.EquivariantEndomorphism

import Mathlib.Algebra.Star.Pointwise
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.Unitary

/-!
# Unitary Representations, Equivariant Commutants, and Generator Recovery

Bridges unitary linear representations to `ContRepresentation` and `ContRepresentation.IsUnitary`,
builds the group `$*$`-algebra image `groupAlgebraImageStarSubalgebra` and equivariant commutant
`commutantStarSubalgebra` in `StarSubalgebra ℂ (H →L[ℂ] H)`, proves finite-dimensional unitary
double commutant, generator recovery, self-adjoint slice, center preservation, and detectability
converse theorems, and constructs `[Nontrivial]` `S₃` witnesses on `EuclideanSpace ℂ (Fin 3)`.

## Main declarations

- `PaperLib.Representation.IsUnitary`, `PaperLib.Representation.IsUnitary.toContRepresentation`,
  `PaperLib.Representation.toContRepresentationOfFiniteDimensional`
- `PaperLib.StarSubalgebra.instFiniteDimensional`,
  `PaperLib.StarSubalgebra.centralizer_starAlgebraAdjoin`,
  `PaperLib.StarSubalgebra.centralizer_eq_of_isSelfAdjoint`,
  `PaperLib.StarSubalgebra.map_center_eq_inf_centralizer`
- `PaperLib.ContRepresentation.IsUnitary.groupAlgebraStarAlgHom`,
  `PaperLib.ContRepresentation.IsUnitary.groupAlgebraImageStarSubalgebra`,
  `PaperLib.ContRepresentation.commutantStarSubalgebra`,
  `PaperLib.ContRepresentation.centralizer_commutantStarSubalgebra`,
  `PaperLib.ContRepresentation.bicommutant_eq_groupAlgebraImageStarSubalgebra`
- `PaperLib.Representation.groupAlgebraStarAlgHom`,
  `PaperLib.Representation.groupAlgebraImageStarSubalgebra`,
  `PaperLib.Representation.commutantStarSubalgebra`,
  `PaperLib.Representation.endSubalgebraAlgEquivCommutantStarSubalgebra`,
  `PaperLib.Representation.centralizer_commutantStarSubalgebra`,
  `PaperLib.Representation.centralizer_endSubalgebra_eq_range_asAlgebraHom`,
  `PaperLib.Representation.centralizer_eq_groupAlgebraImageStarSubalgebra_of_adjoin`,
  `PaperLib.Representation.centralizer_eq_groupAlgebraImageStarSubalgebra_of_isSelfAdjoint`,
  `PaperLib.Representation.selfAdjoint_centralizer_eq_of_adjoin`,
  `PaperLib.Representation.map_center_centralizer_eq_commutantStarSubalgebra_of_adjoin`,
  `PaperLib.Representation.vnaCenter_centralizer_eq_commutantStarSubalgebra_of_adjoin`,
  `PaperLib.Representation.finrank_centralizer_eq_iff_centralizer_eq`,
  `PaperLib.Representation.finrank_lt_centralizer_iff_adjoin_lt`
- `PaperLib.Representation.permEuclideanThree`, `PaperLib.Representation.allOnesEuclideanThree`
-/

public section

open scoped InnerProductSpace InnerProduct MonoidAlgebra Pointwise

namespace PaperLib

/-! ### Section 1: Unitary `Representation` to `ContRepresentation` Bridge -/

namespace Representation
section UnitaryBridge
variable {𝕜 G H : Type*} [RCLike 𝕜] [Monoid G] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- A linear representation `ρ : Representation 𝕜 G H` on an inner product space is **unitary**
if every operator `ρ g` preserves the inner product on `H`. -/
@[expose] def IsUnitary (ρ : Representation 𝕜 G H) : Prop :=
  ∀ (g : G) (v w : H), ⟪ρ g v, ρ g w⟫_𝕜 = ⟪v, w⟫_𝕜

theorem isUnitary_def (ρ : Representation 𝕜 G H) :
    IsUnitary ρ = ∀ (g : G) (v w : H), ⟪ρ g v, ρ g w⟫_𝕜 = ⟪v, w⟫_𝕜 := rfl

@[grind =] theorem isUnitary_iff (ρ : Representation 𝕜 G H) :
    IsUnitary ρ ↔ ∀ (g : G) (v w : H), ⟪ρ g v, ρ g w⟫_𝕜 = ⟪v, w⟫_𝕜 := Iff.rfl

/-- A representation on an inner product space is unitary iff every operator preserves norms. -/
theorem isUnitary_iff_norm_map (ρ : Representation 𝕜 G H) :
    IsUnitary ρ ↔ ∀ (g : G) (v : H), ‖ρ g v‖ = ‖v‖ :=
  ⟨fun h g ↦ (LinearMap.norm_map_iff_inner_map_map (ρ g)).mpr (h g),
   fun h g ↦ (LinearMap.norm_map_iff_inner_map_map (ρ g)).mp (h g)⟩

namespace IsUnitary
@[simp] theorem inner_map_map {ρ : Representation 𝕜 G H} (hρ : IsUnitary ρ) (g : G) (v w : H) :
    ⟪ρ g v, ρ g w⟫_𝕜 = ⟪v, w⟫_𝕜 := hρ g v w

@[simp] theorem norm_map {ρ : Representation 𝕜 G H} (hρ : IsUnitary ρ) (g : G) (v : H) :
    ‖ρ g v‖ = ‖v‖ := (isUnitary_iff_norm_map ρ).mp hρ g v

/-- Every operator of a unitary representation is an isometry. -/
theorem isometry {ρ : Representation 𝕜 G H} (hρ : IsUnitary ρ) (g : G) : Isometry (ρ g) :=
  (AddMonoidHomClass.isometry_iff_norm (ρ g)).mpr (hρ.norm_map g)

/-- Restriction of a unitary representation along a monoid homomorphism remains unitary. -/
theorem restrict {K : Type*} [Monoid K] {ρ : Representation 𝕜 G H} (hρ : IsUnitary ρ)
    (φ : K →* G) : IsUnitary (ρ.comp φ) := fun k v w ↦ hρ (φ k) v w

/-- Promote a unitary `ρ : Representation 𝕜 G H` to `ContRepresentation 𝕜 G H`. -/
@[expose] def toContRepresentation {ρ : Representation 𝕜 G H} (hρ : IsUnitary ρ) :
    ContRepresentation 𝕜 G H :=
  .ofMonoidHom
    { toFun g := (ρ g).mkContinuous 1 fun v ↦ by rw [one_mul, hρ.norm_map]
      map_one' := by ext v; simp
      map_mul' g₁ g₂ := by ext v; simp }

theorem toContRepresentation_def {ρ : Representation 𝕜 G H} (hρ : IsUnitary ρ) (g : G) :
    hρ.toContRepresentation g =
      (ρ g).mkContinuous 1 fun v ↦ by rw [one_mul, hρ.norm_map] := rfl

@[simp, grind =] theorem toContRepresentation_apply {ρ : Representation 𝕜 G H} (hρ : IsUnitary ρ)
    (g : G) (v : H) : hρ.toContRepresentation g v = ρ g v := rfl

@[simp] theorem toRepresentation_toContRepresentation {ρ : Representation 𝕜 G H}
    (hρ : IsUnitary ρ) : hρ.toContRepresentation.toRepresentation = ρ := rfl

/-- The promoted continuous representation `hρ.toContRepresentation` is unitary. -/
theorem isUnitary_toContRepresentation {ρ : Representation 𝕜 G H} (hρ : IsUnitary ρ) :
    hρ.toContRepresentation.IsUnitary :=
  (ContRepresentation.isUnitary_iff_norm_map _).mpr fun g v ↦ hρ.norm_map g v
end IsUnitary

section Group
variable {G' : Type*} [Group G']
/-- Moving a unitary group representation across the left inner-product slot inverts `g`. -/
theorem IsUnitary.inner_map_left {ρ : Representation 𝕜 G' H} (hρ : IsUnitary ρ) (g : G')
    (v w : H) : ⟪ρ g v, w⟫_𝕜 = ⟪v, ρ g⁻¹ w⟫_𝕜 :=
  hρ.isUnitary_toContRepresentation.inner_map_left g v w

/-- Moving a unitary group representation across the right inner-product slot inverts `g`. -/
theorem IsUnitary.inner_map_right {ρ : Representation 𝕜 G' H} (hρ : IsUnitary ρ) (g : G')
    (v w : H) : ⟪v, ρ g w⟫_𝕜 = ⟪ρ g⁻¹ v, w⟫_𝕜 :=
  hρ.isUnitary_toContRepresentation.inner_map_right g v w
end Group

section FiniteDimensional
variable [FiniteDimensional 𝕜 H]
/-- Promote any `ρ : Representation 𝕜 G H` on a finite-dimensional space to `ContRepresentation`.
-/
@[expose] noncomputable def toContRepresentationOfFiniteDimensional
    (ρ : Representation 𝕜 G H) : ContRepresentation 𝕜 G H :=
  .ofMonoidHom
    { toFun g := LinearMap.toContinuousLinearMap (ρ g)
      map_one' := by ext v; simp
      map_mul' g₁ g₂ := by ext v; simp }

@[simp, grind =] theorem toContRepresentationOfFiniteDimensional_apply (ρ : Representation 𝕜 G H)
    (g : G) (v : H) : toContRepresentationOfFiniteDimensional ρ g v = ρ g v := rfl

/-- On finite-dimensional spaces, `toContRepresentationOfFiniteDimensional` agrees with
`hρ.toContRepresentation` and preserves unitarity. -/
theorem toContRepresentationOfFiniteDimensional_eq_of_isUnitary {ρ : Representation 𝕜 G H}
    (hρ : IsUnitary ρ) : toContRepresentationOfFiniteDimensional ρ = hρ.toContRepresentation :=
  DFunLike.ext _ _ fun _ ↦ rfl

theorem isUnitary_toContRepresentationOfFiniteDimensional_iff (ρ : Representation 𝕜 G H) :
    (toContRepresentationOfFiniteDimensional ρ).IsUnitary ↔ IsUnitary ρ := by
  rw [ContRepresentation.isUnitary_iff_norm_map, isUnitary_iff_norm_map]; rfl
end FiniteDimensional
end UnitaryBridge
end Representation

/-! ### Section 2: General `StarSubalgebra` Centralizers, Centers, and Finite Dimensionality -/

namespace StarSubalgebra
section GeneralCentralizer
open _root_.StarSubalgebra (centralizer mem_centralizer_iff mem_toSubalgebra mem_inf
  coe_toSubalgebra)
variable {R A : Type*} [CommSemiring R] [StarRing R] [Semiring A] [StarRing A] [Algebra R A]
  [StarModule R A]

/-- Every `$*$`-subalgebra of a finite-dimensional ring algebra over a field is finite-dimensional.
-/
instance instFiniteDimensional {K B : Type*} [Field K] [StarRing K] [Ring B] [StarRing B]
    [Algebra K B] [StarModule K B] [FiniteDimensional K B] (S : StarSubalgebra K B) :
    FiniteDimensional K S :=
  FiniteDimensional.of_injective S.subtype.toLinearMap Subtype.val_injective

/-- The `$*$`-centralizer of `StarAlgebra.adjoin R s` coincides with `centralizer R s`. -/
@[simp] theorem centralizer_starAlgebraAdjoin (s : Set A) :
    centralizer R (StarAlgebra.adjoin R s : Set A) = centralizer R s := by
  ext B; rw [mem_centralizer_iff, mem_centralizer_iff]
  refine ⟨fun h T hT ↦ h T (StarAlgebra.subset_adjoin R s hT), fun h T hT ↦ ?_⟩
  have hadj : ∀ X ∈ StarAlgebra.adjoin R s, X * B = B * X ∧ star X * B = B * star X := by
    intro X hX; induction hX using StarAlgebra.adjoin_induction with
    | mem x hx => exact h x hx
    | algebraMap c => simp [Algebra.algebraMap_eq_smul_one]
    | add x y _ _ hx hy =>
      exact ⟨by rw [add_mul, mul_add, hx.1, hy.1], by rw [star_add, add_mul, mul_add, hx.2, hy.2]⟩
    | mul x y _ _ hx hy =>
      exact ⟨by rw [mul_assoc, hy.1, ← mul_assoc, hx.1, mul_assoc],
        by rw [star_mul, mul_assoc, hx.2, ← mul_assoc, hy.2, mul_assoc]⟩
    | star x _ hx => exact ⟨hx.2, by simpa using hx.1⟩
  exact hadj T hT

/-- When every generator in `s` is self-adjoint, `StarAlgebra.adjoin R s` and
`StarSubalgebra.centralizer R s` match `Algebra.adjoin R s` and `Subalgebra.centralizer R s`. -/
theorem centralizer_eq_of_isSelfAdjoint {s : Set A} (hsa : ∀ x ∈ s, IsSelfAdjoint x) :
    (centralizer R s).toSubalgebra = Subalgebra.centralizer R s ∧
      (StarAlgebra.adjoin R s).toSubalgebra = Algebra.adjoin R s := by
  have hstar : star s ⊆ s := fun x hx ↦ by
    have hmem : star x ∈ s := Set.mem_star.mp hx
    rwa [← (hsa (star x) hmem).star_eq, star_star] at hmem
  refine ⟨SetLike.ext fun B ↦ ?_, ?_⟩
  · rw [mem_toSubalgebra, mem_centralizer_iff, Subalgebra.mem_centralizer_iff]
    exact ⟨fun h x hx ↦ (h x hx).1,
      fun h x hx ↦ ⟨h x hx, by rw [(hsa x hx).star_eq]; exact h x hx⟩⟩
  · rw [StarAlgebra.adjoin_toSubalgebra, Set.union_eq_left.mpr hstar]

/-- Ambient image of `Subalgebra.center R M` in `A` equals `(M ⊓ centralizer R M).toSubalgebra`. -/
theorem map_center_eq_inf_centralizer (M : StarSubalgebra R A) :
    (Subalgebra.center R M).map M.toSubalgebra.val =
      (M ⊓ centralizer R (M : Set A)).toSubalgebra := by
  ext Z; simp only [Subalgebra.mem_map, Subalgebra.coe_val, mem_toSubalgebra,
    mem_inf, mem_centralizer_iff]
  constructor
  · rintro ⟨⟨z, hzM⟩, hz, rfl⟩
    have hz' := (Subalgebra.mem_center_iff (R := R) (A := M)).mp hz
    exact ⟨hzM, fun y hyM ↦ ⟨congrArg Subtype.val (hz' ⟨y, hyM⟩),
      congrArg Subtype.val (hz' ⟨star y, star_mem hyM⟩)⟩⟩
  · rintro ⟨hZM, hZcomm⟩
    exact ⟨⟨Z, hZM⟩, (Subalgebra.mem_center_iff (R := R) (A := M)).mpr
      fun ⟨y, hyM⟩ ↦ Subtype.ext (hZcomm y hyM).1, rfl⟩

end GeneralCentralizer
end StarSubalgebra

/-! ### Section 3: Group-Algebra Image and Commutant `StarSubalgebra`s -/

namespace ContRepresentation
section StarSubalgebras
open _root_.ContRepresentation (comp_mem_commutant one_mem_commutant add_mem_commutant
  smul_id_mem_commutant mem_commutant_iff_apply mem_bicommutant_iff)
variable {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Group-algebra `$*$`-homomorphism `ℂ[G] →⋆ₐ[ℂ] (H →L[ℂ] H)` of a unitary `π`. -/
@[expose] noncomputable def IsUnitary.groupAlgebraStarAlgHom {π : ContRepresentation ℂ G H}
    (_hπ : π.IsUnitary) : MonoidAlgebra ℂ G →⋆ₐ[ℂ] (H →L[ℂ] H) where
  toAlgHom := MonoidAlgebra.lift ℂ (H →L[ℂ] H) G π.toMonoidHom
  map_star' x := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb =>
      have ha' : MonoidAlgebra.lift ℂ (H →L[ℂ] H) G π.toMonoidHom (star a) =
          star (MonoidAlgebra.lift ℂ (H →L[ℂ] H) G π.toMonoidHom a) := ha
      have hb' : MonoidAlgebra.lift ℂ (H →L[ℂ] H) G π.toMonoidHom (star b) =
          star (MonoidAlgebra.lift ℂ (H →L[ℂ] H) G π.toMonoidHom b) := hb
      change MonoidAlgebra.lift ℂ (H →L[ℂ] H) G π.toMonoidHom (star (a + b)) =
        star (MonoidAlgebra.lift ℂ (H →L[ℂ] H) G π.toMonoidHom (a + b))
      rw [star_add, map_add, map_add, ha', hb', star_add]
    | single g c =>
      change MonoidAlgebra.lift ℂ (H →L[ℂ] H) G π.toMonoidHom (star (MonoidAlgebra.single g c)) =
        star (MonoidAlgebra.lift ℂ (H →L[ℂ] H) G π.toMonoidHom (MonoidAlgebra.single g c))
      rw [MonoidAlgebra.star_single_group, MonoidAlgebra.lift_single, MonoidAlgebra.lift_single,
        star_smul, ContinuousLinearMap.star_eq_adjoint]
      change star c • π g⁻¹ = star c • ContinuousLinearMap.adjoint (π g); rw [_hπ.adjoint_eq_inv]

theorem IsUnitary.groupAlgebraStarAlgHom_def {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary) :
    (IsUnitary.groupAlgebraStarAlgHom hπ).toAlgHom =
      MonoidAlgebra.lift ℂ (H →L[ℂ] H) G π.toMonoidHom := rfl

@[simp, grind =] theorem IsUnitary.groupAlgebraStarAlgHom_single {π : ContRepresentation ℂ G H}
    (hπ : π.IsUnitary) (g : G) (c : ℂ) :
    IsUnitary.groupAlgebraStarAlgHom hπ (MonoidAlgebra.single g c) = c • π g :=
  MonoidAlgebra.lift_single _ _ _

@[grind =] theorem IsUnitary.groupAlgebraStarAlgHom_of {π : ContRepresentation ℂ G H}
    (hπ : π.IsUnitary) (g : G) :
    IsUnitary.groupAlgebraStarAlgHom hπ (MonoidAlgebra.of ℂ G g) = π g := by
  simp [MonoidAlgebra.of_apply]

/-- The image of `ℂ[G]` under a unitary continuous representation `π`. -/
@[expose] noncomputable def IsUnitary.groupAlgebraImageStarSubalgebra
    {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary) : StarSubalgebra ℂ (H →L[ℂ] H) :=
  (IsUnitary.groupAlgebraStarAlgHom hπ).range

theorem IsUnitary.groupAlgebraImageStarSubalgebra_def {π : ContRepresentation ℂ G H}
    (hπ : π.IsUnitary) :
    IsUnitary.groupAlgebraImageStarSubalgebra hπ =
      (IsUnitary.groupAlgebraStarAlgHom hπ).range := rfl

@[grind =] theorem IsUnitary.mem_groupAlgebraImageStarSubalgebra_iff
    {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary) {T : H →L[ℂ] H} :
    T ∈ IsUnitary.groupAlgebraImageStarSubalgebra hπ ↔
      ∃ a : MonoidAlgebra ℂ G, IsUnitary.groupAlgebraStarAlgHom hπ a = T := Iff.rfl

theorem IsUnitary.apply_mem_groupAlgebraImageStarSubalgebra {π : ContRepresentation ℂ G H}
    (hπ : π.IsUnitary) (g : G) : π g ∈ IsUnitary.groupAlgebraImageStarSubalgebra hπ :=
  ⟨MonoidAlgebra.of ℂ G g, IsUnitary.groupAlgebraStarAlgHom_of hπ g⟩

/-- `IsUnitary.groupAlgebraImageStarSubalgebra hπ` equals
`StarAlgebra.adjoin ℂ (Set.range π)`. -/
theorem IsUnitary.groupAlgebraImageStarSubalgebra_eq_adjoin {π : ContRepresentation ℂ G H}
    (hπ : π.IsUnitary) :
    IsUnitary.groupAlgebraImageStarSubalgebra hπ = StarAlgebra.adjoin ℂ (Set.range π) := by
  refine le_antisymm ?_ (StarAlgebra.adjoin_le fun _ ⟨g, hg⟩ ↦
    hg ▸ IsUnitary.apply_mem_groupAlgebraImageStarSubalgebra hπ g)
  rintro T ⟨a, rfl⟩; induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add]; exact add_mem hx hy
  | single g c =>
    change IsUnitary.groupAlgebraStarAlgHom hπ (MonoidAlgebra.single g c) ∈
      StarAlgebra.adjoin ℂ (Set.range ⇑π)
    rw [IsUnitary.groupAlgebraStarAlgHom_single]
    exact SMulMemClass.smul_mem c (StarAlgebra.subset_adjoin ℂ _ ⟨g, rfl⟩)

/-- The equivariant commutant `π(G)'` of a unitary continuous representation `π`. -/
@[expose] noncomputable def commutantStarSubalgebra (π : ContRepresentation ℂ G H)
    (hπ : π.IsUnitary) : StarSubalgebra ℂ (H →L[ℂ] H) where
  carrier := π.commutant; mul_mem' := comp_mem_commutant; one_mem' := one_mem_commutant π
  add_mem' := add_mem_commutant; zero_mem' := fun _ ↦ by simp
  algebraMap_mem' c := by rw [Algebra.algebraMap_eq_smul_one]; exact smul_id_mem_commutant π c
  star_mem' := hπ.adjoint_mem_commutant

theorem commutantStarSubalgebra_def (π : ContRepresentation ℂ G H) (hπ : π.IsUnitary) :
    (commutantStarSubalgebra π hπ : Set (H →L[ℂ] H)) = π.commutant := rfl

@[grind =] theorem mem_commutantStarSubalgebra_iff {π : ContRepresentation ℂ G H}
    (hπ : π.IsUnitary) {A : H →L[ℂ] H} :
    A ∈ commutantStarSubalgebra π hπ ↔ ∀ g : G, A.comp (π g) = (π g).comp A := Iff.rfl

theorem mem_commutantStarSubalgebra_iff_mem_commutant {π : ContRepresentation ℂ G H}
    (hπ : π.IsUnitary) {A : H →L[ℂ] H} :
    A ∈ commutantStarSubalgebra π hπ ↔ A ∈ π.commutant := Iff.rfl

theorem mem_commutantStarSubalgebra_iff_apply {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary)
    {A : H →L[ℂ] H} :
    A ∈ commutantStarSubalgebra π hπ ↔ ∀ (g : G) (v : H), A (π g v) = π g (A v) :=
  mem_commutant_iff_apply

/-- `commutantStarSubalgebra π hπ` equals `StarSubalgebra.centralizer ℂ (Set.range π)`. -/
theorem commutantStarSubalgebra_eq_centralizer_range (π : ContRepresentation ℂ G H)
    (hπ : π.IsUnitary) :
    commutantStarSubalgebra π hπ = StarSubalgebra.centralizer ℂ (Set.range π) := by
  ext A; rw [mem_commutantStarSubalgebra_iff, StarSubalgebra.mem_centralizer_iff]
  refine ⟨fun h _ ⟨g, hg⟩ ↦ ?_, fun h g ↦ (h (π g) ⟨g, rfl⟩).1.symm⟩
  subst hg; refine ⟨(h g).symm, ?_⟩
  rw [ContinuousLinearMap.star_eq_adjoint, hπ.adjoint_eq_inv]; exact (h g⁻¹).symm

/-- **First commutant theorem**:
`StarSubalgebra.centralizer ℂ (IsUnitary.groupAlgebraImageStarSubalgebra hπ)` equals
`commutantStarSubalgebra π hπ`. -/
theorem centralizer_groupAlgebraImageStarSubalgebra (π : ContRepresentation ℂ G H)
    (hπ : π.IsUnitary) :
    StarSubalgebra.centralizer ℂ
        (IsUnitary.groupAlgebraImageStarSubalgebra hπ : Set (H →L[ℂ] H)) =
      commutantStarSubalgebra π hπ := by
  rw [IsUnitary.groupAlgebraImageStarSubalgebra_eq_adjoin,
    PaperLib.StarSubalgebra.centralizer_starAlgebraAdjoin,
    commutantStarSubalgebra_eq_centralizer_range]
end StarSubalgebras
end ContRepresentation

namespace Representation
section StarSubalgebras
variable {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Group-algebra `$*$`-homomorphism `ℂ[G] →⋆ₐ[ℂ] (H →L[ℂ] H)` of a unitary representation `ρ`. -/
@[expose] noncomputable def groupAlgebraStarAlgHom (ρ : Representation ℂ G H) (hρ : IsUnitary ρ) :
    MonoidAlgebra ℂ G →⋆ₐ[ℂ] (H →L[ℂ] H) :=
  PaperLib.ContRepresentation.IsUnitary.groupAlgebraStarAlgHom hρ.isUnitary_toContRepresentation

theorem groupAlgebraStarAlgHom_def (ρ : Representation ℂ G H) (hρ : IsUnitary ρ) :
    groupAlgebraStarAlgHom ρ hρ =
      PaperLib.ContRepresentation.IsUnitary.groupAlgebraStarAlgHom
        hρ.isUnitary_toContRepresentation := rfl

@[simp, grind =] theorem groupAlgebraStarAlgHom_single (ρ : Representation ℂ G H)
    (hρ : IsUnitary ρ) (g : G) (c : ℂ) :
    groupAlgebraStarAlgHom ρ hρ (MonoidAlgebra.single g c) = c • hρ.toContRepresentation g :=
  PaperLib.ContRepresentation.IsUnitary.groupAlgebraStarAlgHom_single
    hρ.isUnitary_toContRepresentation g c

@[grind =] theorem groupAlgebraStarAlgHom_of (ρ : Representation ℂ G H) (hρ : IsUnitary ρ)
    (g : G) :
    groupAlgebraStarAlgHom ρ hρ (MonoidAlgebra.of ℂ G g) = hρ.toContRepresentation g :=
  PaperLib.ContRepresentation.IsUnitary.groupAlgebraStarAlgHom_of
    hρ.isUnitary_toContRepresentation g

@[simp] theorem toLinearMap_groupAlgebraStarAlgHom (ρ : Representation ℂ G H) (hρ : IsUnitary ρ)
    (a : MonoidAlgebra ℂ G) :
    (groupAlgebraStarAlgHom ρ hρ a : H →ₗ[ℂ] H) = ρ.asAlgebraHom a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, ContinuousLinearMap.toLinearMap_add, hx, hy]
  | single g c => ext v; simp [Representation.asAlgebraHom_single]

/-- Conjugate-symmetric elements `a ∈ ℂ[G]` act as self-adjoint operators, matching
`Representation.isSymmetric_asAlgebraHom`. -/
theorem isSelfAdjoint_groupAlgebraStarAlgHom_of_coeff_inv (ρ : Representation ℂ G H)
    (hρ : IsUnitary ρ) {a : MonoidAlgebra ℂ G} (ha : ∀ g : G, a.coeff g⁻¹ = star (a.coeff g)) :
    IsSelfAdjoint (groupAlgebraStarAlgHom ρ hρ a) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric, toLinearMap_groupAlgebraStarAlgHom]
  exact ρ.isSymmetric_asAlgebraHom hρ ha

/-- The image of `ℂ[G]` under a unitary representation `ρ : Representation ℂ G H`. -/
@[expose] noncomputable def groupAlgebraImageStarSubalgebra (ρ : Representation ℂ G H)
    (hρ : IsUnitary ρ) : StarSubalgebra ℂ (H →L[ℂ] H) := (groupAlgebraStarAlgHom ρ hρ).range

theorem groupAlgebraImageStarSubalgebra_def (ρ : Representation ℂ G H) (hρ : IsUnitary ρ) :
    groupAlgebraImageStarSubalgebra ρ hρ = (groupAlgebraStarAlgHom ρ hρ).range := rfl

@[grind =] theorem mem_groupAlgebraImageStarSubalgebra_iff (ρ : Representation ℂ G H)
    (hρ : IsUnitary ρ) {T : H →L[ℂ] H} :
    T ∈ groupAlgebraImageStarSubalgebra ρ hρ ↔
      ∃ a : MonoidAlgebra ℂ G, groupAlgebraStarAlgHom ρ hρ a = T := Iff.rfl

/-- `T ∈ groupAlgebraImageStarSubalgebra ρ hρ` iff `(T : H →ₗ[ℂ] H) ∈ ρ.asAlgebraHom.range`. -/
theorem mem_groupAlgebraImageStarSubalgebra_iff_mem_range_asAlgebraHom
    (ρ : Representation ℂ G H) (hρ : IsUnitary ρ) {T : H →L[ℂ] H} :
    T ∈ groupAlgebraImageStarSubalgebra ρ hρ ↔ (T : H →ₗ[ℂ] H) ∈ ρ.asAlgebraHom.range := by
  constructor
  · rintro ⟨a, ha⟩; refine ⟨a, ?_⟩
    simpa [toLinearMap_groupAlgebraStarAlgHom] using congrArg ContinuousLinearMap.toLinearMap ha
  · rintro ⟨a, ha⟩; refine ⟨a, ContinuousLinearMap.coe_injective ?_⟩
    simpa [toLinearMap_groupAlgebraStarAlgHom] using ha

/-- `groupAlgebraImageStarSubalgebra ρ hρ` equals
`StarAlgebra.adjoin ℂ (Set.range hρ.toContRepresentation)`. -/
theorem groupAlgebraImageStarSubalgebra_eq_adjoin (ρ : Representation ℂ G H) (hρ : IsUnitary ρ) :
    groupAlgebraImageStarSubalgebra ρ hρ =
      StarAlgebra.adjoin ℂ (Set.range hρ.toContRepresentation) :=
  PaperLib.ContRepresentation.IsUnitary.groupAlgebraImageStarSubalgebra_eq_adjoin
    hρ.isUnitary_toContRepresentation

/-- The equivariant commutant `End_G(H)` of a unitary representation `ρ : Representation ℂ G H`. -/
@[expose] noncomputable def commutantStarSubalgebra (ρ : Representation ℂ G H) (hρ : IsUnitary ρ) :
    StarSubalgebra ℂ (H →L[ℂ] H) :=
  PaperLib.ContRepresentation.commutantStarSubalgebra hρ.toContRepresentation
    hρ.isUnitary_toContRepresentation

theorem commutantStarSubalgebra_def (ρ : Representation ℂ G H) (hρ : IsUnitary ρ) :
    commutantStarSubalgebra ρ hρ =
      PaperLib.ContRepresentation.commutantStarSubalgebra hρ.toContRepresentation
        hρ.isUnitary_toContRepresentation := rfl

@[grind =] theorem mem_commutantStarSubalgebra_iff (ρ : Representation ℂ G H)
    (hρ : IsUnitary ρ) {A : H →L[ℂ] H} :
    A ∈ commutantStarSubalgebra ρ hρ ↔ ∀ (g : G) (v : H), A (ρ g v) = ρ g (A v) := by
  rw [commutantStarSubalgebra_def,
    PaperLib.ContRepresentation.mem_commutantStarSubalgebra_iff_apply]
  simp

theorem mem_commutantStarSubalgebra_iff_mem_commutant (ρ : Representation ℂ G H)
    (hρ : IsUnitary ρ) {A : H →L[ℂ] H} :
    A ∈ commutantStarSubalgebra ρ hρ ↔ A ∈ hρ.toContRepresentation.commutant := Iff.rfl

/-- Membership in `commutantStarSubalgebra ρ hρ` matches `ρ.endSubalgebra`. -/
theorem mem_commutantStarSubalgebra_iff_mem_endSubalgebra (ρ : Representation ℂ G H)
    (hρ : IsUnitary ρ) {A : H →L[ℂ] H} :
    A ∈ commutantStarSubalgebra ρ hρ ↔ (A : H →ₗ[ℂ] H) ∈ ρ.endSubalgebra := by
  rw [mem_commutantStarSubalgebra_iff, _root_.Representation.mem_endSubalgebra_iff_apply]; rfl

/-- **First commutant theorem**: `StarSubalgebra.centralizer ℂ (groupAlgebraImageStarSubalgebra ρ
hρ)` equals `commutantStarSubalgebra ρ hρ`. -/
theorem centralizer_groupAlgebraImageStarSubalgebra (ρ : Representation ℂ G H)
    (hρ : IsUnitary ρ) :
    StarSubalgebra.centralizer ℂ (groupAlgebraImageStarSubalgebra ρ hρ : Set (H →L[ℂ] H)) =
      commutantStarSubalgebra ρ hρ :=
  PaperLib.ContRepresentation.centralizer_groupAlgebraImageStarSubalgebra
    hρ.toContRepresentation hρ.isUnitary_toContRepresentation
end StarSubalgebras

section FiniteDimAlgebras
variable {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H]

/-- Over finite-dimensional `H`, `LinearMap.toContinuousLinearMap` identifies `ρ.endSubalgebra`
with `commutantStarSubalgebra ρ hρ`. -/
@[expose] noncomputable def endSubalgebraAlgEquivCommutantStarSubalgebra
    (ρ : Representation ℂ G H) (hρ : IsUnitary ρ) :
    ρ.endSubalgebra ≃ₐ[ℂ] (commutantStarSubalgebra ρ hρ) where
  toFun f := ⟨LinearMap.toContinuousLinearMap f.1,
    (mem_commutantStarSubalgebra_iff_mem_endSubalgebra ρ hρ).mpr f.2⟩
  invFun A := ⟨(A : H →L[ℂ] H).toLinearMap,
    (mem_commutantStarSubalgebra_iff_mem_endSubalgebra ρ hρ).mp A.2⟩
  left_inv _ := rfl
  right_inv _ := Subtype.ext (ContinuousLinearMap.coe_injective rfl)
  map_mul' _ _ := Subtype.ext (ContinuousLinearMap.coe_injective rfl)
  map_add' _ _ := Subtype.ext (ContinuousLinearMap.coe_injective rfl)
  commutes' _ := Subtype.ext (ContinuousLinearMap.coe_injective rfl)

theorem endSubalgebraAlgEquivCommutantStarSubalgebra_def (ρ : Representation ℂ G H)
    (hρ : IsUnitary ρ) (f : ρ.endSubalgebra) :
    (endSubalgebraAlgEquivCommutantStarSubalgebra ρ hρ f : H →L[ℂ] H) =
      LinearMap.toContinuousLinearMap f.1 := rfl

@[simp, grind =] theorem coe_endSubalgebraAlgEquivCommutantStarSubalgebra_apply
    (ρ : Representation ℂ G H) (hρ : IsUnitary ρ) (f : ρ.endSubalgebra) (v : H) :
    (endSubalgebraAlgEquivCommutantStarSubalgebra ρ hρ f : H →L[ℂ] H) v = f.1 v := rfl

@[simp, grind =] theorem coe_endSubalgebraAlgEquivCommutantStarSubalgebra_symm_apply
    (ρ : Representation ℂ G H) (hρ : IsUnitary ρ) (A : commutantStarSubalgebra ρ hρ) (v : H) :
    ((endSubalgebraAlgEquivCommutantStarSubalgebra ρ hρ).symm A : Module.End ℂ H) v =
      (A : H →L[ℂ] H) v := rfl

/-- Dimension equality between `commutantStarSubalgebra ρ hρ` and `ρ.endSubalgebra`. -/
theorem finrank_commutantStarSubalgebra (ρ : Representation ℂ G H) (hρ : IsUnitary ρ) :
    Module.finrank ℂ (commutantStarSubalgebra ρ hρ) = Module.finrank ℂ ρ.endSubalgebra :=
  (endSubalgebraAlgEquivCommutantStarSubalgebra ρ hρ).toLinearEquiv.finrank_eq.symm

/-- Dimension equality between `groupAlgebraImageStarSubalgebra ρ hρ` and
`ρ.asAlgebraHom.range`. -/
theorem finrank_groupAlgebraImageStarSubalgebra (ρ : Representation ℂ G H) (hρ : IsUnitary ρ) :
    Module.finrank ℂ (groupAlgebraImageStarSubalgebra ρ hρ) =
      Module.finrank ℂ ρ.asAlgebraHom.range := by
  let e : ρ.asAlgebraHom.range ≃ₗ[ℂ] (groupAlgebraImageStarSubalgebra ρ hρ) :=
    { toFun f := ⟨LinearMap.toContinuousLinearMap f.1,
        (mem_groupAlgebraImageStarSubalgebra_iff_mem_range_asAlgebraHom ρ hρ).mpr f.2⟩
      invFun A := ⟨(A : H →L[ℂ] H).toLinearMap,
        (mem_groupAlgebraImageStarSubalgebra_iff_mem_range_asAlgebraHom ρ hρ).mp A.2⟩
      left_inv _ := rfl
      right_inv _ := Subtype.ext (ContinuousLinearMap.coe_injective rfl)
      map_add' _ _ := Subtype.ext (ContinuousLinearMap.coe_injective rfl)
      map_smul' _ _ := Subtype.ext (ContinuousLinearMap.coe_injective rfl) }
  exact e.finrank_eq.symm
end FiniteDimAlgebras
end Representation

/-! ### Section 4: Finite-Dimensional Double Commutant and Generator Recovery -/

namespace ContRepresentation
section DoubleCommutant
open _root_.ContRepresentation (mem_bicommutant_iff)
variable {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H]

/-- **Finite-dimensional unitary double commutant theorem** for continuous representations:
`StarSubalgebra.centralizer ℂ (commutantStarSubalgebra π hπ) =`
`IsUnitary.groupAlgebraImageStarSubalgebra hπ`. -/
theorem centralizer_commutantStarSubalgebra (π : ContRepresentation ℂ G H) (hπ : π.IsUnitary) :
    StarSubalgebra.centralizer ℂ (commutantStarSubalgebra π hπ : Set (H →L[ℂ] H)) =
      IsUnitary.groupAlgebraImageStarSubalgebra hπ := by
  have h1 := StarSubalgebra.centralizer_centralizer_of_finiteDimensional
    (IsUnitary.groupAlgebraImageStarSubalgebra hπ)
  have h2 : (commutantStarSubalgebra π hπ : Set (H →L[ℂ] H)) =
      (IsUnitary.groupAlgebraImageStarSubalgebra hπ : Set (H →L[ℂ] H)).centralizer := by
    rw [← centralizer_groupAlgebraImageStarSubalgebra π hπ, StarSubalgebra.coe_centralizer,
      StarMemClass.star_coe_eq, Set.union_self]
  apply SetLike.coe_injective
  rw [StarSubalgebra.coe_centralizer, StarMemClass.star_coe_eq, Set.union_self, h2, h1]

/-- `π.bicommutant` equals `IsUnitary.groupAlgebraImageStarSubalgebra hπ` in finite dimension. -/
theorem bicommutant_eq_groupAlgebraImageStarSubalgebra (π : ContRepresentation ℂ G H)
    (hπ : π.IsUnitary) :
    π.bicommutant = (IsUnitary.groupAlgebraImageStarSubalgebra hπ : Set (H →L[ℂ] H)) := by
  ext T; rw [mem_bicommutant_iff, ← centralizer_commutantStarSubalgebra π hπ,
    SetLike.mem_coe, StarSubalgebra.mem_centralizer_iff]
  exact ⟨fun h A hA ↦ ⟨(h A hA).symm, (h (star A) (star_mem hA)).symm⟩,
    fun h A hA ↦ (h A hA).1.symm⟩
end DoubleCommutant
end ContRepresentation

namespace Representation
section DoubleCommutantAndRecovery
variable {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Any set `S ⊆ commutantStarSubalgebra ρ hρ` has centralizer containing
`groupAlgebraImageStarSubalgebra ρ hρ`. -/
theorem groupAlgebraImageStarSubalgebra_le_centralizer (ρ : Representation ℂ G H)
    (hρ : IsUnitary ρ) {S : Set (H →L[ℂ] H)} (hS : S ⊆ commutantStarSubalgebra ρ hρ) :
    groupAlgebraImageStarSubalgebra ρ hρ ≤ StarSubalgebra.centralizer ℂ S := by
  intro T hT; rw [StarSubalgebra.mem_centralizer_iff]; intro O hO
  have hO' : O ∈ StarSubalgebra.centralizer ℂ
      (groupAlgebraImageStarSubalgebra ρ hρ : Set (H →L[ℂ] H)) := by
    rw [centralizer_groupAlgebraImageStarSubalgebra]; exact hS hO
  have hOs' : star O ∈ StarSubalgebra.centralizer ℂ
      (groupAlgebraImageStarSubalgebra ρ hρ : Set (H →L[ℂ] H)) := by
    rw [centralizer_groupAlgebraImageStarSubalgebra]; exact star_mem (hS hO)
  rw [StarSubalgebra.mem_centralizer_iff] at hO' hOs'
  exact ⟨(hO' T hT).1.symm, (hOs' T hT).1.symm⟩

section FiniteDimensional
variable [FiniteDimensional ℂ H]

/-- **Finite-dimensional unitary double commutant theorem**:
`StarSubalgebra.centralizer ℂ (commutantStarSubalgebra ρ hρ) =`
`groupAlgebraImageStarSubalgebra ρ hρ`. -/
theorem centralizer_commutantStarSubalgebra (ρ : Representation ℂ G H) (hρ : IsUnitary ρ) :
    StarSubalgebra.centralizer ℂ (commutantStarSubalgebra ρ hρ : Set (H →L[ℂ] H)) =
      groupAlgebraImageStarSubalgebra ρ hρ :=
  PaperLib.ContRepresentation.centralizer_commutantStarSubalgebra hρ.toContRepresentation
    hρ.isUnitary_toContRepresentation

/-- Algebraic finite-dimensional double commutant inside `Module.End ℂ H`:
`Subalgebra.centralizer ℂ ρ.endSubalgebra = ρ.asAlgebraHom.range`. -/
theorem centralizer_endSubalgebra_eq_range_asAlgebraHom (ρ : Representation ℂ G H)
    (hρ : IsUnitary ρ) :
    Subalgebra.centralizer ℂ (ρ.endSubalgebra : Set (Module.End ℂ H)) = ρ.asAlgebraHom.range := by
  ext f; rw [Subalgebra.mem_centralizer_iff]; constructor
  · intro hf
    have hmem : LinearMap.toContinuousLinearMap f ∈
        StarSubalgebra.centralizer ℂ (commutantStarSubalgebra ρ hρ : Set (H →L[ℂ] H)) := by
      rw [StarSubalgebra.mem_centralizer_iff]; intro A hA
      exact ⟨ContinuousLinearMap.coe_injective
        (hf _ ((mem_commutantStarSubalgebra_iff_mem_endSubalgebra ρ hρ).mp hA)),
        ContinuousLinearMap.coe_injective
          (hf _ ((mem_commutantStarSubalgebra_iff_mem_endSubalgebra ρ hρ).mp (star_mem hA)))⟩
    rwa [centralizer_commutantStarSubalgebra,
      mem_groupAlgebraImageStarSubalgebra_iff_mem_range_asAlgebraHom] at hmem
  · intro hf g hg
    have hf' : LinearMap.toContinuousLinearMap f ∈ groupAlgebraImageStarSubalgebra ρ hρ :=
      (mem_groupAlgebraImageStarSubalgebra_iff_mem_range_asAlgebraHom ρ hρ).mpr hf
    have hg' : LinearMap.toContinuousLinearMap g ∈ commutantStarSubalgebra ρ hρ :=
      (mem_commutantStarSubalgebra_iff_mem_endSubalgebra ρ hρ).mpr hg
    rw [← centralizer_groupAlgebraImageStarSubalgebra, StarSubalgebra.mem_centralizer_iff] at hg'
    exact congrArg ContinuousLinearMap.toLinearMap (hg' _ hf').1.symm

/-- `groupAlgebraImageStarSubalgebra ρ hρ` promoted to `VonNeumannAlgebra H` equals
`VonNeumannAlgebra.adjoin (Set.range hρ.toContRepresentation)`. -/
theorem toVonNeumannAlgebra_groupAlgebraImageStarSubalgebra_eq_adjoin
    (ρ : Representation ℂ G H) (hρ : IsUnitary ρ) :
    (groupAlgebraImageStarSubalgebra ρ hρ).toVonNeumannAlgebraOfFiniteDimensional =
      VonNeumannAlgebra.adjoin (Set.range hρ.toContRepresentation) := by
  apply VonNeumannAlgebra.ext; intro T
  rw [← VonNeumannAlgebra.adjoin_starAlgebraAdjoin, ← groupAlgebraImageStarSubalgebra_eq_adjoin,
    StarSubalgebra.mem_toVonNeumannAlgebraOfFiniteDimensional, ← SetLike.mem_coe,
    ← SetLike.mem_coe,
    VonNeumannAlgebra.coe_adjoin_of_star_subset (StarMemClass.star_coe_eq _).subset,
    StarSubalgebra.centralizer_centralizer_of_finiteDimensional]

/-- The `VonNeumannAlgebra` commutant of `groupAlgebraImageStarSubalgebra ρ hρ` is
`commutantStarSubalgebra ρ hρ`. -/
theorem toVonNeumannAlgebra_groupAlgebraImageStarSubalgebra_commutant
    (ρ : Representation ℂ G H) (hρ : IsUnitary ρ) :
    (groupAlgebraImageStarSubalgebra ρ hρ).toVonNeumannAlgebraOfFiniteDimensional.commutant =
      (commutantStarSubalgebra ρ hρ).toVonNeumannAlgebraOfFiniteDimensional := by
  apply VonNeumannAlgebra.ext; intro A
  rw [VonNeumannAlgebra.mem_commutant_iff,
    StarSubalgebra.mem_toVonNeumannAlgebraOfFiniteDimensional,
    ← centralizer_groupAlgebraImageStarSubalgebra ρ hρ, StarSubalgebra.mem_centralizer_iff]
  refine ⟨fun h T hT ↦ ⟨h T ?_, h (star T) ?_⟩, fun h T hT ↦ (h T ?_).1⟩ <;>
    simpa [StarSubalgebra.mem_toVonNeumannAlgebraOfFiniteDimensional] using
      (by first | exact hT | exact star_mem hT)

/-- Dimension lower bound for any equivariant subset `S ⊆ commutantStarSubalgebra ρ hρ`. -/
theorem finrank_groupAlgebraImageStarSubalgebra_le_centralizer (ρ : Representation ℂ G H)
    (hρ : IsUnitary ρ) {S : Set (H →L[ℂ] H)} (hS : S ⊆ commutantStarSubalgebra ρ hρ) :
    Module.finrank ℂ (groupAlgebraImageStarSubalgebra ρ hρ) ≤
      Module.finrank ℂ (StarSubalgebra.centralizer ℂ S) :=
  Submodule.finrank_mono
    (show (groupAlgebraImageStarSubalgebra ρ hρ).toSubalgebra.toSubmodule ≤
      (StarSubalgebra.centralizer ℂ S).toSubalgebra.toSubmodule from
      groupAlgebraImageStarSubalgebra_le_centralizer ρ hρ hS)

/-- **Generator recovery theorem**: if `StarAlgebra.adjoin ℂ S = commutantStarSubalgebra ρ hρ`,
then `StarSubalgebra.centralizer ℂ S = groupAlgebraImageStarSubalgebra ρ hρ`. -/
theorem centralizer_eq_groupAlgebraImageStarSubalgebra_of_adjoin (ρ : Representation ℂ G H)
    (hρ : IsUnitary ρ) {S : Set (H →L[ℂ] H)}
    (hgen : StarAlgebra.adjoin ℂ S = commutantStarSubalgebra ρ hρ) :
    StarSubalgebra.centralizer ℂ S = groupAlgebraImageStarSubalgebra ρ hρ := by
  rw [← PaperLib.StarSubalgebra.centralizer_starAlgebraAdjoin, hgen,
    centralizer_commutantStarSubalgebra]

/-- **Hermitian generator recovery corollary**: if every operator in `S` is self-adjoint and
`Algebra.adjoin ℂ S = (commutantStarSubalgebra ρ hρ).toSubalgebra`, then
`StarSubalgebra.centralizer ℂ S = groupAlgebraImageStarSubalgebra ρ hρ` and
`S.centralizer = groupAlgebraImageStarSubalgebra ρ hρ`. -/
theorem centralizer_eq_groupAlgebraImageStarSubalgebra_of_isSelfAdjoint
    (ρ : Representation ℂ G H) (hρ : IsUnitary ρ) {S : Set (H →L[ℂ] H)}
    (hsa : ∀ O ∈ S, IsSelfAdjoint O)
    (hgen : Algebra.adjoin ℂ S = (commutantStarSubalgebra ρ hρ).toSubalgebra) :
    StarSubalgebra.centralizer ℂ S = groupAlgebraImageStarSubalgebra ρ hρ ∧
      S.centralizer = (groupAlgebraImageStarSubalgebra ρ hρ : Set (H →L[ℂ] H)) := by
  have hpair := PaperLib.StarSubalgebra.centralizer_eq_of_isSelfAdjoint (R := ℂ) hsa
  have hcent := centralizer_eq_groupAlgebraImageStarSubalgebra_of_adjoin ρ hρ
    (StarSubalgebra.toSubalgebra_injective (hpair.2.trans hgen))
  refine ⟨hcent, ?_⟩
  have hsub := congrArg (fun T : Subalgebra ℂ (H →L[ℂ] H) ↦ (T : Set (H →L[ℂ] H))) hpair.1
  simp only [StarSubalgebra.coe_toSubalgebra, Subalgebra.coe_centralizer] at hsub
  rw [← hsub, hcent]

/-- **Hermitian-slice recovery**: when `StarAlgebra.adjoin ℂ S = commutantStarSubalgebra ρ hρ`,
the self-adjoint operators commuting with `S` coincide with those in
`groupAlgebraImageStarSubalgebra ρ hρ` (both in `IsSelfAdjoint` and `B† = B` forms). -/
theorem selfAdjoint_centralizer_eq_of_adjoin (ρ : Representation ℂ G H) (hρ : IsUnitary ρ)
    {S : Set (H →L[ℂ] H)} (hgen : StarAlgebra.adjoin ℂ S = commutantStarSubalgebra ρ hρ) :
    {B : H →L[ℂ] H | IsSelfAdjoint B ∧ ∀ O ∈ S, Commute B O} =
        {B : H →L[ℂ] H | IsSelfAdjoint B ∧ B ∈ groupAlgebraImageStarSubalgebra ρ hρ} ∧
      {B : H →L[ℂ] H | B† = B ∧ ∀ O ∈ S, Commute B O} =
        {B : H →L[ℂ] H | B† = B ∧ B ∈ groupAlgebraImageStarSubalgebra ρ hρ} := by
  have h1 : {B : H →L[ℂ] H | IsSelfAdjoint B ∧ ∀ O ∈ S, Commute B O} =
      {B : H →L[ℂ] H | IsSelfAdjoint B ∧ B ∈ groupAlgebraImageStarSubalgebra ρ hρ} := by
    ext B; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq,
      ← centralizer_eq_groupAlgebraImageStarSubalgebra_of_adjoin ρ hρ hgen,
      StarSubalgebra.mem_centralizer_iff]
    refine ⟨fun ⟨hB, hcomm⟩ ↦ ⟨hB, fun O hO ↦ ⟨(hcomm O hO).symm, ?_⟩⟩,
      fun ⟨hB, hcent⟩ ↦ ⟨hB, fun O hO ↦ (hcent O hO).1.symm⟩⟩
    simpa [star_mul, hB.star_eq] using congrArg star (hcomm O hO)
  exact ⟨h1, by simpa only [ContinuousLinearMap.isSelfAdjoint_iff'] using h1⟩

/-- **Ambient center preservation**: when `StarAlgebra.adjoin ℂ S = commutantStarSubalgebra ρ hρ`,
the centers of `StarSubalgebra.centralizer ℂ S` and `commutantStarSubalgebra ρ hρ` have equal
images in `H →L[ℂ] H`. -/
theorem map_center_centralizer_eq_commutantStarSubalgebra_of_adjoin
    (ρ : Representation ℂ G H) (hρ : IsUnitary ρ) {S : Set (H →L[ℂ] H)}
    (hgen : StarAlgebra.adjoin ℂ S = commutantStarSubalgebra ρ hρ) :
    (Subalgebra.center ℂ (StarSubalgebra.centralizer ℂ S)).map
        (StarSubalgebra.centralizer ℂ S).toSubalgebra.val =
      (Subalgebra.center ℂ (commutantStarSubalgebra ρ hρ)).map
        (commutantStarSubalgebra ρ hρ).toSubalgebra.val := by
  rw [PaperLib.StarSubalgebra.map_center_eq_inf_centralizer,
    PaperLib.StarSubalgebra.map_center_eq_inf_centralizer,
    centralizer_eq_groupAlgebraImageStarSubalgebra_of_adjoin ρ hρ hgen,
    centralizer_groupAlgebraImageStarSubalgebra, centralizer_commutantStarSubalgebra, inf_comm]

/-- **Von Neumann center preservation**: when `StarAlgebra.adjoin ℂ S =
commutantStarSubalgebra ρ hρ`, the von Neumann centers of `StarSubalgebra.centralizer ℂ S` and
`commutantStarSubalgebra ρ hρ` coincide. -/
theorem vnaCenter_centralizer_eq_commutantStarSubalgebra_of_adjoin
    (ρ : Representation ℂ G H) (hρ : IsUnitary ρ) {S : Set (H →L[ℂ] H)}
    (hgen : StarAlgebra.adjoin ℂ S = commutantStarSubalgebra ρ hρ) :
    (StarSubalgebra.centralizer ℂ S).toVonNeumannAlgebraOfFiniteDimensional.center =
      (commutantStarSubalgebra ρ hρ).toVonNeumannAlgebraOfFiniteDimensional.center := by
  have h1 := centralizer_eq_groupAlgebraImageStarSubalgebra_of_adjoin ρ hρ hgen
  have hVNA : (StarSubalgebra.centralizer ℂ S).toVonNeumannAlgebraOfFiniteDimensional =
      (groupAlgebraImageStarSubalgebra ρ hρ).toVonNeumannAlgebraOfFiniteDimensional :=
    VonNeumannAlgebra.ext fun x ↦ by
      rw [StarSubalgebra.mem_toVonNeumannAlgebraOfFiniteDimensional,
        StarSubalgebra.mem_toVonNeumannAlgebraOfFiniteDimensional, h1]
  rw [hVNA, ← toVonNeumannAlgebra_groupAlgebraImageStarSubalgebra_commutant ρ hρ,
    VonNeumannAlgebra.center_commutant]

/-- **Detectability converse (commutant equality)**: for `S ⊆ commutantStarSubalgebra ρ hρ`,
equal `finrank` with `groupAlgebraImageStarSubalgebra ρ hρ` holds iff
`StarSubalgebra.centralizer ℂ S = groupAlgebraImageStarSubalgebra ρ hρ`. -/
theorem finrank_centralizer_eq_iff_centralizer_eq (ρ : Representation ℂ G H) (hρ : IsUnitary ρ)
    {S : Set (H →L[ℂ] H)} (hS : S ⊆ commutantStarSubalgebra ρ hρ) :
    Module.finrank ℂ (StarSubalgebra.centralizer ℂ S) =
        Module.finrank ℂ (groupAlgebraImageStarSubalgebra ρ hρ) ↔
      StarSubalgebra.centralizer ℂ S = groupAlgebraImageStarSubalgebra ρ hρ := by
  refine ⟨fun hfin ↦ ?_, fun heq ↦ by rw [heq]⟩
  have hle : (groupAlgebraImageStarSubalgebra ρ hρ).toSubalgebra.toSubmodule ≤
      (StarSubalgebra.centralizer ℂ S).toSubalgebra.toSubmodule :=
    groupAlgebraImageStarSubalgebra_le_centralizer ρ hρ hS
  exact SetLike.ext' (congrArg SetLike.coe (Submodule.eq_of_le_of_finrank_eq hle hfin.symm)).symm

/-- **Generation equivalence**: in finite dimension, `StarSubalgebra.centralizer ℂ S =
groupAlgebraImageStarSubalgebra ρ hρ` iff `StarAlgebra.adjoin ℂ S = commutantStarSubalgebra ρ hρ`.
-/
theorem centralizer_eq_iff_adjoin_eq (ρ : Representation ℂ G H) (hρ : IsUnitary ρ)
    {S : Set (H →L[ℂ] H)} :
    StarSubalgebra.centralizer ℂ S = groupAlgebraImageStarSubalgebra ρ hρ ↔
      StarAlgebra.adjoin ℂ S = commutantStarSubalgebra ρ hρ := by
  refine ⟨fun hcent ↦ ?_, centralizer_eq_groupAlgebraImageStarSubalgebra_of_adjoin ρ hρ⟩
  apply SetLike.coe_injective
  have h1 := StarSubalgebra.centralizer_centralizer_of_finiteDimensional (StarAlgebra.adjoin ℂ S)
  have h2 : ((StarAlgebra.adjoin ℂ S : StarSubalgebra ℂ (H →L[ℂ] H)) :
      Set (H →L[ℂ] H)).centralizer = (StarSubalgebra.centralizer ℂ S : Set (H →L[ℂ] H)) := by
    have hc := congrArg (fun M : StarSubalgebra ℂ (H →L[ℂ] H) ↦ (M : Set (H →L[ℂ] H)))
      (PaperLib.StarSubalgebra.centralizer_starAlgebraAdjoin (R := ℂ) S)
    rw [StarSubalgebra.coe_centralizer, StarMemClass.star_coe_eq, Set.union_self] at hc
    rw [hc, StarSubalgebra.coe_centralizer]
  have hc2 := congrArg (fun M : StarSubalgebra ℂ (H →L[ℂ] H) ↦ (M : Set (H →L[ℂ] H)))
    (centralizer_groupAlgebraImageStarSubalgebra ρ hρ)
  rw [StarSubalgebra.coe_centralizer, StarMemClass.star_coe_eq, Set.union_self] at hc2
  rw [← h1, h2, hcent, hc2]

/-- **Detectability equivalence (dimension vs generation)** for
`S ⊆ commutantStarSubalgebra ρ hρ`. -/
theorem finrank_centralizer_eq_iff_adjoin_eq (ρ : Representation ℂ G H) (hρ : IsUnitary ρ)
    {S : Set (H →L[ℂ] H)} (hS : S ⊆ commutantStarSubalgebra ρ hρ) :
    Module.finrank ℂ (StarSubalgebra.centralizer ℂ S) =
        Module.finrank ℂ (groupAlgebraImageStarSubalgebra ρ hρ) ↔
      StarAlgebra.adjoin ℂ S = commutantStarSubalgebra ρ hρ :=
  (finrank_centralizer_eq_iff_centralizer_eq ρ hρ hS).trans (centralizer_eq_iff_adjoin_eq ρ hρ)

/-- **Strict-gap detectability** for `S ⊆ commutantStarSubalgebra ρ hρ`: strictly larger
centralizer dimension holds iff `StarAlgebra.adjoin ℂ S < commutantStarSubalgebra ρ hρ`. -/
theorem finrank_lt_centralizer_iff_adjoin_lt (ρ : Representation ℂ G H) (hρ : IsUnitary ρ)
    {S : Set (H →L[ℂ] H)} (hS : S ⊆ commutantStarSubalgebra ρ hρ) :
    Module.finrank ℂ (groupAlgebraImageStarSubalgebra ρ hρ) <
        Module.finrank ℂ (StarSubalgebra.centralizer ℂ S) ↔
      StarAlgebra.adjoin ℂ S < commutantStarSubalgebra ρ hρ := by
  have hle_fin := finrank_groupAlgebraImageStarSubalgebra_le_centralizer ρ hρ hS
  have hle_adj : StarAlgebra.adjoin ℂ S ≤ commutantStarSubalgebra ρ hρ := StarAlgebra.adjoin_le hS
  rw [lt_iff_le_and_ne, lt_iff_le_and_ne, and_iff_right hle_fin, and_iff_right hle_adj]
  exact not_congr (eq_comm.trans (finrank_centralizer_eq_iff_adjoin_eq ρ hρ hS))

end FiniteDimensional
end DoubleCommutantAndRecovery
end Representation

/-! ### Section 5: Concrete `[Nontrivial]` Witnesses for `S₃` on `EuclideanSpace ℂ (Fin 3)` -/

namespace Representation
section PermThreeWitnesses

/-- Coordinate permutation representation of `Equiv.Perm (Fin 3)` on `EuclideanSpace ℂ (Fin 3)`.
-/
@[expose] def permEuclideanThree :
    Representation ℂ (Equiv.Perm (Fin 3)) (EuclideanSpace ℂ (Fin 3)) where
  toFun σ :=
    { toFun v := WithLp.toLp 2 fun i ↦ v.ofLp (σ⁻¹ i)
      map_add' _ _ := rfl, map_smul' _ _ := rfl }
  map_one' := by
    ext v i; change v.ofLp ((1 : Equiv.Perm (Fin 3))⁻¹ i) = v.ofLp i; rw [inv_one]; rfl
  map_mul' σ τ := by
    ext v i; change v.ofLp ((σ * τ)⁻¹ i) = v.ofLp (τ⁻¹ (σ⁻¹ i)); rw [mul_inv_rev]; rfl

theorem permEuclideanThree_def (σ : Equiv.Perm (Fin 3)) (v : EuclideanSpace ℂ (Fin 3)) :
    permEuclideanThree σ v = WithLp.toLp 2 fun i ↦ v.ofLp (σ⁻¹ i) := rfl

@[simp, grind =] theorem permEuclideanThree_apply_ofLp (σ : Equiv.Perm (Fin 3))
    (v : EuclideanSpace ℂ (Fin 3)) (i : Fin 3) :
    (permEuclideanThree σ v).ofLp i = v.ofLp (σ⁻¹ i) := rfl

/-- The coordinate permutation representation `permEuclideanThree` is unitary. -/
theorem isUnitary_permEuclideanThree : IsUnitary permEuclideanThree := fun σ v w ↦ by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, permEuclideanThree_apply_ofLp,
    Pi.star_apply]
  exact Fintype.sum_equiv (σ⁻¹ : Fin 3 ≃ Fin 3) _ _ fun _ ↦ rfl

/-- The all-ones averaging operator `(O₀ v)_i = ∑ j, v_j` on `EuclideanSpace ℂ (Fin 3)`. -/
@[expose] noncomputable def allOnesEuclideanThree :
    EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun v := WithLp.toLp 2 fun _ ↦ ∑ j : Fin 3, v.ofLp j
      map_add' u v := by ext i; simp [Finset.sum_add_distrib]
      map_smul' c v := by ext i; simp [Finset.mul_sum] }

theorem allOnesEuclideanThree_def (v : EuclideanSpace ℂ (Fin 3)) :
    allOnesEuclideanThree v = WithLp.toLp 2 fun _ ↦ ∑ j : Fin 3, v.ofLp j := rfl

@[simp, grind =] theorem allOnesEuclideanThree_apply_ofLp (v : EuclideanSpace ℂ (Fin 3))
    (i : Fin 3) : (allOnesEuclideanThree v).ofLp i = ∑ j : Fin 3, v.ofLp j := rfl

/-- The all-ones operator `allOnesEuclideanThree` is self-adjoint (Hermitian). -/
theorem isSelfAdjoint_allOnesEuclideanThree : IsSelfAdjoint allOnesEuclideanThree := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro u v
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ContinuousLinearMap.coe_coe,
    allOnesEuclideanThree_apply_ofLp, Pi.star_apply, star_sum, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- `allOnesEuclideanThree` lies in the equivariant commutant of `permEuclideanThree`. -/
theorem allOnesEuclideanThree_mem_commutantStarSubalgebra :
    allOnesEuclideanThree ∈
      commutantStarSubalgebra permEuclideanThree isUnitary_permEuclideanThree := by
  rw [mem_commutantStarSubalgebra_iff]; intro σ v; ext i
  simp only [allOnesEuclideanThree_apply_ofLp, permEuclideanThree_apply_ofLp]
  exact Fintype.sum_equiv (σ⁻¹ : Fin 3 ≃ Fin 3) _ _ fun _ ↦ rfl

private def basisVec3 (k : Fin 3) : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 (Pi.single k 1)

@[simp] private lemma basisVec3_ofLp (k i : Fin 3) :
    (basisVec3 k).ofLp i = if i = k then 1 else 0 := by simp [basisVec3, eq_comm]

private lemma permEuclideanThree_basisVec3 (σ : Equiv.Perm (Fin 3)) (k : Fin 3) :
    permEuclideanThree σ (basisVec3 k) = basisVec3 (σ k) := by
  ext i; rw [permEuclideanThree_apply_ofLp, basisVec3_ofLp, basisVec3_ofLp]
  change (if σ.symm i = k then (1 : ℂ) else 0) = if i = σ k then 1 else 0; simp [σ.symm_apply_eq]

/-- Full operator space on `EuclideanSpace ℂ (Fin 3)` has complex dimension `9`. -/
theorem finrank_clm_euclideanThree :
    Module.finrank ℂ (EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)) = 9 := by
  have h1 : Module.finrank ℂ (EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)) =
      Module.finrank ℂ (EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)) :=
    (Module.End.toContinuousLinearMap (EuclideanSpace ℂ (Fin 3))).toLinearEquiv.finrank_eq
  rw [← h1, Module.finrank_linearMap, finrank_euclideanSpace_fin]

/-- Exact description of `commutantStarSubalgebra permEuclideanThree`: every `S₃`-equivariant
operator on `ℂ³` has the form `a • 1 + b • allOnesEuclideanThree`. -/
theorem mem_commutantStarSubalgebra_permEuclideanThree_iff
    {A : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)} :
    A ∈ commutantStarSubalgebra permEuclideanThree isUnitary_permEuclideanThree ↔
      ∃ a b : ℂ, A = a • 1 + b • allOnesEuclideanThree := by
  constructor
  · intro hA; rw [mem_commutantStarSubalgebra_iff] at hA
    let α : ℂ := (A (basisVec3 0)).ofLp 0; let β : ℂ := (A (basisVec3 0)).ofLp 1
    have hs12 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
    have hsi12 : (Equiv.swap (1 : Fin 3) 2)⁻¹ 2 = 1 := by decide
    have hs01 : Equiv.swap (0 : Fin 3) 1 0 = 1 := by decide
    have hs02 : Equiv.swap (0 : Fin 3) 2 0 = 2 := by decide
    have h12 : (A (basisVec3 0)).ofLp 2 = β := by
      simpa [permEuclideanThree_basisVec3, hs12, hsi12, β] using
        congrArg (fun w : EuclideanSpace ℂ (Fin 3) ↦ w.ofLp 2) (hA (Equiv.swap 1 2) (basisVec3 0))
    have h01 : A (basisVec3 1) = permEuclideanThree (Equiv.swap 0 1) (A (basisVec3 0)) := by
      simpa [permEuclideanThree_basisVec3, hs01] using hA (Equiv.swap 0 1) (basisVec3 0)
    have h02 : A (basisVec3 2) = permEuclideanThree (Equiv.swap 0 2) (A (basisVec3 0)) := by
      simpa [permEuclideanThree_basisVec3, hs02] using hA (Equiv.swap 0 2) (basisVec3 0)
    have hcol : ∀ k : Fin 3, A (basisVec3 k) =
        ((α - β) • (1 : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)) +
          β • allOnesEuclideanThree) (basisVec3 k) := fun k ↦ by
      ext i; fin_cases k <;> fin_cases i <;> simp [h01, h02, α, β, h12, Equiv.swap_apply_def]
    refine ⟨α - β, β, ContinuousLinearMap.ext fun v ↦ ?_⟩
    have hv : v = v.ofLp 0 • basisVec3 0 + v.ofLp 1 • basisVec3 1 + v.ofLp 2 • basisVec3 2 := by
      ext i; fin_cases i <;> simp
    rw [hv, map_add, map_add, map_smul, map_smul, map_smul, hcol 0, hcol 1, hcol 2]
    simp [map_add, map_smul]
  · rintro ⟨a, b, rfl⟩
    exact add_mem (SMulMemClass.smul_mem a (one_mem _))
      (SMulMemClass.smul_mem b allOnesEuclideanThree_mem_commutantStarSubalgebra)

/-- The equivariant commutant of `permEuclideanThree` has complex dimension `2`. -/
theorem finrank_commutantStarSubalgebra_permEuclideanThree :
    Module.finrank ℂ (commutantStarSubalgebra permEuclideanThree isUnitary_permEuclideanThree) =
      2 := by
  let b : Fin 2 → EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
    ![1, allOnesEuclideanThree]
  have hli : LinearIndependent ℂ b := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hsum : c 0 • (1 : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)) +
        c 1 • allOnesEuclideanThree = 0 := by simpa [Fin.sum_univ_two, b] using hc
    have h0 := congrArg (fun T : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) ↦
      (T (basisVec3 0)).ofLp 0) hsum
    have h1 := congrArg (fun T : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) ↦
      (T (basisVec3 0)).ofLp 1) hsum
    simp only [add_apply, smul_apply, one_apply_eq_self, basisVec3_ofLp,
      allOnesEuclideanThree_apply_ofLp, Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, zero_apply, PiLp.zero_apply] at h0 h1
    norm_num at h0 h1
    have hc0 : c 0 = 0 := by simpa [h1] using h0
    intro i; fin_cases i <;> simp [hc0, h1]
  have hspan : (commutantStarSubalgebra permEuclideanThree
      isUnitary_permEuclideanThree).toSubalgebra.toSubmodule =
      Submodule.span ℂ (Set.range b) := by
    refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
    · intro A hA; obtain ⟨x, y, rfl⟩ := mem_commutantStarSubalgebra_permEuclideanThree_iff.mp hA
      exact add_mem (Submodule.smul_mem _ x (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ y (Submodule.subset_span ⟨1, rfl⟩))
    · rintro _ ⟨i, rfl⟩; fin_cases i
      · exact one_mem (commutantStarSubalgebra permEuclideanThree isUnitary_permEuclideanThree)
      · exact allOnesEuclideanThree_mem_commutantStarSubalgebra
  change Module.finrank ℂ (commutantStarSubalgebra permEuclideanThree
    isUnitary_permEuclideanThree).toSubalgebra.toSubmodule = 2
  rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]

private lemma permFin3_cases : ∀ σ : Equiv.Perm (Fin 3),
    σ = 1 ∨ σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 0 2 ∨ σ = Equiv.swap 1 2 ∨
      σ = Equiv.swap 0 1 * Equiv.swap 1 2 ∨ σ = Equiv.swap 1 2 * Equiv.swap 0 1 := by decide

/-- The group `$*$`-algebra image of `permEuclideanThree` has complex dimension `5`. -/
theorem finrank_groupAlgebraImageStarSubalgebra_permEuclideanThree :
    Module.finrank ℂ
        (groupAlgebraImageStarSubalgebra permEuclideanThree isUnitary_permEuclideanThree) =
      5 := by
  let s : Fin 5 → Equiv.Perm (Fin 3) :=
    ![1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2, Equiv.swap 0 1 * Equiv.swap 1 2]
  let v : Fin 5 → (EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)) :=
    fun i ↦ permEuclideanThree (s i)
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hcoeff (k j : Fin 3) : ∑ i : Fin 5, c i * ((v i (basisVec3 k)).ofLp j) = 0 := by
      simpa [Finset.sum_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using
        congrArg (fun L : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3) ↦
          (L (basisVec3 k)).ofLp j) hc
    have h20 := hcoeff 0 2; have h11 := hcoeff 1 1; have h00 := hcoeff 0 0
    have h22 := hcoeff 2 2; have h10 := hcoeff 0 1
    simp only [Fin.sum_univ_five, v, permEuclideanThree_basisVec3, basisVec3_ofLp, s,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Equiv.Perm.one_apply,
      Equiv.Perm.mul_apply, Equiv.swap_apply_def] at h20 h11 h00 h22 h10
    norm_num at h20 h11 h00 h22 h10
    have hc2 : c 2 = 0 := h20; have hc0 : c 0 = 0 := by simpa [hc2] using h11
    have hc3 : c 3 = 0 := by simpa [hc0] using h00
    have hc1 : c 1 = 0 := by simpa [hc0] using h22
    have hc4 : c 4 = 0 := by simpa [hc1] using h10
    intro i; fin_cases i <;> simp [hc0, hc1, hc2, hc3, hc4]
  have hspan : Submodule.span ℂ (Set.range permEuclideanThree) =
      Submodule.span ℂ (Set.range v) := by
    refine le_antisymm (Submodule.span_le.mpr ?_)
      (Submodule.span_mono (Set.range_comp_subset_range s permEuclideanThree))
    rintro _ ⟨σ, rfl⟩; rcases permFin3_cases σ with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Submodule.subset_span ⟨0, rfl⟩
    · exact Submodule.subset_span ⟨1, rfl⟩
    · exact Submodule.subset_span ⟨2, rfl⟩
    · exact Submodule.subset_span ⟨3, rfl⟩
    · exact Submodule.subset_span ⟨4, rfl⟩
    · have hrel : permEuclideanThree (Equiv.swap 1 2 * Equiv.swap 0 1) =
          v 1 + v 2 + v 3 - v 0 - v 4 := by
        ext w j; fin_cases j <;> simp [v, s, Equiv.swap_apply_def] <;> abel
      rw [hrel]; exact sub_mem (sub_mem (add_mem (add_mem (Submodule.subset_span ⟨1, rfl⟩)
        (Submodule.subset_span ⟨2, rfl⟩)) (Submodule.subset_span ⟨3, rfl⟩))
        (Submodule.subset_span ⟨0, rfl⟩)) (Submodule.subset_span ⟨4, rfl⟩)
  rw [finrank_groupAlgebraImageStarSubalgebra]
  change Module.finrank ℂ (Subalgebra.toSubmodule permEuclideanThree.asAlgebraHom.range) = 5
  rw [Representation.toSubmodule_range_asAlgebraHom, hspan, finrank_span_eq_card hli,
    Fintype.card_fin]

private lemma isSelfAdjoint_singleton_allOnes :
    ∀ O ∈ ({allOnesEuclideanThree} :
      Set (EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3))), IsSelfAdjoint O := by
  rintro O rfl; exact isSelfAdjoint_allOnesEuclideanThree

/-- **Positive generating witness**: `allOnesEuclideanThree` generates
`commutantStarSubalgebra permEuclideanThree` both as a `$*$`-subalgebra and as a
`ℂ`-subalgebra. -/
theorem adjoin_allOnesEuclideanThree_eq_commutantStarSubalgebra :
    StarAlgebra.adjoin ℂ {allOnesEuclideanThree} =
        commutantStarSubalgebra permEuclideanThree isUnitary_permEuclideanThree ∧
      Algebra.adjoin ℂ {allOnesEuclideanThree} =
        (commutantStarSubalgebra permEuclideanThree isUnitary_permEuclideanThree).toSubalgebra := by
  have halg : Algebra.adjoin ℂ {allOnesEuclideanThree} =
      (commutantStarSubalgebra permEuclideanThree isUnitary_permEuclideanThree).toSubalgebra := by
    refine le_antisymm (Algebra.adjoin_le (Set.singleton_subset_iff.mpr
      allOnesEuclideanThree_mem_commutantStarSubalgebra)) fun A hA ↦ ?_
    obtain ⟨a, b, rfl⟩ := mem_commutantStarSubalgebra_permEuclideanThree_iff.mp hA
    exact add_mem (SMulMemClass.smul_mem a (one_mem _))
      (SMulMemClass.smul_mem b (Algebra.subset_adjoin rfl))
  exact ⟨StarSubalgebra.toSubalgebra_injective
    ((PaperLib.StarSubalgebra.centralizer_eq_of_isSelfAdjoint
      isSelfAdjoint_singleton_allOnes).2.trans halg), halg⟩

/-- **Positive witness commutant recovery**: the centralizer of `{allOnesEuclideanThree}` equals
`groupAlgebraImageStarSubalgebra permEuclideanThree` and has complex dimension `5`. -/
theorem centralizer_allOnesEuclideanThree_eq_groupAlgebraImage :
    StarSubalgebra.centralizer ℂ {allOnesEuclideanThree} =
        groupAlgebraImageStarSubalgebra permEuclideanThree isUnitary_permEuclideanThree ∧
      Set.centralizer {allOnesEuclideanThree} =
        (groupAlgebraImageStarSubalgebra permEuclideanThree isUnitary_permEuclideanThree :
          Set (EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3))) ∧
      Module.finrank ℂ (StarSubalgebra.centralizer ℂ {allOnesEuclideanThree}) = 5 := by
  have hrec := centralizer_eq_groupAlgebraImageStarSubalgebra_of_isSelfAdjoint
    permEuclideanThree isUnitary_permEuclideanThree isSelfAdjoint_singleton_allOnes
    adjoin_allOnesEuclideanThree_eq_commutantStarSubalgebra.2
  refine ⟨hrec.1, hrec.2, ?_⟩
  rw [hrec.1]; exact finrank_groupAlgebraImageStarSubalgebra_permEuclideanThree

/-- **Negative non-generating witness**: the scalar identity `1` fails to generate
`commutantStarSubalgebra permEuclideanThree`. -/
theorem adjoin_one_lt_commutantStarSubalgebra_permEuclideanThree :
    StarAlgebra.adjoin ℂ {(1 : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3))} <
      commutantStarSubalgebra permEuclideanThree isUnitary_permEuclideanThree := by
  refine lt_of_le_of_ne (StarAlgebra.adjoin_le (Set.singleton_subset_iff.mpr (one_mem _))) ?_
  intro heq
  have hmem : allOnesEuclideanThree ∈
      StarAlgebra.adjoin ℂ {(1 : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3))} :=
    heq ▸ allOnesEuclideanThree_mem_commutantStarSubalgebra
  have hbot : StarAlgebra.adjoin ℂ
      {(1 : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3))} = ⊥ :=
    le_antisymm (StarAlgebra.adjoin_le (Set.singleton_subset_iff.mpr (one_mem _))) bot_le
  rw [hbot, StarSubalgebra.mem_bot] at hmem
  obtain ⟨c, hc⟩ := hmem
  have h01 := congrArg (fun w : EuclideanSpace ℂ (Fin 3) ↦ w.ofLp 1)
    (DFunLike.congr_fun hc (basisVec3 0))
  simp [Algebra.algebraMap_eq_smul_one] at h01

/-- **Negative witness detectability gap**: `StarSubalgebra.centralizer ℂ {1} = ⊤` has
dimension `9 > 5 = finrank (groupAlgebraImageStarSubalgebra permEuclideanThree)`. -/
theorem finrank_groupAlgebraImage_lt_finrank_centralizer_one :
    StarSubalgebra.centralizer ℂ
        {(1 : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3))} = ⊤ ∧
      Module.finrank ℂ (StarSubalgebra.centralizer ℂ
        {(1 : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3))}) = 9 ∧
      Module.finrank ℂ
          (groupAlgebraImageStarSubalgebra permEuclideanThree isUnitary_permEuclideanThree) <
        Module.finrank ℂ (StarSubalgebra.centralizer ℂ
          {(1 : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3))}) := by
  have htop : StarSubalgebra.centralizer ℂ
      {(1 : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3))} = ⊤ := by
    ext B; simp [StarSubalgebra.mem_centralizer_iff]
  have hfin : Module.finrank ℂ (StarSubalgebra.centralizer ℂ
      {(1 : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3))}) = 9 := by
    rw [htop]
    exact (Submodule.topEquiv (R := ℂ)
      (M := EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3))).finrank_eq.trans
      finrank_clm_euclideanThree
  refine ⟨htop, hfin, ?_⟩
  rw [finrank_groupAlgebraImageStarSubalgebra_permEuclideanThree, hfin]; norm_num

end PermThreeWitnesses
end Representation

end PaperLib
