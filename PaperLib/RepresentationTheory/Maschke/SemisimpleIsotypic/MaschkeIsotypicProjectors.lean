/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RepresentationTheory.Semisimple
public import Mathlib.RepresentationTheory.Subrepresentation
public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.SimpleModule.Isotypic
public import TauCeti.Algebra.MonoidAlgebra.Augmentation
public import TauCeti.RepresentationTheory.CharacterTable.CentralIdempotent

import Mathlib.Algebra.CharP.Invertible
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Module.Submodule.RestrictScalars
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Projection
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.SimpleModule.Basic
import TauCeti.Algebra.MonoidAlgebra.Basic
import TauCeti.RepresentationTheory.CharacterTable.Completeness
import TauCeti.RepresentationTheory.CharacterTable.IdempotentDecomposition
import TauCeti.RepresentationTheory.CharacterTable.Pairing
import TauCeti.RingTheory.SimpleModule.Isotypic

/-!
# Maschke Averaging, Exact Converse, Central Character Idempotents, and Isotypic Projectors

This file develops modular-versus-nonmodular Maschke theory and canonical character-theoretic
isotypic decomposition for finite-group representations:

1. **Maschke's averaging operator and equivariant complements**:
   For a finite group `G` over a commutative ring `k` with `hG : IsUnit (Fintype.card G : k)`,
   `maschkeAverage` sends any `k`-linear map `f : V →ₗ[k] W` to the intertwining map
   `v ↦ ((hG.unit⁻¹ : kˣ) : k) • ∑ g : G, σ g (f (ρ g⁻¹ v))`. When `π` is a `k`-linear
   projection onto a subrepresentation `W`, `maschkeAverage hG ρ ρ π` is a `G`-equivariant
   idempotent onto `W`, yielding `maschke_equivariantComplement_exists`,
   `maschke_equivariantProjection_exists`, semisimplicity of representations, and semisimplicity
   of `MonoidAlgebra k G`.
2. **Augmentation ideal and exact converse of Maschke's theorem**:
   Using `groupNormElement k G := ∑ g : G, MonoidAlgebra.single g 1` and `augmentationLeftIdeal`,
   a complement to the augmentation left ideal forces a `G`-invariant idempotent element
   projecting onto `1`, which is a scalar multiple of `groupNormElement k G` and hence forces
   `|G|` to be a unit in `k`. This yields the exact biconditional
   `maschke_converse_coprimeOrder`, together with the non-vanishing characterization
   `isSemisimpleRing_monoidAlgebra_iff_ne_zero` and characteristic-divisibility obstruction
   `not_isSemisimpleRing_monoidAlgebra_of_char_dvd`.
3. **Central character idempotents and Schur orthogonality**:
   For any class function `χ : G → k`, `centralIdempotentOfCharacter χ` is the group-algebra
   element `(χ 1 * (Fintype.card G : k)⁻¹) • ∑ g : G, MonoidAlgebra.single g (χ g⁻¹)`. It is
   directly central for every class function without algebraic closure, agrees with
   `TauCeti.Representation.primitiveCentralIdempotent` for irreducibles over algebraically closed
   fields of coprime characteristic, and satisfies the complete orthogonal idempotent decomposition
   `centralIdempotents_orthogonal_sum_one`, alongside row and column Schur orthogonality.
4. **Canonical isotypic projectors and internal direct-sum decomposition**:
   `isotypicProjector σ χ := σ.asAlgebraHom (centralIdempotentOfCharacter χ)` is a
   `G`-equivariant linear endomorphism whose range on an arbitrary representation `σ` equals the
   isotypic component of `ρ` in `σ.asModule`, giving an internal direct-sum decomposition
   (`isotypic_decomposition_iSupIndep` and `isotypic_decomposition_iSup_eq_top`).
5. **Concrete non-vacuity and sharpness witnesses**:
   Semisimplicity of `ℚ[C₂]`, failure of semisimplicity for `(ZMod 2)[C₂]`, and explicit
   central character idempotents for the trivial and sign characters of `C₂` over `ℂ`.

All proofs use standard Lean axioms (`0` `sorry`, `0` axioms).
-/

public section

namespace RepresentationTheory.InvariantMaschke

open scoped MonoidAlgebra BigOperators
open MonoidAlgebra

/-! ### Section 1: Maschke's Averaging Operator & Equivariant Complements -/

section MaschkeAveraging

variable {k G V W U : Type*} [CommRing k] [Group G] [Fintype G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] [AddCommGroup U] [Module k U]

/-- **Maschke's averaging operator** sending a `k`-linear map `f : V →ₗ[k] W` to the
`G`-equivariant intertwining map `v ↦ ((hG.unit⁻¹ : kˣ) : k) • ∑ g : G, σ g (f (ρ g⁻¹ v))`. -/
noncomputable def maschkeAverage (hG : IsUnit (Fintype.card G : k))
    (ρ : Representation k G V) (σ : Representation k G W) (f : V →ₗ[k] W) :
    Representation.IntertwiningMap ρ σ where
  toLinearMap :=
    ((hG.unit⁻¹ : kˣ) : k) • ∑ g : G, (σ g ∘ₗ f ∘ₗ ρ g⁻¹)
  isIntertwining' h := by
    ext v
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply,
      map_smul, map_sum]
    congr 1
    refine Fintype.sum_bijective (fun g : G => h⁻¹ * g) (Group.mulLeft_bijective h⁻¹) _ _
      fun g => ?_
    have ha : (ρ g⁻¹) ((ρ h) v) = ρ (h⁻¹ * g)⁻¹ v := by
      have h1 : (ρ g⁻¹) ((ρ h) v) = (ρ g⁻¹ * ρ h) v := rfl
      rw [h1, ← map_mul, mul_inv_rev, inv_inv]
    have hb : (σ h) ((σ (h⁻¹ * g)) (f (ρ (h⁻¹ * g)⁻¹ v))) =
        (σ g) (f (ρ (h⁻¹ * g)⁻¹ v)) := by
      have h1 : (σ h) ((σ (h⁻¹ * g)) (f (ρ (h⁻¹ * g)⁻¹ v))) =
          (σ h * σ (h⁻¹ * g)) (f (ρ (h⁻¹ * g)⁻¹ v)) := rfl
      rw [h1, ← map_mul, mul_inv_cancel_left]
    rw [ha, hb]

@[simp]
theorem maschkeAverage_apply (hG : IsUnit (Fintype.card G : k))
    (ρ : Representation k G V) (σ : Representation k G W) (f : V →ₗ[k] W) (v : V) :
    maschkeAverage hG ρ σ f v =
      ((hG.unit⁻¹ : kˣ) : k) • ∑ g : G, σ g (f (ρ g⁻¹ v)) := by
  change (((hG.unit⁻¹ : kˣ) : k) • ∑ g : G, (σ g ∘ₗ f ∘ₗ ρ g⁻¹)) v = _
  simp [LinearMap.sum_apply]

theorem maschkeAverage_comm (hG : IsUnit (Fintype.card G : k))
    (ρ : Representation k G V) (σ : Representation k G W) (f : V →ₗ[k] W) (g : G) :
    (maschkeAverage hG ρ σ f).toLinearMap ∘ₗ ρ g =
      σ g ∘ₗ (maschkeAverage hG ρ σ f).toLinearMap :=
  (maschkeAverage hG ρ σ f).isIntertwining' g

@[simp]
theorem maschkeAverage_of_isIntertwiningMap (hG : IsUnit (Fintype.card G : k))
    (ρ : Representation k G V) (σ : Representation k G W)
    (f : Representation.IntertwiningMap ρ σ) :
    maschkeAverage hG ρ σ f.toLinearMap = f := by
  ext v
  rw [Representation.IntertwiningMap.coe_toLinearMap, maschkeAverage_apply]
  have hterm : ∀ g : G, σ g (f.toLinearMap (ρ g⁻¹ v)) = f.toLinearMap v := fun g => by
    change σ g (f (ρ g⁻¹ v)) = f v
    rw [← f.isIntertwining, show (ρ g) (ρ g⁻¹ v) = (ρ g * ρ g⁻¹) v from rfl,
      ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  simp only [hterm, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul]
  have hmul : ((hG.unit⁻¹ : kˣ) : k) * (Fintype.card G : k) = 1 := by
    change ((hG.unit⁻¹ : kˣ) : k) * ((hG.unit : kˣ) : k) = 1
    exact Units.inv_mul hG.unit
  rw [hmul, one_smul]

@[simp]
theorem maschkeAverage_id (hG : IsUnit (Fintype.card G : k)) (ρ : Representation k G V) :
    maschkeAverage hG ρ ρ (LinearMap.id : V →ₗ[k] V) = Representation.IntertwiningMap.id ρ := by
  rw [← Representation.IntertwiningMap.toLinearMap_id ρ]
  exact maschkeAverage_of_isIntertwiningMap hG ρ ρ (Representation.IntertwiningMap.id ρ)

@[simp]
theorem maschkeAverage_zero (hG : IsUnit (Fintype.card G : k))
    (ρ : Representation k G V) (σ : Representation k G W) :
    maschkeAverage hG ρ σ (0 : V →ₗ[k] W) = 0 := by
  ext v
  simp [maschkeAverage_apply]

theorem maschkeAverage_add (hG : IsUnit (Fintype.card G : k))
    (ρ : Representation k G V) (σ : Representation k G W) (f₁ f₂ : V →ₗ[k] W) :
    maschkeAverage hG ρ σ (f₁ + f₂) =
      maschkeAverage hG ρ σ f₁ + maschkeAverage hG ρ σ f₂ := by
  ext v
  simp only [Representation.IntertwiningMap.coe_toLinearMap,
    Representation.IntertwiningMap.coe_add, Pi.add_apply, maschkeAverage_apply,
    LinearMap.add_apply, map_add, Finset.sum_add_distrib, smul_add]

theorem maschkeAverage_smul (hG : IsUnit (Fintype.card G : k))
    (ρ : Representation k G V) (σ : Representation k G W) (c : k) (f : V →ₗ[k] W) :
    maschkeAverage hG ρ σ (c • f) = c • maschkeAverage hG ρ σ f := by
  ext v
  simp only [Representation.IntertwiningMap.coe_toLinearMap,
    Representation.IntertwiningMap.coe_smul, Pi.smul_apply, maschkeAverage_apply,
    LinearMap.smul_apply, map_smul, ← Finset.smul_sum]
  exact smul_comm _ _ _

theorem maschkeAverage_comp_left (hG : IsUnit (Fintype.card G : k))
    {ρ : Representation k G V} {σ : Representation k G W} {τ : Representation k G U}
    (φ : Representation.IntertwiningMap σ τ) (f : V →ₗ[k] W) :
    maschkeAverage hG ρ τ (φ.toLinearMap ∘ₗ f) = φ.comp (maschkeAverage hG ρ σ f) := by
  ext v
  simp only [Representation.IntertwiningMap.coe_toLinearMap,
    Representation.IntertwiningMap.comp_apply, maschkeAverage_apply, LinearMap.comp_apply,
    map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  exact (Representation.IntertwiningMap.isIntertwining _ _ φ g _).symm

theorem maschkeAverage_comp_right (hG : IsUnit (Fintype.card G : k))
    {ρ : Representation k G V} {σ : Representation k G W} {τ : Representation k G U}
    (f : W →ₗ[k] U) (ψ : Representation.IntertwiningMap ρ σ) :
    maschkeAverage hG ρ τ (f ∘ₗ ψ.toLinearMap) = (maschkeAverage hG σ τ f).comp ψ := by
  ext v
  simp only [Representation.IntertwiningMap.coe_toLinearMap,
    Representation.IntertwiningMap.comp_apply, maschkeAverage_apply, LinearMap.comp_apply]
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [ψ.isIntertwining]

theorem maschkeAverage_mem_subrepresentation (hG : IsUnit (Fintype.card G : k))
    {ρ : Representation k G V} (S : Subrepresentation ρ) (π : V →ₗ[k] V)
    (hπ : ∀ v, π v ∈ S) (v : V) :
    maschkeAverage hG ρ ρ π v ∈ S := by
  rw [maschkeAverage_apply]
  refine S.toSubmodule.smul_mem _ (S.toSubmodule.sum_mem fun g _ => ?_)
  exact S.apply_mem_toSubmodule g (hπ (ρ g⁻¹ v))

theorem maschkeAverage_apply_eq_self (hG : IsUnit (Fintype.card G : k))
    {ρ : Representation k G V} (S : Subrepresentation ρ) (π : V →ₗ[k] V)
    (hπ : ∀ w ∈ S, π w = w) {w : V} (hw : w ∈ S) :
    maschkeAverage hG ρ ρ π w = w := by
  rw [maschkeAverage_apply]
  have hterm : ∀ g : G, ρ g (π (ρ g⁻¹ w)) = w := fun g => by
    rw [hπ _ (S.apply_mem_toSubmodule g⁻¹ hw), show (ρ g) (ρ g⁻¹ w) = (ρ g * ρ g⁻¹) w from rfl,
      ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  simp only [hterm, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul]
  have hmul : ((hG.unit⁻¹ : kˣ) : k) * (Fintype.card G : k) = 1 := by
    change ((hG.unit⁻¹ : kˣ) : k) * ((hG.unit : kˣ) : k) = 1
    exact Units.inv_mul hG.unit
  rw [hmul, one_smul]

theorem maschkeAverage_proj_idempotent (hG : IsUnit (Fintype.card G : k))
    {ρ : Representation k G V} (S : Subrepresentation ρ) (π : V →ₗ[k] V)
    (hmem : ∀ v, π v ∈ S) (hid : ∀ w ∈ S, π w = w) :
    (maschkeAverage hG ρ ρ π).toLinearMap ∘ₗ (maschkeAverage hG ρ ρ π).toLinearMap =
      (maschkeAverage hG ρ ρ π).toLinearMap := by
  ext v
  exact maschkeAverage_apply_eq_self hG S π hid (maschkeAverage_mem_subrepresentation hG S π hmem v)

theorem maschkeAverage_proj_range (hG : IsUnit (Fintype.card G : k))
    {ρ : Representation k G V} (S : Subrepresentation ρ) (π : V →ₗ[k] V)
    (hmem : ∀ v, π v ∈ S) (hid : ∀ w ∈ S, π w = w) :
    LinearMap.range (maschkeAverage hG ρ ρ π).toLinearMap = S.toSubmodule := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    exact maschkeAverage_mem_subrepresentation hG S π hmem v
  · intro w hw
    exact ⟨w, maschkeAverage_apply_eq_self hG S π hid hw⟩

theorem maschkeAverage_proj_isCompl (hG : IsUnit (Fintype.card G : k))
    {ρ : Representation k G V} (S : Subrepresentation ρ) (π : V →ₗ[k] V)
    (hmem : ∀ v, π v ∈ S) (hid : ∀ w ∈ S, π w = w) :
    IsCompl S (maschkeAverage hG ρ ρ π).ker := by
  set P := maschkeAverage hG ρ ρ π
  have hsub : IsCompl S.toSubmodule P.ker.toSubmodule := by
    have hproj : LinearMap.IsProj S.toSubmodule P.toLinearMap :=
      ⟨fun v => maschkeAverage_mem_subrepresentation hG S π hmem v,
        fun w hw => maschkeAverage_apply_eq_self hG S π hid hw⟩
    simpa [Representation.IntertwiningMap.ker] using hproj.isCompl
  refine ⟨?_, ?_⟩
  · rw [disjoint_iff, ← Subrepresentation.toSubmodule_injective.eq_iff,
      Subrepresentation.toSubmodule_inf]
    exact hsub.disjoint.eq_bot
  · rw [codisjoint_iff, ← Subrepresentation.toSubmodule_injective.eq_iff,
      Subrepresentation.toSubmodule_sup]
    exact hsub.codisjoint.eq_top

end MaschkeAveraging

section MaschkeField

variable {k G V : Type*} [Field k] [Group G] [Fintype G]
  [AddCommGroup V] [Module k V]

/-- **Maschke's equivariant projection theorem**: over a field in which `|G|` is a unit, every
subrepresentation `W` is the range of a `G`-equivariant idempotent endomorphism `P`, and `W` and
`P.ker` are complementary subrepresentations. -/
theorem maschke_equivariantProjection_exists (hG : IsUnit (Fintype.card G : k))
    (ρ : Representation k G V) (W : Subrepresentation ρ) :
    ∃ P : Representation.IntertwiningMap ρ ρ,
      P.toLinearMap ∘ₗ P.toLinearMap = P.toLinearMap ∧
        LinearMap.range P.toLinearMap = W.toSubmodule ∧ IsCompl W P.ker := by
  obtain ⟨U, hU⟩ := W.toSubmodule.exists_isCompl
  let π : V →ₗ[k] V := W.toSubmodule.projection U hU
  refine ⟨maschkeAverage hG ρ ρ π, ?_, ?_, ?_⟩
  · exact maschkeAverage_proj_idempotent hG W π
      (fun v => Submodule.projection_apply_mem hU v)
      (fun w hw => Submodule.projection_apply_of_mem_left hU hw)
  · exact maschkeAverage_proj_range hG W π
      (fun v => Submodule.projection_apply_mem hU v)
      (fun w hw => Submodule.projection_apply_of_mem_left hU hw)
  · exact maschkeAverage_proj_isCompl hG W π
      (fun v => Submodule.projection_apply_mem hU v)
      (fun w hw => Submodule.projection_apply_of_mem_left hU hw)

/-- **Maschke's theorem**: over a field in which `|G|` is a unit, every subrepresentation has a
`G`-invariant complement. -/
theorem maschke_equivariantComplement_exists (hG : IsUnit (Fintype.card G : k))
    (ρ : Representation k G V) (W : Subrepresentation ρ) :
    ∃ U : Subrepresentation ρ, IsCompl W U := by
  obtain ⟨P, _, _, hcompl⟩ := maschke_equivariantProjection_exists hG ρ W
  exact ⟨P.ker, hcompl⟩

/-- Every representation of a finite group over a field with `IsUnit (Fintype.card G : k)` is
semisimple. -/
theorem isSemisimpleRepresentation_of_isUnit_card (hG : IsUnit (Fintype.card G : k))
    (ρ : Representation k G V) :
    ρ.IsSemisimpleRepresentation := by
  have : NeZero (Nat.card G : k) := ⟨by
    rw [← Fintype.card_eq_nat_card]
    exact hG.ne_zero⟩
  infer_instance

end MaschkeField

/-- The group algebra `MonoidAlgebra k G` is a semisimple ring whenever
`IsUnit (Fintype.card G : k)`. -/
theorem isSemisimpleRing_monoidAlgebra_of_isUnit_card (k G : Type*) [Field k] [Group G] [Fintype G]
    (hG : IsUnit (Fintype.card G : k)) :
    IsSemisimpleRing (MonoidAlgebra k G) := by
  have : NeZero (Nat.card G : k) := ⟨by
    rw [← Fintype.card_eq_nat_card]
    exact hG.ne_zero⟩
  infer_instance

/-! ### Section 2: Augmentation Ideal & Exact Converse of Maschke's Theorem -/

section Converse

/-- The **group norm element** `∑ g : G, single g 1` in the group algebra `MonoidAlgebra k G`. -/
@[expose] noncomputable def groupNormElement (k G : Type*) [CommRing k] [Fintype G] :
    MonoidAlgebra k G :=
  ∑ g : G, MonoidAlgebra.single g (1 : k)

theorem groupNormElement_def (k G : Type*) [CommRing k] [Fintype G] :
    groupNormElement k G = ∑ g : G, MonoidAlgebra.single g (1 : k) :=
  rfl

@[simp]
theorem groupNormElement_coeff {k G : Type*} [CommRing k] [Fintype G] (g : G) :
    (groupNormElement k G).coeff g = 1 := by
  classical
  simp [groupNormElement_def, MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single,
    Finsupp.single_apply]

@[simp]
theorem single_mul_groupNormElement {k G : Type*} [CommRing k] [Group G] [Fintype G] (g : G) :
    MonoidAlgebra.single g (1 : k) * groupNormElement k G = groupNormElement k G := by
  simp only [groupNormElement_def, Finset.mul_sum, MonoidAlgebra.single_mul_single, one_mul]
  exact Fintype.sum_bijective (fun x : G => g * x) (Group.mulLeft_bijective g) _ _ fun _ => rfl

@[simp]
theorem groupNormElement_mul_single {k G : Type*} [CommRing k] [Group G] [Fintype G] (g : G) :
    groupNormElement k G * MonoidAlgebra.single g (1 : k) = groupNormElement k G := by
  simp only [groupNormElement_def, Finset.sum_mul, MonoidAlgebra.single_mul_single, mul_one]
  exact Fintype.sum_bijective (fun x : G => x * g) (Group.mulRight_bijective g) _ _ fun _ => rfl

theorem groupNormElement_mem_center (k G : Type*) [CommRing k] [Group G] [Fintype G] :
    groupNormElement k G ∈ Subalgebra.center k (MonoidAlgebra k G) := by
  rw [Subalgebra.mem_center_iff]
  intro b
  induction b using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [mul_add, add_mul, hx, hy]
  | single g r =>
      have hg : MonoidAlgebra.single g r = r • MonoidAlgebra.single g (1 : k) := by
        simp [MonoidAlgebra.smul_single]
      rw [hg, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, single_mul_groupNormElement,
        groupNormElement_mul_single]

@[simp]
theorem groupNormElement_mul_self (k G : Type*) [CommRing k] [Group G] [Fintype G] :
    groupNormElement k G * groupNormElement k G =
      (Fintype.card G : k) • groupNormElement k G := by
  calc
    groupNormElement k G * groupNormElement k G
        = ∑ g : G, MonoidAlgebra.single g (1 : k) * groupNormElement k G := by
            rw [groupNormElement_def, Finset.sum_mul]
    _ = ∑ _g : G, groupNormElement k G := by
          refine Finset.sum_congr rfl fun g _ => single_mul_groupNormElement g
    _ = (Fintype.card G : k) • groupNormElement k G := by
          rw [Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]

@[simp]
theorem augmentation_groupNormElement (k G : Type*) [CommRing k] [Group G] [Fintype G] :
    MonoidAlgebra.augmentation k G (groupNormElement k G) = (Fintype.card G : k) := by
  rw [groupNormElement_def, map_sum]
  simp [MonoidAlgebra.augmentation_single]

theorem groupNormElement_ne_zero (k G : Type*) [CommRing k] [Nontrivial k] [Group G] [Fintype G] :
    groupNormElement k G ≠ 0 := by
  intro h
  have hc : (groupNormElement k G).coeff (1 : G) = 0 := by rw [h]; simp
  rw [groupNormElement_coeff] at hc
  exact one_ne_zero hc

/-- The **augmentation ideal** of `MonoidAlgebra k G`, i.e. the kernel of
`TauCeti.MonoidAlgebra.augmentation k G` viewed as a left ideal of `MonoidAlgebra k G`. -/
noncomputable def augmentationLeftIdeal (k G : Type*) [CommRing k] [Group G] :
    Submodule (MonoidAlgebra k G) (MonoidAlgebra k G) :=
  RingHom.ker (MonoidAlgebra.augmentation k G)

@[simp]
theorem mem_augmentationLeftIdeal_iff {k G : Type*} [CommRing k] [Group G]
    (x : MonoidAlgebra k G) :
    x ∈ augmentationLeftIdeal k G ↔ MonoidAlgebra.augmentation k G x = 0 :=
  RingHom.mem_ker

theorem single_sub_one_mem_augmentationLeftIdeal {k G : Type*} [CommRing k] [Group G] (g : G) :
    MonoidAlgebra.single g (1 : k) - 1 ∈ augmentationLeftIdeal k G := by
  rw [mem_augmentationLeftIdeal_iff, map_sub, map_one,
    MonoidAlgebra.augmentation_single, sub_self]

theorem groupNormElement_mem_augmentationLeftIdeal_iff (k G : Type*) [CommRing k] [Group G]
    [Fintype G] :
    groupNormElement k G ∈ augmentationLeftIdeal k G ↔ (Fintype.card G : k) = 0 := by
  rw [mem_augmentationLeftIdeal_iff, augmentation_groupNormElement]

theorem eq_smul_groupNormElement_of_forall_single_mul {k G : Type*} [CommRing k] [Group G]
    [Fintype G] {x : MonoidAlgebra k G}
    (hx : ∀ g : G, MonoidAlgebra.single g (1 : k) * x = x) :
    x = x.coeff 1 • groupNormElement k G := by
  classical
  have hcoeff : ∀ g : G, x.coeff g = x.coeff 1 := fun g => by
    have h := congrArg (fun z : MonoidAlgebra k G => z.coeff g) (hx g)
    simpa [MonoidAlgebra.coeff_single_mul_apply] using h.symm
  ext g
  simp [groupNormElement_coeff, hcoeff g]

/-- If the augmentation left ideal admits a left `MonoidAlgebra k G`-module complement, then
`Fintype.card G` is a unit in `k`. -/
theorem isUnit_card_of_isCompl_augmentationLeftIdeal {k G : Type*} [CommRing k] [Group G]
    [Fintype G] {J : Submodule (MonoidAlgebra k G) (MonoidAlgebra k G)}
    (hJ : IsCompl (augmentationLeftIdeal k G) J) :
    IsUnit (Fintype.card G : k) := by
  set I := augmentationLeftIdeal k G
  set e : MonoidAlgebra k G := (J.projection I hJ.symm) 1
  have heJ : e ∈ J := Submodule.projection_apply_mem hJ.symm 1
  have h1eI : (1 : MonoidAlgebra k G) - e ∈ I := Submodule.sub_projection_mem hJ.symm 1
  have he_aug : MonoidAlgebra.augmentation k G e = 1 := by
    have hzero := (mem_augmentationLeftIdeal_iff ((1 : MonoidAlgebra k G) - e)).mp h1eI
    rw [map_sub, map_one, sub_eq_zero] at hzero
    exact hzero.symm
  have he_inv : ∀ g : G, MonoidAlgebra.single g (1 : k) * e = e := fun g => by
    have hmul_I : (MonoidAlgebra.single g (1 : k) - 1) * e ∈ I := by
      rw [mem_augmentationLeftIdeal_iff, map_mul, map_sub, map_one,
        MonoidAlgebra.augmentation_single, sub_self, zero_mul]
    have hmul_J : (MonoidAlgebra.single g (1 : k) - 1) * e ∈ J := by
      simpa [smul_eq_mul] using J.smul_mem (MonoidAlgebra.single g (1 : k) - 1) heJ
    have hbot : (MonoidAlgebra.single g (1 : k) - 1) * e ∈ (⊥ : Submodule (MonoidAlgebra k G) _) :=
      hJ.disjoint.le_bot ⟨hmul_I, hmul_J⟩
    rw [Submodule.mem_bot, sub_mul, one_mul, sub_eq_zero] at hbot
    exact hbot
  have he_eq : e = e.coeff 1 • groupNormElement k G :=
    eq_smul_groupNormElement_of_forall_single_mul he_inv
  have hprod : (Fintype.card G : k) * e.coeff 1 = 1 := by
    have h := congrArg (MonoidAlgebra.augmentation k G) he_eq
    rw [he_aug] at h
    have hsmul : MonoidAlgebra.augmentation k G (e.coeff 1 • groupNormElement k G) =
        (Fintype.card G : k) * e.coeff 1 := by
      have halg : e.coeff 1 • groupNormElement k G =
          MonoidAlgebra.single (1 : G) (e.coeff 1) * groupNormElement k G := by
        rw [Algebra.smul_def, MonoidAlgebra.coe_algebraMap]
        rfl
      rw [halg, map_mul, MonoidAlgebra.augmentation_single,
        augmentation_groupNormElement, mul_comm]
    rw [hsmul] at h
    exact h.symm
  exact isUnit_iff_exists_inv.mpr ⟨e.coeff 1, hprod⟩

/-- **Exact converse of Maschke's theorem**: over a field `k` and a finite group `G`, the group
algebra `MonoidAlgebra k G` is a semisimple ring if and only if `|G|` is a unit in `k`. -/
theorem maschke_converse_coprimeOrder (k G : Type*) [Field k] [Group G] [Fintype G] :
    IsSemisimpleRing (MonoidAlgebra k G) ↔ IsUnit (Fintype.card G : k) := by
  constructor
  · intro _
    obtain ⟨J, hJ⟩ := exists_isCompl (augmentationLeftIdeal k G)
    exact isUnit_card_of_isCompl_augmentationLeftIdeal hJ
  · intro hG
    exact isSemisimpleRing_monoidAlgebra_of_isUnit_card k G hG

/-- Over a field `k`, `MonoidAlgebra k G` is semisimple if and only if
`(Fintype.card G : k) ≠ 0`. -/
theorem isSemisimpleRing_monoidAlgebra_iff_ne_zero (k G : Type*) [Field k] [Group G] [Fintype G] :
    IsSemisimpleRing (MonoidAlgebra k G) ↔ (Fintype.card G : k) ≠ 0 := by
  rw [maschke_converse_coprimeOrder, isUnit_iff_ne_zero]

/-- Modular obstruction to Maschke's theorem: if `ringChar k` divides `Fintype.card G`, then
`MonoidAlgebra k G` is not semisimple. -/
theorem not_isSemisimpleRing_monoidAlgebra_of_char_dvd (k G : Type*) [Field k] [Group G] [Fintype G]
    (hdvd : ringChar k ∣ Fintype.card G) :
    ¬ IsSemisimpleRing (MonoidAlgebra k G) := by
  rw [isSemisimpleRing_monoidAlgebra_iff_ne_zero]
  intro hne
  apply hne
  obtain ⟨m, hm⟩ := hdvd
  rw [hm, Nat.cast_mul, ringChar.Nat.cast_ringChar, zero_mul]

end Converse

/-! ### Section 3: Central Character Idempotents & Schur Orthogonality -/

section CentralIdempotents

variable {k G : Type*} [Field k] [Group G] [Fintype G]

/-- **Central idempotent attached to a character `χ : G → k`**:
`e_χ = (χ 1 * |G|⁻¹) • ∑ g : G, single g (χ g⁻¹)`. -/
@[expose] noncomputable def centralIdempotentOfCharacter (χ : G → k) : MonoidAlgebra k G :=
  (χ 1 * (Fintype.card G : k)⁻¹) • ∑ g : G, MonoidAlgebra.single g (χ g⁻¹)

theorem centralIdempotentOfCharacter_def (χ : G → k) :
    centralIdempotentOfCharacter χ =
      (χ 1 * (Fintype.card G : k)⁻¹) • ∑ g : G, MonoidAlgebra.single g (χ g⁻¹) :=
  rfl

@[simp]
theorem centralIdempotentOfCharacter_coeff (χ : G → k) (g : G) :
    (centralIdempotentOfCharacter χ).coeff g = χ 1 * (Fintype.card G : k)⁻¹ * χ g⁻¹ := by
  classical
  simp [centralIdempotentOfCharacter_def, MonoidAlgebra.coeff_sum,
    MonoidAlgebra.coeff_single, Finsupp.single_apply, smul_eq_mul, mul_assoc]

/-- Direct proof (requiring no algebraic closure) that `centralIdempotentOfCharacter χ` lies in
the center of `MonoidAlgebra k G` whenever `χ` is a class function. -/
theorem centralIdempotentOfCharacter_mem_center (χ : G → k)
    (hχ : ∀ g h : G, χ (h * g * h⁻¹) = χ g) :
    centralIdempotentOfCharacter χ ∈ Subalgebra.center k (MonoidAlgebra k G) := by
  rw [Subalgebra.mem_center_iff]
  intro b
  induction b using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [mul_add, add_mul, hx, hy]
  | single h r =>
      have hsingle : MonoidAlgebra.single h r = r • MonoidAlgebra.single h (1 : k) := by
        simp [MonoidAlgebra.smul_single]
      rw [hsingle, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
      congr 1
      rw [centralIdempotentOfCharacter_def, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
      congr 1
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Fintype.sum_bijective (fun g : G => h * g * h⁻¹)
        ((Group.mulRight_bijective h⁻¹).comp (Group.mulLeft_bijective h)) _ _ fun g => ?_
      simp only [MonoidAlgebra.single_mul_single, one_mul, mul_one]
      have hconj : χ (h * g⁻¹ * h⁻¹) = χ g⁻¹ := hχ g⁻¹ h
      have hinv : (h * g * h⁻¹)⁻¹ = h * g⁻¹ * h⁻¹ := by
        simp [mul_inv_rev, mul_assoc]
      rw [hinv, hconj]
      congr 1
      group

theorem centralIdempotentOfCharacter_eq_primitiveCentralIdempotent
    [IsAlgClosed k] [Invertible (Nat.card G : k)]
    {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V) [ρ.IsIrreducible] :
    centralIdempotentOfCharacter ρ.character =
      TauCeti.Representation.primitiveCentralIdempotent ρ := by
  ext g
  rw [centralIdempotentOfCharacter_coeff,
    TauCeti.Representation.primitiveCentralIdempotent_coeff, Fintype.card_eq_nat_card]
  ring

theorem centralIdempotentOfCharacter_isIdempotentElem
    [IsAlgClosed k] [Invertible (Nat.card G : k)]
    {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V) [ρ.IsIrreducible] :
    IsIdempotentElem (centralIdempotentOfCharacter ρ.character) := by
  rw [centralIdempotentOfCharacter_eq_primitiveCentralIdempotent]
  exact TauCeti.Representation.isIdempotentElem_primitiveCentralIdempotent ρ

theorem centralIdempotentOfCharacter_ne_zero
    [IsAlgClosed k] [Invertible (Nat.card G : k)]
    {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V) [ρ.IsIrreducible] :
    centralIdempotentOfCharacter ρ.character ≠ 0 := by
  rw [centralIdempotentOfCharacter_eq_primitiveCentralIdempotent]
  exact TauCeti.Representation.primitiveCentralIdempotent_ne_zero ρ

theorem centralIdempotentOfCharacter_mul_eq
    [IsAlgClosed k] [Invertible (Nat.card G : k)]
    {V W : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (ρ : Representation k G V) (σ : Representation k G W)
    [ρ.IsIrreducible] [σ.IsIrreducible] [Decidable (Nonempty (ρ.Equiv σ))] :
    centralIdempotentOfCharacter ρ.character * centralIdempotentOfCharacter σ.character =
      if Nonempty (ρ.Equiv σ) then centralIdempotentOfCharacter σ.character else 0 := by
  simp only [centralIdempotentOfCharacter_eq_primitiveCentralIdempotent]
  convert TauCeti.Representation.primitiveCentralIdempotent_mul_primitiveCentralIdempotent ρ σ

theorem centralIdempotentOfCharacter_mul_eq_zero
    [IsAlgClosed k] [Invertible (Nat.card G : k)]
    {V W : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (ρ : Representation k G V) (σ : Representation k G W)
    [ρ.IsIrreducible] [σ.IsIrreducible] (hne : IsEmpty (ρ.Equiv σ)) :
    centralIdempotentOfCharacter ρ.character *
      centralIdempotentOfCharacter σ.character = 0 := by
  classical
  rw [centralIdempotentOfCharacter_mul_eq, ite_eq_right (not_nonempty_iff.mpr hne)]

theorem asAlgebraHom_centralIdempotentOfCharacter
    [IsAlgClosed k] [Invertible (Nat.card G : k)]
    {V W : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (ρ : Representation k G V) (σ : Representation k G W)
    [ρ.IsIrreducible] [σ.IsIrreducible] [Decidable (Nonempty (ρ.Equiv σ))] :
    σ.asAlgebraHom (centralIdempotentOfCharacter ρ.character) =
      if Nonempty (ρ.Equiv σ) then LinearMap.id else 0 := by
  rw [centralIdempotentOfCharacter_eq_primitiveCentralIdempotent]
  convert TauCeti.Representation.asAlgebraHom_primitiveCentralIdempotent ρ σ

/-- **Central character idempotent characterization**: for an irreducible finite-dimensional
representation `ρ` over an algebraically closed field `k` with `|G|` invertible,
`e = centralIdempotentOfCharacter ρ.character` satisfies the explicit formula
`(ρ.character 1 * |G|⁻¹) • ∑ g, single g (ρ.character g⁻¹)`, lies in `Subalgebra.center k k[G]`,
is a nonzero idempotent, and acts as the identity on `ρ`. -/
theorem centralIdempotent_of_character
    [IsAlgClosed k] [Invertible (Nat.card G : k)]
    {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V) [ρ.IsIrreducible] :
    let e := centralIdempotentOfCharacter (k := k) (G := G) ρ.character
    e = (ρ.character 1 * (Fintype.card G : k)⁻¹) •
        ∑ g : G, MonoidAlgebra.single g (ρ.character g⁻¹) ∧
      e ∈ Subalgebra.center k (MonoidAlgebra k G) ∧
      IsIdempotentElem e ∧
      e ≠ 0 ∧
      ρ.asAlgebraHom e = LinearMap.id := by
  classical
  refine ⟨rfl, ?_, centralIdempotentOfCharacter_isIdempotentElem ρ,
    centralIdempotentOfCharacter_ne_zero ρ, ?_⟩
  · exact centralIdempotentOfCharacter_mem_center ρ.character fun g h => ρ.char_conj g h
  · rw [asAlgebraHom_centralIdempotentOfCharacter ρ ρ, ite_eq_left ⟨Representation.Equiv.refl ρ⟩]

/-- **Schur's first (row) orthogonality relation**: for irreducible representations `ρ` and `σ`,
the normalized inner product `(Fintype.card G : k)⁻¹ * ∑ g, ρ.character g * σ.character g⁻¹`
equals `1` if `ρ` and `σ` are equivalent and `0` otherwise. -/
theorem schur_orthogonality_first
    [IsAlgClosed k] [Invertible (Nat.card G : k)]
    {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (ρ : Representation k G V) (σ : Representation k G W)
    [ρ.IsIrreducible] [σ.IsIrreducible] [Decidable (Nonempty (ρ.Equiv σ))] :
    (Fintype.card G : k)⁻¹ * ∑ g : G, ρ.character g * σ.character g⁻¹ =
      if Nonempty (ρ.Equiv σ) then (1 : k) else 0 := by
  classical
  have h := TauCeti.ClassFunction.characterPairing_ofCharacter_orthonormal σ ρ
  rw [TauCeti.ClassFunction.characterPairing_ofCharacter] at h
  rw [Fintype.card_eq_nat_card]
  have hsum : ∑ g : G, ρ.character g * σ.character g⁻¹ =
      ∑ g : G, σ.character g * ρ.character g⁻¹ := by
    refine Fintype.sum_bijective (fun g : G => g⁻¹) inv_involutive.bijective _ _ fun g => ?_
    simp [mul_comm]
  rw [hsum]
  convert h using 2

/-- **Schur's second (column) orthogonality relation**: for a complete family `ρ` of pairwise
inequivalent irreducible representations, the column inner product satisfies
`(Nat.card (ConjClasses.mk g).carrier : k) * ∑ i, (ρ i).character g * (ρ i).character h⁻¹ =
  if IsConj g h then (Fintype.card G : k) else 0`. -/
theorem schur_orthogonality_second
    [IsAlgClosed k] [Invertible (Nat.card G : k)]
    {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    (ρ : ∀ i, Representation k G (V i)) [∀ i, (ρ i).IsIrreducible]
    (hind : Pairwise fun i j => IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G)) (g h : G) [Decidable (IsConj g h)] :
    (Nat.card (ConjClasses.mk g).carrier : k) * ∑ i, (ρ i).character g * (ρ i).character h⁻¹ =
      if IsConj g h then (Fintype.card G : k) else 0 := by
  classical
  rw [Fintype.card_eq_nat_card]
  convert TauCeti.ClassFunction.card_conjClass_mul_sum_char_mul_char_inv ρ hind hcard g h

/-- **Complete orthogonal central idempotent decomposition**: the central idempotents
`e i = centralIdempotentOfCharacter (ρ i).character` of a complete pairwise inequivalent family
of irreducibles lie in the center, are nonzero idempotents, are pairwise orthogonal, and sum
to `1`. -/
theorem centralIdempotents_orthogonal_sum_one
    [IsAlgClosed k] [Invertible (Nat.card G : k)]
    {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, FiniteDimensional k (V i)]
    (ρ : ∀ i, Representation k G (V i)) [∀ i, (ρ i).IsIrreducible]
    (hind : Pairwise fun i j => IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G)) :
    let e := fun i => centralIdempotentOfCharacter (ρ i).character
    (∀ i, e i ∈ Subalgebra.center k (MonoidAlgebra k G)) ∧
      (∀ i, IsIdempotentElem (e i) ∧ e i ≠ 0) ∧
      (∀ i j, i ≠ j → e i * e j = 0) ∧
      (∑ i : ι, e i = 1) := by
  classical
  intro e
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    exact centralIdempotentOfCharacter_mem_center (ρ i).character fun g h => (ρ i).char_conj g h
  · intro i
    exact ⟨centralIdempotentOfCharacter_isIdempotentElem (ρ i),
      centralIdempotentOfCharacter_ne_zero (ρ i)⟩
  · intro i j hij
    exact centralIdempotentOfCharacter_mul_eq_zero (ρ i) (ρ j) (hind hij)
  · simp only [e, centralIdempotentOfCharacter_eq_primitiveCentralIdempotent]
    exact TauCeti.Representation.sum_primitiveCentralIdempotent ρ hind hcard

end CentralIdempotents

/-! ### Section 4: Canonical Isotypic Projectors & Isotypic Decomposition -/

section IsotypicProjectors

variable {k G W : Type*} [Field k] [Group G] [Fintype G] [AddCommGroup W] [Module k W]

/-- **Canonical isotypic projector** associated to a function `χ : G → k`, acting on a
representation `σ : Representation k G W` via
`σ.asAlgebraHom (centralIdempotentOfCharacter χ)`. -/
@[expose] noncomputable def isotypicProjector (σ : Representation k G W) (χ : G → k) :
    W →ₗ[k] W :=
  σ.asAlgebraHom (centralIdempotentOfCharacter χ)

theorem isotypicProjector_def (σ : Representation k G W) (χ : G → k) :
    isotypicProjector σ χ = σ.asAlgebraHom (centralIdempotentOfCharacter χ) :=
  rfl

theorem isotypicProjector_apply (σ : Representation k G W) (χ : G → k) (w : W) :
    isotypicProjector σ χ w =
      (χ 1 * (Fintype.card G : k)⁻¹) • ∑ g : G, χ g⁻¹ • σ g w := by
  simp [isotypicProjector_def, centralIdempotentOfCharacter_def, map_smul, map_sum,
    Representation.asAlgebraHom_single, LinearMap.smul_apply, LinearMap.sum_apply]

theorem isotypicProjector_comm (σ : Representation k G W) (χ : G → k)
    (hχ : ∀ g h : G, χ (h * g * h⁻¹) = χ g) (g : G) :
    isotypicProjector σ χ ∘ₗ σ g = σ g ∘ₗ isotypicProjector σ χ := by
  have hz : centralIdempotentOfCharacter χ ∈ Subalgebra.center k (MonoidAlgebra k G) :=
    centralIdempotentOfCharacter_mem_center χ hχ
  have hcomm := (Subalgebra.mem_center_iff.mp hz) (MonoidAlgebra.single g (1 : k))
  have hmap := congrArg σ.asAlgebraHom hcomm
  rw [map_mul, map_mul, Representation.asAlgebraHom_single_one] at hmap
  rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp]
  exact hmap.symm

/-- Bundled `G`-equivariant intertwining map for `isotypicProjector σ χ` when `χ` is a class
function. -/
@[expose] noncomputable def isotypicProjectorIntertwining (σ : Representation k G W) (χ : G → k)
    (hχ : ∀ g h : G, χ (h * g * h⁻¹) = χ g) :
    Representation.IntertwiningMap σ σ where
  toLinearMap := isotypicProjector σ χ
  isIntertwining' g := isotypicProjector_comm σ χ hχ g

@[simp]
theorem isotypicProjectorIntertwining_apply (σ : Representation k G W) (χ : G → k)
    (hχ : ∀ g h : G, χ (h * g * h⁻¹) = χ g) (w : W) :
    isotypicProjectorIntertwining σ χ hχ w = isotypicProjector σ χ w :=
  rfl

theorem isotypicProjector_comp_self [IsAlgClosed k] [Invertible (Nat.card G : k)]
    {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V) [ρ.IsIrreducible] (σ : Representation k G W) :
    isotypicProjector σ ρ.character ∘ₗ isotypicProjector σ ρ.character =
      isotypicProjector σ ρ.character := by
  rw [isotypicProjector_def, ← Module.End.mul_eq_comp, ← map_mul,
    centralIdempotentOfCharacter_isIdempotentElem ρ]

theorem isotypicProjector_comp_eq_zero [IsAlgClosed k] [Invertible (Nat.card G : k)]
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module k V₁] [FiniteDimensional k V₁]
    [AddCommGroup V₂] [Module k V₂] [FiniteDimensional k V₂]
    (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂)
    [ρ₁.IsIrreducible] [ρ₂.IsIrreducible] (hne : IsEmpty (ρ₁.Equiv ρ₂))
    (σ : Representation k G W) :
    isotypicProjector σ ρ₁.character ∘ₗ isotypicProjector σ ρ₂.character = 0 := by
  rw [isotypicProjector_def, isotypicProjector_def, ← Module.End.mul_eq_comp, ← map_mul,
    centralIdempotentOfCharacter_mul_eq_zero ρ₁ ρ₂ hne, map_zero]

theorem sum_isotypicProjector_eq_id [IsAlgClosed k] [Invertible (Nat.card G : k)]
    {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, FiniteDimensional k (V i)]
    (ρ : ∀ i, Representation k G (V i)) [∀ i, (ρ i).IsIrreducible]
    (hind : Pairwise fun i j => IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G))
    (σ : Representation k G W) :
    ∑ i : ι, isotypicProjector σ (ρ i).character = LinearMap.id := by
  simp only [isotypicProjector_def, ← map_sum]
  have hsum := (centralIdempotents_orthogonal_sum_one ρ hind hcard).2.2.2
  rw [hsum, map_one]
  rfl

private theorem isotypicProjector_eq_ite_on_simple
    [IsAlgClosed k] [Invertible (Nat.card G : k)]
    {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V) [ρ.IsIrreducible]
    (σ : Representation k G W)
    {T : Submodule (MonoidAlgebra k G) σ.asModule}
    [IsSimpleModule (MonoidAlgebra k G) T]
      [Decidable (Nonempty (T ≃ₗ[MonoidAlgebra k G] ρ.asModule))]
    {x : σ.asModule} (hx : x ∈ T) :
    isotypicProjector σ ρ.character (σ.asModuleEquiv x) =
      if Nonempty (T ≃ₗ[MonoidAlgebra k G] ρ.asModule) then σ.asModuleEquiv x else 0 := by
  classical
  let τ : Subrepresentation σ := Subrepresentation.ofSubmodule' T
  have hτ_asSub : τ.asSubmodule = T := rfl
  have hτ_atom : IsAtom τ := by
    rw [← Subrepresentation.isSimpleModule_asSubmodule_iff, hτ_asSub]
    infer_instance
  have hτ_irr : τ.toRepresentation.IsIrreducible := by
    rw [Representation.irreducible_iff_isSimpleModule_asModule]
    have hsimple_asSub : IsSimpleModule (MonoidAlgebra k G) τ.asSubmodule := by
      rw [hτ_asSub]
      infer_instance
    exact IsSimpleModule.congr (τ.asModuleEquivAsSubmodule)
  have hτ_fd : FiniteDimensional k τ.toSubmodule :=
    (τ.toRepresentation.asModuleEquiv).finiteDimensional
  have hequiv_iff : Nonempty (ρ.Equiv τ.toRepresentation) ↔
      Nonempty (T ≃ₗ[MonoidAlgebra k G] ρ.asModule) := by
    constructor
    · rintro ⟨e⟩
      let f : ρ.asModule ≃ₗ[MonoidAlgebra k G] τ.toRepresentation.asModule :=
        { toFun := fun y => τ.toRepresentation.asModuleEquiv.symm (e (ρ.asModuleEquiv y))
          invFun := fun z => ρ.asModuleEquiv.symm (e.symm (τ.toRepresentation.asModuleEquiv z))
          left_inv := fun y => by simp
          right_inv := fun z => by simp
          map_add' := fun y₁ y₂ => by simp
          map_smul' := fun r y => by
            apply τ.toRepresentation.asModuleEquiv.injective
            simp only [RingHom.id_apply, LinearEquiv.apply_symm_apply,
              Representation.asModuleEquiv_map_smul]
            exact e.toIntertwiningMap.apply_asAlgebraHom r (ρ.asModuleEquiv y) }
      exact ⟨(Subrepresentation.asModuleEquivAsSubmodule τ).symm.trans f.symm⟩
    · rintro ⟨e⟩
      let e' : τ.toRepresentation.asModule ≃ₗ[MonoidAlgebra k G] ρ.asModule :=
        (Subrepresentation.asModuleEquivAsSubmodule τ).trans e
      let lin : V ≃ₗ[k] τ.toSubmodule :=
        ρ.asModuleEquiv.symm.trans ((e'.symm.restrictScalars k).trans
          τ.toRepresentation.asModuleEquiv)
      refine ⟨Representation.Equiv.mk lin fun g => ?_⟩
      ext v
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, lin, LinearEquiv.trans_apply,
        LinearEquiv.restrictScalars_apply]
      have hsmul := e'.symm.map_smul (MonoidAlgebra.single g (1 : k)) (ρ.asModuleEquiv.symm v)
      have hlhs : τ.toRepresentation.asModuleEquiv
          (e'.symm (MonoidAlgebra.single g (1 : k) • ρ.asModuleEquiv.symm v)) =
          τ.toRepresentation.asModuleEquiv
            (e'.symm (ρ.asModuleEquiv.symm (ρ g v))) := by
        congr 2
        apply ρ.asModuleEquiv.injective
        rw [LinearEquiv.apply_symm_apply, Representation.asModuleEquiv_map_smul,
          Representation.asAlgebraHom_single_one, LinearEquiv.apply_symm_apply]
      have hrhs : τ.toRepresentation.asModuleEquiv
          (MonoidAlgebra.single g (1 : k) • e'.symm (ρ.asModuleEquiv.symm v)) =
          τ.toRepresentation g (τ.toRepresentation.asModuleEquiv
            (e'.symm (ρ.asModuleEquiv.symm v))) := by
        rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single_one]
      have hcongr := congrArg τ.toRepresentation.asModuleEquiv hsmul
      have heq := (hlhs.symm.trans hcongr).trans hrhs
      exact congrArg Subtype.val heq
  have hx_mem : (σ.asModuleEquiv x : W) ∈ τ.toSubmodule := hx
  let xsub : τ.toSubmodule := ⟨σ.asModuleEquiv x, hx_mem⟩
  have hact := congrArg (fun f : τ.toSubmodule →ₗ[k] τ.toSubmodule => (f xsub : W))
    (asAlgebraHom_centralIdempotentOfCharacter ρ τ.toRepresentation)
  rw [Subrepresentation.coe_toRepresentation_asAlgebraHom_apply] at hact
  change isotypicProjector σ ρ.character (σ.asModuleEquiv x) = _ at hact
  rw [hact]
  by_cases h1 : Nonempty (ρ.Equiv τ.toRepresentation)
  · have h2 : Nonempty (T ≃ₗ[MonoidAlgebra k G] ρ.asModule) := hequiv_iff.mp h1
    rw [ite_eq_left h1, ite_eq_left h2]
    rfl
  · have h2 : ¬ Nonempty (T ≃ₗ[MonoidAlgebra k G] ρ.asModule) := fun h => h1 (hequiv_iff.mpr h)
    rw [ite_eq_right h1, ite_eq_right h2]
    simp

private theorem isotypicProjector_eq_ite_on_simple'
    [IsAlgClosed k] [Invertible (Nat.card G : k)]
    {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V) [ρ.IsIrreducible]
    (σ : Representation k G W)
    {T : Submodule (MonoidAlgebra k G) σ.asModule}
    [IsSimpleModule (MonoidAlgebra k G) T]
      [Decidable (Nonempty (T ≃ₗ[MonoidAlgebra k G] ρ.asModule))]
    {x : σ.asModule} (hx : x ∈ T) :
    σ.asModuleEquiv.symm (isotypicProjector σ ρ.character (σ.asModuleEquiv x)) =
      if Nonempty (T ≃ₗ[MonoidAlgebra k G] ρ.asModule) then x else 0 := by
  classical
  have h := isotypicProjector_eq_ite_on_simple ρ σ hx
  apply σ.asModuleEquiv.injective
  rw [LinearEquiv.apply_symm_apply, h]
  split_ifs <;> simp

private theorem isotypicProjector_mod_smul
    (ρ_char : G → k) (hχ : ∀ g h : G, ρ_char (h * g * h⁻¹) = ρ_char g)
    (σ : Representation k G W) (r : MonoidAlgebra k G) (x : σ.asModule) :
    σ.asModuleEquiv.symm (isotypicProjector σ ρ_char (σ.asModuleEquiv (r • x))) =
      r • σ.asModuleEquiv.symm (isotypicProjector σ ρ_char (σ.asModuleEquiv x)) := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add r₁ r₂ ih₁ ih₂ => simp only [add_smul, map_add, ih₁, ih₂]
  | single g c =>
      have hcomm := LinearMap.congr_fun (isotypicProjector_comm σ ρ_char hχ g) (σ.asModuleEquiv x)
      apply σ.asModuleEquiv.injective
      simp only [LinearEquiv.apply_symm_apply, Representation.asModuleEquiv_map_smul,
        Representation.asAlgebraHom_single, LinearMap.smul_apply, map_smul]
      exact congrArg (c • ·) hcomm

/-- For ANY representation `σ : Representation k G W` (without finite-dimensionality on `W`) and
any finite-dimensional irreducible representation `ρ` over an algebraically closed field of coprime
order, the range of `isotypicProjector σ ρ.character` equals the `ρ.asModule`-isotypic component
of `σ.asModule` (with scalars restricted to `k`). -/
theorem range_isotypicProjector_eq_isotypicComponent
    [IsAlgClosed k] [Invertible (Nat.card G : k)]
    {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V) [ρ.IsIrreducible]
    (σ : Representation k G W) :
    LinearMap.range (isotypicProjector σ ρ.character) =
      (isotypicComponent (MonoidAlgebra k G) σ.asModule ρ.asModule).restrictScalars k := by
  classical
  have : NeZero (Nat.card G : k) := ⟨Invertible.ne_zero (Nat.card G : k)⟩
  have : IsSemisimpleModule (MonoidAlgebra k G) σ.asModule := inferInstance
  let P_mod : σ.asModule →ₗ[MonoidAlgebra k G] σ.asModule :=
    { toFun := fun x => σ.asModuleEquiv.symm (isotypicProjector σ ρ.character (σ.asModuleEquiv x))
      map_add' := fun x y => by simp
      map_smul' := fun r x => by
        exact isotypicProjector_mod_smul ρ.character (fun a b => ρ.char_conj a b) σ r x }
  have hP_range : LinearMap.range (isotypicProjector σ ρ.character) =
      (LinearMap.range P_mod).restrictScalars k := by
    ext w
    simp only [LinearMap.mem_range]
    constructor
    · rintro ⟨v, rfl⟩
      refine ⟨σ.asModuleEquiv.symm v, ?_⟩
      change σ.asModuleEquiv.symm (isotypicProjector σ ρ.character (σ.asModuleEquiv
        (σ.asModuleEquiv.symm v))) = σ.asModuleEquiv.symm (isotypicProjector σ ρ.character v)
      simp
    · rintro ⟨x, hx⟩
      refine ⟨σ.asModuleEquiv x, ?_⟩
      have hx' : σ.asModuleEquiv (P_mod x) = w := congrArg σ.asModuleEquiv hx
      simpa [P_mod] using hx'
  rw [hP_range]
  have hmod_eq : LinearMap.range P_mod =
      isotypicComponent (MonoidAlgebra k G) σ.asModule ρ.asModule := by
    set C := isotypicComponent (MonoidAlgebra k G) σ.asModule ρ.asModule
    have hC_mem : ∀ x ∈ C, P_mod x = x := by
      intro x hx
      have hle : C ≤ LinearMap.eqLocus P_mod LinearMap.id := by
        refine sSup_le ?_
        rintro m ⟨e⟩ y hy
        have : IsSimpleModule (MonoidAlgebra k G) m := IsSimpleModule.congr e
        have hact := isotypicProjector_eq_ite_on_simple' ρ σ hy
        rw [ite_eq_left ⟨e⟩] at hact
        exact hact
      exact hle hx
    have hmem_C : ∀ x : σ.asModule, P_mod x ∈ C := by
      let compl_C := sSup (isotypicComponents (MonoidAlgebra k G) σ.asModule \ {C})
      have hcompl : IsCompl C compl_C :=
        IsSemisimpleModule.isCompl_isotypicComponent_sSup_sdiff ρ.asModule
      intro x
      obtain ⟨y, hyC, z, hz_compl, rfl⟩ := Submodule.mem_sup.mp (hcompl.codisjoint.eq_top ▸
        Submodule.mem_top (x := x))
      rw [map_add, hC_mem y hyC]
      have hcompl_le : compl_C ≤ LinearMap.ker P_mod := by
        refine sSup_le ?_
        rintro d ⟨⟨T, hT, rfl⟩, hd_ne⟩
        have hd_le_compl : isotypicComponent (MonoidAlgebra k G) σ.asModule T ≤ compl_C :=
          le_sSup ⟨⟨T, hT, rfl⟩, hd_ne⟩
        refine sSup_le ?_
        rintro m ⟨e⟩ v hv
        have : IsSimpleModule (MonoidAlgebra k G) m := IsSimpleModule.congr e
        have hnot : ¬ Nonempty (m ≃ₗ[MonoidAlgebra k G] ρ.asModule) := by
          rintro ⟨em⟩
          have hm_le_C : m ≤ C := le_sSup ⟨em⟩
          have hm_le_d : m ≤ isotypicComponent (MonoidAlgebra k G) σ.asModule T := le_sSup ⟨e⟩
          have hm_le_compl : m ≤ compl_C := hm_le_d.trans hd_le_compl
          have hm_bot : m = ⊥ :=
            le_antisymm ((le_inf hm_le_C hm_le_compl).trans hcompl.disjoint.le_bot) bot_le
          have hnt := IsSimpleModule.nontrivial (MonoidAlgebra k G) m
          exact (Submodule.nontrivial_iff_ne_bot.mp hnt) hm_bot
        have hact := isotypicProjector_eq_ite_on_simple' ρ σ hv
        rw [ite_eq_right hnot] at hact
        exact hact
      have hz0 : P_mod z = 0 := hcompl_le hz_compl
      rw [hz0, add_zero]
      exact hyC
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      exact hmem_C x
    · intro x hx
      exact ⟨x, hC_mem x hx⟩
  rw [hmod_eq]

/-- The range of `isotypicProjector σ ρ.character` is all of `W` if and only if `σ.asModule` is
isotypic of type `ρ.asModule`. -/
theorem range_isotypicProjector_eq_top_iff
    [IsAlgClosed k] [Invertible (Nat.card G : k)]
    {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V) [ρ.IsIrreducible]
    (σ : Representation k G W) :
    LinearMap.range (isotypicProjector σ ρ.character) = ⊤ ↔
      IsIsotypicOfType (MonoidAlgebra k G) σ.asModule ρ.asModule := by
  have : NeZero (Nat.card G : k) := ⟨Invertible.ne_zero (Nat.card G : k)⟩
  have : IsSemisimpleModule (MonoidAlgebra k G) σ.asModule := inferInstance
  have hcomp := range_isotypicProjector_eq_isotypicComponent ρ σ
  have heq : LinearMap.range (isotypicProjector σ ρ.character) = ⊤ ↔
      isotypicComponent (MonoidAlgebra k G) σ.asModule ρ.asModule = ⊤ := by
    constructor
    · intro h
      rw [eq_top_iff]
      intro x _
      have hx : σ.asModuleEquiv x ∈ LinearMap.range (isotypicProjector σ ρ.character) := by
        rw [h]
        exact Submodule.mem_top
      rw [hcomp] at hx
      exact hx
    · intro h
      rw [eq_top_iff]
      intro w _
      rw [hcomp]
      change σ.asModuleEquiv.symm w ∈ isotypicComponent (MonoidAlgebra k G) σ.asModule ρ.asModule
      rw [h]
      exact Submodule.mem_top
  rw [heq, isotypicComponent_eq_top_iff]

/-- The ranges of the canonical isotypic projectors attached to pairwise inequivalent irreducible
representations form a lattice-independent family of subspaces. -/
theorem isotypic_decomposition_iSupIndep
    [IsAlgClosed k] [Invertible (Nat.card G : k)]
    {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, FiniteDimensional k (V i)]
    (ρ : ∀ i, Representation k G (V i)) [∀ i, (ρ i).IsIrreducible]
    (hind : Pairwise fun i j => IsEmpty ((ρ i).Equiv (ρ j)))
    (σ : Representation k G W) :
    iSupIndep fun i => LinearMap.range (isotypicProjector σ (ρ i).character) := by
  have hS : ∀ i j, Nonempty ((ρ i).asModule ≃ₗ[MonoidAlgebra k G] (ρ j).asModule) → i = j := by
    intro i j ⟨e⟩
    by_contra hij
    have hne : IsEmpty ((ρ i).Equiv (ρ j)) := hind hij
    let φ : (ρ i).Equiv (ρ j) :=
      Representation.Equiv.mk
        ((ρ i).asModuleEquiv.symm.trans ((e.restrictScalars k).trans (ρ j).asModuleEquiv))
        fun g => by
          ext v
          simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
            LinearEquiv.restrictScalars_apply]
          have hsmul := e.map_smul (MonoidAlgebra.single g (1 : k)) ((ρ i).asModuleEquiv.symm v)
          have h1 : (ρ j).asModuleEquiv (e (MonoidAlgebra.single g (1 : k) •
              (ρ i).asModuleEquiv.symm v)) =
              (ρ j).asModuleEquiv (e ((ρ i).asModuleEquiv.symm ((ρ i) g v))) := by
            congr 2
            apply (ρ i).asModuleEquiv.injective
            rw [LinearEquiv.apply_symm_apply, Representation.asModuleEquiv_map_smul,
              Representation.asAlgebraHom_single_one, LinearEquiv.apply_symm_apply]
          have h2 : (ρ j).asModuleEquiv (MonoidAlgebra.single g (1 : k) •
              e ((ρ i).asModuleEquiv.symm v)) =
              (ρ j) g ((ρ j).asModuleEquiv (e ((ρ i).asModuleEquiv.symm v))) := by
            rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single_one]
          exact (h1.symm.trans (congrArg (ρ j).asModuleEquiv hsmul)).trans h2
    exact hne.false φ
  have hind_mod := TauCeti.iSupIndep_isotypicComponent (MonoidAlgebra k G) σ.asModule
    (fun i => (ρ i).asModule) hS
  rw [iSupIndep_def] at hind_mod ⊢
  intro i
  rw [disjoint_iff]
  ext w
  simp only [Submodule.mem_inf, Submodule.mem_bot]
  have hmem_range : ∀ j (v : W), v ∈ LinearMap.range (isotypicProjector σ (ρ j).character) ↔
      σ.asModuleEquiv.symm v ∈ isotypicComponent (MonoidAlgebra k G) σ.asModule (ρ j).asModule := by
    intro j v
    rw [range_isotypicProjector_eq_isotypicComponent]
    rfl
  constructor
  · rintro ⟨hwi, hwj⟩
    have h1 : σ.asModuleEquiv.symm w ∈
        isotypicComponent (MonoidAlgebra k G) σ.asModule (ρ i).asModule :=
      (hmem_range i w).mp hwi
    have hsup_le : (⨆ j, ⨆ (_ : j ≠ i), LinearMap.range (isotypicProjector σ (ρ j).character)) ≤
        Submodule.map σ.asModuleEquiv.toLinearMap
          ((⨆ j, ⨆ (_ : j ≠ i),
            isotypicComponent (MonoidAlgebra k G) σ.asModule (ρ j).asModule).restrictScalars k)
              := by
      refine iSup_le fun j => iSup_le fun hji => ?_
      intro v hv
      refine ⟨σ.asModuleEquiv.symm v, ?_, ?_⟩
      · exact Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hji ((hmem_range j v).mp hv))
      · exact LinearEquiv.apply_symm_apply σ.asModuleEquiv v
    obtain ⟨x, hx2, hxw⟩ := hsup_le hwj
    have h2 : σ.asModuleEquiv.symm w ∈ ⨆ j, ⨆ (_ : j ≠ i),
        isotypicComponent (MonoidAlgebra k G) σ.asModule (ρ j).asModule := by
      have hxw' : x = σ.asModuleEquiv.symm w := by
        apply σ.asModuleEquiv.injective
        simpa using hxw
      rw [← hxw']
      exact hx2
    have hbot : σ.asModuleEquiv.symm w ∈ (⊥ : Submodule (MonoidAlgebra k G) σ.asModule) := by
      have hdisj := hind_mod i
      rw [disjoint_iff] at hdisj
      rw [← hdisj]
      exact ⟨h1, h2⟩
    rw [Submodule.mem_bot] at hbot
    exact σ.asModuleEquiv.symm.injective (by simpa using hbot)
  · rintro rfl
    exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩

/-- The ranges of the canonical isotypic projectors attached to a complete pairwise inequivalent
family of irreducible representations span the entire representation space `W`. -/
theorem isotypic_decomposition_iSup_eq_top
    [IsAlgClosed k] [Invertible (Nat.card G : k)]
    {ι : Type*} [Finite ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, FiniteDimensional k (V i)]
    (ρ : ∀ i, Representation k G (V i)) [∀ i, (ρ i).IsIrreducible]
    (hind : Pairwise fun i j => IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G))
    (σ : Representation k G W) :
    ⨆ i : ι, LinearMap.range (isotypicProjector σ (ρ i).character) = ⊤ := by
  have : Fintype ι := Fintype.ofFinite ι
  rw [eq_top_iff]
  intro w _
  have hsum := LinearMap.congr_fun (sum_isotypicProjector_eq_id ρ hind hcard σ) w
  rw [LinearMap.sum_apply, LinearMap.id_apply] at hsum
  rw [← hsum]
  exact Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i (LinearMap.mem_range_self _ w)

end IsotypicProjectors

/-! ### Section 5: Concrete Non-Vacuity & Sharpness Witnesses -/

section Witnesses

/-- **Positive Maschke witness**: `ℚ[C₂]` is a semisimple ring because `2` is invertible in `ℚ`. -/
theorem isSemisimpleRing_monoidAlgebra_rat_zmodTwo :
    IsSemisimpleRing (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) := by
  apply isSemisimpleRing_monoidAlgebra_of_isUnit_card
  norm_num [Fintype.card_multiplicative, ZMod.card]

/-- **Negative Maschke converse witness**: `(ZMod 2)[C₂]` is not semisimple because `2 = 0` in
`ZMod 2`. -/
theorem not_isSemisimpleRing_monoidAlgebra_zmodTwo :
    ¬ IsSemisimpleRing (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2))) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [isSemisimpleRing_monoidAlgebra_iff_ne_zero (ZMod 2) (Multiplicative (ZMod 2))]
  simp only [Fintype.card_multiplicative, ZMod.card, Nat.cast_ofNat, ne_eq, not_not]
  exact CharP.cast_eq_zero (ZMod 2) 2

/-- The trivial character on `C₂ = Multiplicative (ZMod 2)` over `ℂ`. -/
@[expose] noncomputable def zmodTwoTrivialChar : Multiplicative (ZMod 2) → ℂ :=
  fun _ => 1

/-- The sign character on `C₂ = Multiplicative (ZMod 2)` over `ℂ`. -/
@[expose] noncomputable def zmodTwoSignChar : Multiplicative (ZMod 2) → ℂ :=
  fun g => if g = 1 then 1 else -1

@[simp]
theorem zmodTwoTrivialChar_apply (g : Multiplicative (ZMod 2)) :
    zmodTwoTrivialChar g = 1 :=
  rfl

@[simp]
theorem zmodTwoSignChar_apply (g : Multiplicative (ZMod 2)) :
    zmodTwoSignChar g = if g = 1 then 1 else -1 :=
  rfl

/-- Central idempotent for the trivial character of `C₂ = Multiplicative (ZMod 2)` over `ℂ`. -/
@[expose] noncomputable def zmodTwoTrivialIdempotent :
    MonoidAlgebra ℂ (Multiplicative (ZMod 2)) :=
  centralIdempotentOfCharacter zmodTwoTrivialChar

/-- Central idempotent for the sign character of `C₂ = Multiplicative (ZMod 2)` over `ℂ`. -/
@[expose] noncomputable def zmodTwoSignIdempotent :
    MonoidAlgebra ℂ (Multiplicative (ZMod 2)) :=
  centralIdempotentOfCharacter zmodTwoSignChar

theorem zmodTwoTrivialIdempotent_def :
    zmodTwoTrivialIdempotent = centralIdempotentOfCharacter zmodTwoTrivialChar :=
  rfl

theorem zmodTwoSignIdempotent_def :
    zmodTwoSignIdempotent = centralIdempotentOfCharacter zmodTwoSignChar :=
  rfl

private theorem zmodTwo_sum_eq {α : Type*} [AddCommMonoid α]
    (f : Multiplicative (ZMod 2) → α) :
    ∑ g : Multiplicative (ZMod 2), f g =
      f (Multiplicative.ofAdd 0) + f (Multiplicative.ofAdd 1) := by
  have huniv : (Finset.univ : Finset (Multiplicative (ZMod 2))) =
      {Multiplicative.ofAdd 0, Multiplicative.ofAdd 1} := by
    ext g
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hcases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases hcases (Multiplicative.toAdd g) with h | h
    · left; exact Multiplicative.toAdd.injective (by simpa using h)
    · right; exact Multiplicative.toAdd.injective (by simpa using h)
  have hne : (Multiplicative.ofAdd (0 : ZMod 2)) ≠ Multiplicative.ofAdd (1 : ZMod 2) := by
    intro h
    have h' := congrArg Multiplicative.toAdd h
    simp at h'
  rw [huniv, Finset.sum_pair hne]

private theorem zmodTwo_ofAdd_one_mul_self :
    Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) =
      Multiplicative.ofAdd (0 : ZMod 2) := by
  apply Multiplicative.toAdd.injective
  change (1 : ZMod 2) + 1 = 0
  decide

private theorem zmodTwo_ofAdd_zero_eq_one :
    Multiplicative.ofAdd (0 : ZMod 2) = 1 :=
  ofAdd_zero

private theorem zmodTwo_ofAdd_one_ne_one :
    Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by
  intro h
  have h' := congrArg Multiplicative.toAdd h
  simp at h'

theorem zmodTwoTrivialIdempotent_eq :
    zmodTwoTrivialIdempotent =
      (2 : ℂ)⁻¹ • (1 + MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : ℂ)) := by
  rw [zmodTwoTrivialIdempotent_def, centralIdempotentOfCharacter_def]
  simp only [zmodTwoTrivialChar_apply, one_mul, Fintype.card_multiplicative, ZMod.card,
    Nat.cast_ofNat]
  rw [zmodTwo_sum_eq]
  simp [MonoidAlgebra.one_def]

theorem zmodTwoSignIdempotent_eq :
    zmodTwoSignIdempotent =
      (2 : ℂ)⁻¹ • (1 - MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : ℂ)) := by
  rw [zmodTwoSignIdempotent_def, centralIdempotentOfCharacter_def]
  simp only [zmodTwoSignChar_apply, ↓reduceIte, one_mul, Fintype.card_multiplicative, ZMod.card,
    Nat.cast_ofNat]
  rw [zmodTwo_sum_eq]
  have hinv1 : (Multiplicative.ofAdd (1 : ZMod 2))⁻¹ = Multiplicative.ofAdd (1 : ZMod 2) := by
    rw [← ofAdd_neg]
    congr 1
  simp only [zmodTwo_ofAdd_zero_eq_one, inv_one, ↓reduceIte, hinv1,
    ite_eq_right (fun h => absurd h zmodTwo_ofAdd_one_ne_one),
    MonoidAlgebra.one_def, MonoidAlgebra.single_neg, sub_eq_add_neg]

/-- The explicit central idempotents of `C₂` over `ℂ` lie in the center, are nonzero idempotents,
are mutually orthogonal, and sum to `1`. -/
theorem zmodTwoIdempotents_complete_orthogonal :
    zmodTwoTrivialIdempotent ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ (Multiplicative (ZMod 2))) ∧
      zmodTwoSignIdempotent ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ (Multiplicative (ZMod 2))) ∧
      IsIdempotentElem zmodTwoTrivialIdempotent ∧
      IsIdempotentElem zmodTwoSignIdempotent ∧
      zmodTwoTrivialIdempotent ≠ 0 ∧
      zmodTwoSignIdempotent ≠ 0 ∧
      zmodTwoTrivialIdempotent * zmodTwoSignIdempotent = 0 ∧
      zmodTwoTrivialIdempotent + zmodTwoSignIdempotent = 1 := by
  have hcent1 : zmodTwoTrivialIdempotent ∈
      Subalgebra.center ℂ (MonoidAlgebra ℂ (Multiplicative (ZMod 2))) :=
    centralIdempotentOfCharacter_mem_center zmodTwoTrivialChar fun _ _ => rfl
  have hcent2 : zmodTwoSignIdempotent ∈
      Subalgebra.center ℂ (MonoidAlgebra ℂ (Multiplicative (ZMod 2))) :=
    centralIdempotentOfCharacter_mem_center zmodTwoSignChar fun g h => by
      simp [zmodTwoSignChar_apply, mul_assoc]
  set σ : MonoidAlgebra ℂ (Multiplicative (ZMod 2)) :=
    MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : ℂ)
  have hσ2 : σ * σ = 1 := by
    simp [σ, MonoidAlgebra.single_mul_single, zmodTwo_ofAdd_one_mul_self, MonoidAlgebra.one_def]
  have hid1 : IsIdempotentElem zmodTwoTrivialIdempotent := by
    rw [IsIdempotentElem, zmodTwoTrivialIdempotent_eq]
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
    have hexp : (1 + σ) * (1 + σ) = (2 : ℂ) • (1 + σ) := by
      calc
        (1 + σ) * (1 + σ) = 1 + σ + (σ + σ * σ) := by noncomm_ring
        _ = 1 + σ + (σ + 1) := by rw [hσ2]
        _ = (2 : ℂ) • (1 + σ) := by module
    change ((2 : ℂ)⁻¹ * (2 : ℂ)⁻¹) • ((1 + σ) * (1 + σ)) = (2 : ℂ)⁻¹ • (1 + σ)
    rw [hexp, smul_smul]
    congr 1
    norm_num
  have hid2 : IsIdempotentElem zmodTwoSignIdempotent := by
    rw [IsIdempotentElem, zmodTwoSignIdempotent_eq]
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
    have hexp : (1 - σ) * (1 - σ) = (2 : ℂ) • (1 - σ) := by
      calc
        (1 - σ) * (1 - σ) = 1 - σ - (σ - σ * σ) := by noncomm_ring
        _ = 1 - σ - (σ - 1) := by rw [hσ2]
        _ = (2 : ℂ) • (1 - σ) := by module
    change ((2 : ℂ)⁻¹ * (2 : ℂ)⁻¹) • ((1 - σ) * (1 - σ)) = (2 : ℂ)⁻¹ • (1 - σ)
    rw [hexp, smul_smul]
    congr 1
    norm_num
  have hne1 : zmodTwoTrivialIdempotent ≠ 0 := by
    intro h
    have hc := congrArg (fun z : MonoidAlgebra ℂ (Multiplicative (ZMod 2)) => z.coeff 1) h
    rw [zmodTwoTrivialIdempotent_eq] at hc
    simp [MonoidAlgebra.one_def] at hc
  have hne2 : zmodTwoSignIdempotent ≠ 0 := by
    intro h
    have hc := congrArg (fun z : MonoidAlgebra ℂ (Multiplicative (ZMod 2)) => z.coeff 1) h
    rw [zmodTwoSignIdempotent_eq] at hc
    simp [MonoidAlgebra.one_def] at hc
  have horth : zmodTwoTrivialIdempotent * zmodTwoSignIdempotent = 0 := by
    rw [zmodTwoTrivialIdempotent_eq, zmodTwoSignIdempotent_eq, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, smul_smul]
    change ((2 : ℂ)⁻¹ * (2 : ℂ)⁻¹) • ((1 + σ) * (1 - σ)) = 0
    have hmul : (1 + σ) * (1 - σ) = 0 := by
      calc
        (1 + σ) * (1 - σ) = 1 - σ * σ := by noncomm_ring
        _ = 1 - 1 := by rw [hσ2]
        _ = 0 := sub_self 1
    rw [hmul, smul_zero]
  have hsum : zmodTwoTrivialIdempotent + zmodTwoSignIdempotent = 1 := by
    rw [zmodTwoTrivialIdempotent_eq, zmodTwoSignIdempotent_eq, ← smul_add]
    change (2 : ℂ)⁻¹ • ((1 + σ) + (1 - σ)) = 1
    have hadd : (1 + σ) + (1 - σ) = (2 : ℂ) • (1 : MonoidAlgebra ℂ (Multiplicative (ZMod 2))) := by
      module
    rw [hadd, smul_smul]
    norm_num
  exact ⟨hcent1, hcent2, hid1, hid2, hne1, hne2, horth, hsum⟩

end Witnesses

end RepresentationTheory.InvariantMaschke
