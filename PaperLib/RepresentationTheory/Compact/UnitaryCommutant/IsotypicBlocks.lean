module

public import PaperLib.RepresentationTheory.Compact.UnitaryCommutant.Basic
public import TauCeti.RepresentationTheory.CharacterTable.IsotypicProjection

import Mathlib.RingTheory.SimpleRing.Matrix
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.CharacterTable.IdempotentDecomposition
import TauCeti.RepresentationTheory.CharacterTable.IrreducibleClassification
import TauCeti.RingTheory.Semisimple.Multiplicity

/-!
# Isotypic Projectors, Compressed Block Ranks, and Irreducibility Criteria

Orthogonal isotypic projectors `PaperLib.Representation.unitaryIsotypicProj`, isotypic subspaces
`PaperLib.Representation.unitaryIsotypicSubspace`, minimal central projections and unique center
decompositions in `Z(A_σ) = Z(End_G(H))`, generic real central eigenspace separation,
compressed block rank formulas (`d_ρ^2`, `m_ρ^2`), divisibility `d_ρ ∣ dim H_ρ`,
sum-of-squares identities, the Schur irreducibility vs compressed commutant rank-one criterion
with forced multiplets, and `[Nontrivial]` witnesses on `ℂ²` and `ℂ³`.

## Main declarations

- `PaperLib.StarSubalgebra.compressedSubmodule`,
  `PaperLib.StarSubalgebra.linearEquivPiCompressedSubmodule`,
  `PaperLib.StarSubalgebra.finrank_eq_sum_finrank_compressedSubmodule`
- `PaperLib.Representation.unitaryIsotypicSubspace`,
  `PaperLib.Representation.unitaryIsotypicSubrep`,
  `PaperLib.Representation.unitaryIsotypicProj`,
  `PaperLib.Representation.presentIsotypicIndices`
- `PaperLib.Representation.isMinimalProj_vnaCenter_groupAlgebraImage_unitaryIsotypicProj`,
  `PaperLib.Representation.basisVnaCenterOfCompleteFamily`,
  `PaperLib.Representation.existsUnique_vnaCenter_eq_sum_unitaryIsotypicProj`,
  `PaperLib.Representation.eigenspace_sum_real_smul_unitaryIsotypicProj`
- `PaperLib.Representation.finrank_unitaryIsotypicSubspace_eq_mul`,
  `PaperLib.Representation.finrank_dvd_finrank_unitaryIsotypicSubspace`,
  `PaperLib.Representation.finrank_compressedSubmodule_groupAlgebraImage_of_ne_zero`,
  `PaperLib.Representation.finrank_compressedSubmodule_commutant_unitaryIsotypicProj`,
  `PaperLib.Representation.finrank_groupAlgebraImageStarSubalgebra_eq_sum`,
  `PaperLib.Representation.finrank_commutantStarSubalgebra_eq_sum`,
  `PaperLib.Representation.finrank_vnaCenter_eq_card_presentIsotypicIndices`
- `PaperLib.Representation.commutantRangeSubrep`,
  `PaperLib.Representation.compressedCommutantLinearEquivEndSubalgebra`,
  `PaperLib.Representation.isIrreducible_commutantRangeSubrep_iff_finrank_compressed_eq_one`,
  `PaperLib.Representation.exists_smul_compressed_of_isIrreducible`,
  `PaperLib.Representation.forcedMultiplet_of_isIrreducible_of_two_le_finrank`
- `PaperLib.Representation.zmodTwoSignDiag`, `PaperLib.Representation.zmodTwoSplitOp`,
  `PaperLib.Representation.zmodTwoSignDiag_nonscalar_yet_reducible`,
  `PaperLib.Representation.trivProjEuclideanThree`,
  `PaperLib.Representation.stdProjEuclideanThree`
-/

public section

open scoped InnerProductSpace InnerProduct MonoidAlgebra Matrix

namespace PaperLib

/-! ### Section 1: Compressed Operator Submodules and Central Block Splitting -/

namespace StarSubalgebra
section Compression

variable {K B : Type*} [CommSemiring K] [StarRing K] [Semiring B] [StarRing B]
  [Algebra K B] [StarModule K B]

/-- The compressed `K`-submodule `{P * A * P | A ∈ M}` of a `$*$`-subalgebra `M` by `P : B`. -/
@[expose] def compressedSubmodule (P : B) (M : StarSubalgebra K B) : Submodule K B :=
  M.toSubalgebra.toSubmodule.map (LinearMap.mulLeftRight K (P, P))
/-- Definitional unfolding of `StarSubalgebra.compressedSubmodule`. -/
theorem compressedSubmodule_def (P : B) (M : StarSubalgebra K B) :
    compressedSubmodule P M = M.toSubalgebra.toSubmodule.map (LinearMap.mulLeftRight K (P, P)) :=
  rfl
@[grind =] theorem mem_compressedSubmodule_iff {P : B} {M : StarSubalgebra K B} {x : B} :
    x ∈ compressedSubmodule P M ↔ ∃ A ∈ M, P * A * P = x := by simp [compressedSubmodule_def]
/-- Sandwiching an element of `M` by `P` lands in `compressedSubmodule P M`. -/
theorem mul_mul_mem_compressedSubmodule {P : B} {M : StarSubalgebra K B} {A : B} (hA : A ∈ M) :
    P * A * P ∈ compressedSubmodule P M := mem_compressedSubmodule_iff.mpr ⟨A, hA, rfl⟩
@[simp] theorem compressedSubmodule_zero (M : StarSubalgebra K B) :
    compressedSubmodule (0 : B) M = ⊥ := by
  ext x; simp only [mem_compressedSubmodule_iff, zero_mul, Submodule.mem_bot]
  exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨0, zero_mem M, h.symm⟩⟩
@[simp] theorem compressedSubmodule_one (M : StarSubalgebra K B) :
    compressedSubmodule (1 : B) M = M.toSubalgebra.toSubmodule := by
  ext x; simp [mem_compressedSubmodule_iff]
/-- When `P ∈ M`, `compressedSubmodule P M ≤ M.toSubalgebra.toSubmodule`. -/
theorem compressedSubmodule_le_toSubmodule {P : B} {M : StarSubalgebra K B} (hP : P ∈ M) :
    compressedSubmodule P M ≤ M.toSubalgebra.toSubmodule := by
  rintro _ h; obtain ⟨A, hA, rfl⟩ := mem_compressedSubmodule_iff.mp h
  exact M.mul_mem (M.mul_mem hP hA) hP
/-- Fixed-point membership characterization when `P ∈ M` is idempotent. -/
theorem mem_compressedSubmodule_iff_of_mem {P : B} {M : StarSubalgebra K B}
    (hP : P ∈ M) (hidem : IsIdempotentElem P) {x : B} :
    x ∈ compressedSubmodule P M ↔ x ∈ M ∧ P * x * P = x := by
  rw [mem_compressedSubmodule_iff]
  exact ⟨fun ⟨A, hA, hx⟩ ↦ ⟨hx ▸ M.mul_mem (M.mul_mem hP hA) hP,
      by rw [← hx, ← mul_assoc, ← mul_assoc, hidem.eq, mul_assoc, hidem.eq]⟩,
    fun ⟨hxM, hfix⟩ ↦ ⟨x, hxM, hfix⟩⟩

/-- Orthogonal central decomposition of `M` along central idempotents. -/
def linearEquivPiCompressedSubmodule {ι : Type*} [Fintype ι] (M : StarSubalgebra K B)
    (P : ι → B) (hPM : ∀ i, P i ∈ M) (hcomm : ∀ i, ∀ a ∈ M, P i * a = a * P i)
    (hidem : ∀ i, IsIdempotentElem (P i)) (horth : ∀ i j, i ≠ j → P i * P j = 0)
    (hsum : ∑ i, P i = 1) :
    M.toSubalgebra.toSubmodule ≃ₗ[K] ∀ i, compressedSubmodule (P i) M where
  toFun a i := ⟨P i * a.1 * P i, mul_mul_mem_compressedSubmodule a.2⟩
  invFun f := ⟨∑ i, (f i : B), sum_mem fun i _ ↦ compressedSubmodule_le_toSubmodule (hPM i) (f i).2⟩
  left_inv a := Subtype.ext <| by
    have ht : ∀ i, P i * a.1 * P i = P i * a.1 := fun i ↦ by
      rw [mul_assoc, ← hcomm i a.1 a.2, ← mul_assoc, (hidem i).eq]
    simp_rw [ht, ← Finset.sum_mul, hsum, one_mul]
  right_inv f := funext fun j ↦ Subtype.ext <| by
    change P j * (∑ i, (f i : B)) * P j = (f j : B)
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single j
      (fun i _ hij ↦ by
        obtain ⟨_, _, hA⟩ := mem_compressedSubmodule_iff.mp (f i).2
        rw [← hA, ← mul_assoc, ← mul_assoc, horth j i hij.symm, zero_mul, zero_mul, zero_mul])
      (fun hj ↦ (hj (Finset.mem_univ j)).elim)]
    exact ((mem_compressedSubmodule_iff_of_mem (hPM j) (hidem j)).mp (f j).2).2
  map_add' _ _ := funext fun _ ↦ Subtype.ext <| by simp [mul_add, add_mul]
  map_smul' _ _ := funext fun _ ↦ Subtype.ext <| by dsimp; rw [mul_smul_comm, smul_mul_assoc]

/-- Dimension additivity over compressed blocks along central idempotents. -/
theorem finrank_eq_sum_finrank_compressedSubmodule {F C : Type*} [Field F] [StarRing F] [Ring C]
    [StarRing C] [Algebra F C] [StarModule F C] [FiniteDimensional F C] {ι : Type*} [Fintype ι]
    (M : StarSubalgebra F C) (P : ι → C) (hPM : ∀ i, P i ∈ M)
    (hcomm : ∀ i, ∀ a ∈ M, P i * a = a * P i) (hidem : ∀ i, IsIdempotentElem (P i))
    (horth : ∀ i j, i ≠ j → P i * P j = 0) (hsum : ∑ i, P i = 1) :
    Module.finrank F M = ∑ i, Module.finrank F (compressedSubmodule (P i) M) := by
  have : ∀ i, FiniteDimensional F (compressedSubmodule (P i) M) := fun _ ↦
    Submodule.finiteDimensional_of_le (le_top : compressedSubmodule _ _ ≤ ⊤)
  change Module.finrank F M.toSubalgebra.toSubmodule = _
  rw [(linearEquivPiCompressedSubmodule M P hPM hcomm hidem horth hsum).finrank_eq,
    Module.finrank_pi_fintype F]

end Compression
end StarSubalgebra

/-! ### Section 2: Isotypic Subspaces, Projectors, and Central Decomposition -/

namespace Representation
open _root_.Representation (mem_endSubalgebra_iff intertwiningLinearEquivEndSubalgebra
  isOfRealType_iff_finrank_eq_one)

section IsotypicSubspace

variable {G V H : Type*} [Monoid G] [AddCommGroup V] [Module ℂ V] [AddCommGroup H] [Module ℂ H]

/-- The `ρ`-isotypic `ℂ`-subspace of `σ : Representation ℂ G H`. -/
@[expose] noncomputable def unitaryIsotypicSubspace (ρ : Representation ℂ G V)
    (σ : Representation ℂ G H) : Submodule ℂ H :=
  ((isotypicComponent ℂ[G] σ.asModule ρ.asModule).restrictScalars ℂ).comap
    σ.asModuleEquiv.symm.toLinearMap
/-- Definitional unfolding of `Representation.unitaryIsotypicSubspace`. -/
theorem unitaryIsotypicSubspace_def (ρ : Representation ℂ G V) (σ : Representation ℂ G H) :
    unitaryIsotypicSubspace ρ σ = ((isotypicComponent ℂ[G] σ.asModule ρ.asModule).restrictScalars
      ℂ).comap σ.asModuleEquiv.symm.toLinearMap := rfl
@[simp, grind =] theorem mem_unitaryIsotypicSubspace_iff {ρ : Representation ℂ G V}
    {σ : Representation ℂ G H} {v : H} :
    v ∈ unitaryIsotypicSubspace ρ σ ↔
      σ.asModuleEquiv.symm v ∈ isotypicComponent ℂ[G] σ.asModule ρ.asModule := Iff.rfl
/-- Equivalent representations cut out the same isotypic subspace of `σ`. -/
theorem unitaryIsotypicSubspace_eq_of_equiv {V' : Type*} [AddCommGroup V'] [Module ℂ V']
    {ρ₁ : Representation ℂ G V} {ρ₂ : Representation ℂ G V'} (e : ρ₁.Equiv ρ₂)
    (σ : Representation ℂ G H) : unitaryIsotypicSubspace ρ₁ σ = unitaryIsotypicSubspace ρ₂ σ := by
  rw [unitaryIsotypicSubspace_def, unitaryIsotypicSubspace_def,
    (TauCeti.Representation.asModuleLinearEquivOfEquiv e).isotypicComponent_eq]
/-- The isotypic subspace `unitaryIsotypicSubspace ρ σ` is `G`-invariant under `σ`. -/
theorem unitaryIsotypicSubspace_invariant (ρ : Representation ℂ G V) (σ : Representation ℂ G H)
    (g : G) {v : H} (hv : v ∈ unitaryIsotypicSubspace ρ σ) :
    σ g v ∈ unitaryIsotypicSubspace ρ σ := by
  rw [mem_unitaryIsotypicSubspace_iff] at hv ⊢
  have hsmul : σ.asModuleEquiv.symm (σ g v) = MonoidAlgebra.of ℂ G g • σ.asModuleEquiv.symm v :=
    σ.asModuleEquiv.injective (by rw [LinearEquiv.apply_symm_apply,
      Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_of,
      LinearEquiv.apply_symm_apply])
  rw [hsmul]; exact Submodule.smul_mem _ _ hv
/-- The `ρ`-isotypic subspace bundled as a `Subrepresentation σ`. -/
@[expose] noncomputable def unitaryIsotypicSubrep (ρ : Representation ℂ G V)
    (σ : Representation ℂ G H) : Subrepresentation σ :=
  ⟨unitaryIsotypicSubspace ρ σ, fun g _ hv ↦ unitaryIsotypicSubspace_invariant ρ σ g hv⟩
@[simp, grind =] theorem toSubmodule_unitaryIsotypicSubrep (ρ : Representation ℂ G V)
    (σ : Representation ℂ G H) :
    (unitaryIsotypicSubrep ρ σ).toSubmodule = unitaryIsotypicSubspace ρ σ := rfl
/-- Multiplicity-degree factorization `dim H_ρ = m_ρ * dim V`. -/
theorem finrank_unitaryIsotypicSubspace_eq_mul [FiniteDimensional ℂ V] [FiniteDimensional ℂ H]
    (ρ : Representation ℂ G V) [ρ.IsIrreducible] (σ : Representation ℂ G H) :
    Module.finrank ℂ (unitaryIsotypicSubspace ρ σ) =
      Module.finrank ℂ (ρ.IntertwiningMap σ) * Module.finrank ℂ V := by
  let _ : IsSimpleModule ℂ[G] ρ.asModule := inferInstance
  have _ : FiniteDimensional ℂ ρ.asModule := Module.Finite.equiv ρ.asModuleEquiv
  have _ : FiniteDimensional ℂ σ.asModule := Module.Finite.equiv σ.asModuleEquiv
  let eSub : unitaryIsotypicSubspace ρ σ ≃ₗ[ℂ]
      ((isotypicComponent ℂ[G] σ.asModule ρ.asModule).restrictScalars ℂ) :=
    { toFun v := ⟨σ.asModuleEquiv.symm v.1, v.2⟩
      invFun x := ⟨σ.asModuleEquiv x.1, by
        change σ.asModuleEquiv.symm (σ.asModuleEquiv x.1) ∈ _
        rw [LinearEquiv.symm_apply_apply]; exact x.2⟩
      left_inv v := Subtype.ext (σ.asModuleEquiv.apply_symm_apply v.1)
      right_inv x := Subtype.ext (σ.asModuleEquiv.symm_apply_apply x.1)
      map_add' _ _ := Subtype.ext (σ.asModuleEquiv.symm.map_add _ _)
      map_smul' c _ := Subtype.ext (σ.asModuleEquiv.symm.map_smul c _) }
  rw [eSub.finrank_eq]
  change Module.finrank ℂ (isotypicComponent ℂ[G] σ.asModule ρ.asModule) = _
  rw [TauCeti.finrank_isotypicComponent (k := ℂ) (A := ℂ[G]) (M := σ.asModule) (S := ρ.asModule),
    ρ.asModuleEquiv.finrank_eq,
    (Representation.IntertwiningMap.equivLinearMapAsModule ρ σ).finrank_eq]
/-- **Divisibility**: `Module.finrank ℂ V ∣ Module.finrank ℂ (unitaryIsotypicSubspace ρ σ)`. -/
theorem finrank_dvd_finrank_unitaryIsotypicSubspace [FiniteDimensional ℂ V]
    [FiniteDimensional ℂ H] (ρ : Representation ℂ G V) [ρ.IsIrreducible]
    (σ : Representation ℂ G H) :
    Module.finrank ℂ V ∣ Module.finrank ℂ (unitaryIsotypicSubspace ρ σ) := by
  rw [finrank_unitaryIsotypicSubspace_eq_mul ρ σ]; exact dvd_mul_left _ _

end IsotypicSubspace

section IsotypicProj

variable {G V H : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The orthogonal isotypic projector `P_ρ = σ(e_ρ) : H →L[ℂ] H`. -/
@[expose] noncomputable def unitaryIsotypicProj (ρ : Representation ℂ G V) [ρ.IsIrreducible]
    (σ : Representation ℂ G H) (hσ : IsUnitary σ) : H →L[ℂ] H :=
  groupAlgebraStarAlgHom σ hσ (TauCeti.Representation.primitiveCentralIdempotent
    (_inv := invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.card_pos (α := G)).ne')) ρ)
/-- Definitional unfolding of `Representation.unitaryIsotypicProj`. -/
theorem unitaryIsotypicProj_def (ρ : Representation ℂ G V) [ρ.IsIrreducible]
    (σ : Representation ℂ G H) (hσ : IsUnitary σ) :
    unitaryIsotypicProj ρ σ hσ = groupAlgebraStarAlgHom σ hσ
      (TauCeti.Representation.primitiveCentralIdempotent
        (_inv := invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.card_pos (α := G)).ne')) ρ) := rfl
private lemma unitaryIsotypicProj_eq_of_invertible (ρ : Representation ℂ G V) [ρ.IsIrreducible]
    (σ : Representation ℂ G H) (hσ : IsUnitary σ) [inst : Invertible (Nat.card G : ℂ)] :
    unitaryIsotypicProj ρ σ hσ =
      groupAlgebraStarAlgHom σ hσ (TauCeti.Representation.primitiveCentralIdempotent ρ) := by
  rw [unitaryIsotypicProj_def]; congr 1; ext g
  simp [TauCeti.Representation.primitiveCentralIdempotent_coeff]
@[simp, grind =] theorem toLinearMap_unitaryIsotypicProj (ρ : Representation ℂ G V)
    [ρ.IsIrreducible] (σ : Representation ℂ G H) (hσ : IsUnitary σ) :
    (unitaryIsotypicProj ρ σ hσ : H →ₗ[ℂ] H) = σ.asAlgebraHom
      (TauCeti.Representation.primitiveCentralIdempotent
        (_inv := invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.card_pos (α := G)).ne')) ρ) := by
  rw [unitaryIsotypicProj_def, toLinearMap_groupAlgebraStarAlgHom]
/-- Explicit group-average formula for `unitaryIsotypicProj ρ σ hσ`. -/
theorem unitaryIsotypicProj_apply (ρ : Representation ℂ G V) [ρ.IsIrreducible]
    (σ : Representation ℂ G H) (hσ : IsUnitary σ) (v : H) :
    unitaryIsotypicProj ρ σ hσ v =
      ∑ g : G, ((Nat.card G : ℂ)⁻¹ * ρ.character 1 * starRingEnd ℂ (ρ.character g)) • σ g v := by
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.card_pos (α := G)).ne')
  change (unitaryIsotypicProj ρ σ hσ : H →ₗ[ℂ] H) v = _
  rw [toLinearMap_unitaryIsotypicProj, Representation.asAlgebraHom_eq_sum]; simp
/-- `unitaryIsotypicProj ρ σ hσ` is an orthogonal `$*$`-projection. -/
theorem isStarProjection_unitaryIsotypicProj (ρ : Representation ℂ G V) [ρ.IsIrreducible]
    (σ : Representation ℂ G H) (hσ : IsUnitary σ) :
    IsStarProjection (unitaryIsotypicProj ρ σ hσ) := by
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.card_pos (α := G)).ne')
  have hs := Representation.isSymmetricProjection_asAlgebraHom_primitiveCentralIdempotent
    ρ σ hσ.inner_map_map
  exact ⟨ContinuousLinearMap.coe_injective (by
    change (unitaryIsotypicProj ρ σ hσ : H →ₗ[ℂ] H) * _ = _
    rw [toLinearMap_unitaryIsotypicProj]; exact hs.isIdempotentElem.eq),
    by rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric, toLinearMap_unitaryIsotypicProj]
       exact hs.isSymmetric⟩
/-- The range of `unitaryIsotypicProj ρ σ hσ` is `unitaryIsotypicSubspace ρ σ`. -/
theorem range_unitaryIsotypicProj (ρ : Representation ℂ G V) [ρ.IsIrreducible]
    (σ : Representation ℂ G H) (hσ : IsUnitary σ) :
    LinearMap.range (unitaryIsotypicProj ρ σ hσ : H →ₗ[ℂ] H) = unitaryIsotypicSubspace ρ σ := by
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.card_pos (α := G)).ne')
  rw [toLinearMap_unitaryIsotypicProj, unitaryIsotypicSubspace_def]
  exact Representation.range_asAlgebraHom_primitiveCentralIdempotent ρ σ
omit [Fintype G] [CompleteSpace H] in
/-- The isotypic subspace `unitaryIsotypicSubspace ρ σ` admits an orthogonal projection. -/
theorem hasOrthogonalProjection_unitaryIsotypicSubspace [Finite G] (ρ : Representation ℂ G V)
    [ρ.IsIrreducible] (σ : Representation ℂ G H) (hσ : IsUnitary σ) :
    (unitaryIsotypicSubspace ρ σ).HasOrthogonalProjection :=
  Representation.hasOrthogonalProjection_isotypicComponent ρ σ hσ.inner_map_map
/-- `unitaryIsotypicProj ρ σ hσ` coincides with `(unitaryIsotypicSubspace ρ σ).starProjection`. -/
theorem unitaryIsotypicProj_eq_starProjection (ρ : Representation ℂ G V) [ρ.IsIrreducible]
    (σ : Representation ℂ G H) (hσ : IsUnitary σ)
    [(unitaryIsotypicSubspace ρ σ).HasOrthogonalProjection] :
    unitaryIsotypicProj ρ σ hσ = (unitaryIsotypicSubspace ρ σ).starProjection := by
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.card_pos (α := G)).ne')
  let _ : (((isotypicComponent ℂ[G] σ.asModule ρ.asModule).restrictScalars ℂ).comap
      σ.asModuleEquiv.symm.toLinearMap).HasOrthogonalProjection := ‹_›
  apply ContinuousLinearMap.coe_injective
  rw [unitaryIsotypicProj_eq_of_invertible, toLinearMap_groupAlgebraStarAlgHom]
  exact Representation.asAlgebraHom_primitiveCentralIdempotent_eq_starProjection
    ρ σ hσ.inner_map_map
/-- Equivalent irreps determine the same `unitaryIsotypicProj`. -/
theorem unitaryIsotypicProj_eq_of_nonempty_equiv {V' : Type*} [AddCommGroup V'] [Module ℂ V']
    [FiniteDimensional ℂ V'] {ρ₁ : Representation ℂ G V} {ρ₂ : Representation ℂ G V'}
    [ρ₁.IsIrreducible] [ρ₂.IsIrreducible] (h : Nonempty (ρ₁.Equiv ρ₂))
    (σ : Representation ℂ G H) (hσ : IsUnitary σ) :
    unitaryIsotypicProj ρ₁ σ hσ = unitaryIsotypicProj ρ₂ σ hσ := by
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.card_pos (α := G)).ne')
  rw [unitaryIsotypicProj_eq_of_invertible, unitaryIsotypicProj_eq_of_invertible,
    TauCeti.Representation.primitiveCentralIdempotent_eq_of_nonempty_equiv ρ₁ ρ₂ h]
/-- Inequivalent irreps have orthogonal `unitaryIsotypicProj` operators. -/
theorem unitaryIsotypicProj_mul_eq_zero {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁]
    [FiniteDimensional ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂] [FiniteDimensional ℂ V₂]
    {ρ₁ : Representation ℂ G V₁} {ρ₂ : Representation ℂ G V₂} [ρ₁.IsIrreducible] [ρ₂.IsIrreducible]
    (hempty : IsEmpty (ρ₁.Equiv ρ₂)) (σ : Representation ℂ G H) (hσ : IsUnitary σ) :
    unitaryIsotypicProj ρ₁ σ hσ * unitaryIsotypicProj ρ₂ σ hσ = 0 := by
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.card_pos (α := G)).ne')
  rw [unitaryIsotypicProj_eq_of_invertible, unitaryIsotypicProj_eq_of_invertible, ← map_mul,
    TauCeti.Representation.primitiveCentralIdempotent_mul_primitiveCentralIdempotent,
    ite_eq_right (not_nonempty_iff.mpr hempty), map_zero]
/-- **Completeness**: isotypic projectors of a complete family sum to `1`. -/
theorem sum_unitaryIsotypicProj {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)]
    [∀ i, Module ℂ (V i)] [∀ i, FiniteDimensional ℂ (V i)] (ρ : ∀ i, Representation ℂ G (V i))
    [∀ i, (ρ i).IsIrreducible] (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G)) (σ : Representation ℂ G H) (hσ : IsUnitary σ) :
    ∑ i, unitaryIsotypicProj (ρ i) σ hσ = 1 := by
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.card_pos (α := G)).ne')
  simp_rw [unitaryIsotypicProj_eq_of_invertible]
  rw [← map_sum, TauCeti.Representation.sum_primitiveCentralIdempotent ρ hind hcard, map_one]
/-- `unitaryIsotypicProj ρ σ hσ` lies in `groupAlgebraImageStarSubalgebra σ hσ`. -/
theorem unitaryIsotypicProj_mem_groupAlgebraImageStarSubalgebra (ρ : Representation ℂ G V)
    [ρ.IsIrreducible] (σ : Representation ℂ G H) (hσ : IsUnitary σ) :
    unitaryIsotypicProj ρ σ hσ ∈ groupAlgebraImageStarSubalgebra σ hσ := by
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.card_pos (α := G)).ne')
  rw [unitaryIsotypicProj_eq_of_invertible]
  exact (mem_groupAlgebraImageStarSubalgebra_iff σ hσ).mpr
    ⟨TauCeti.Representation.primitiveCentralIdempotent ρ, rfl⟩
/-- `unitaryIsotypicProj ρ σ hσ` lies in `commutantStarSubalgebra σ hσ`. -/
theorem unitaryIsotypicProj_mem_commutantStarSubalgebra (ρ : Representation ℂ G V)
    [ρ.IsIrreducible] (σ : Representation ℂ G H) (hσ : IsUnitary σ) :
    unitaryIsotypicProj ρ σ hσ ∈ commutantStarSubalgebra σ hσ := by
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.card_pos (α := G)).ne')
  rw [← centralizer_groupAlgebraImageStarSubalgebra σ hσ, StarSubalgebra.mem_centralizer_iff]
  rintro _ hT; obtain ⟨a, rfl⟩ := (mem_groupAlgebraImageStarSubalgebra_iff σ hσ).mp hT
  have hc := Subalgebra.mem_center_iff.mp
    (TauCeti.Representation.primitiveCentralIdempotent_mem_center ρ)
  exact ⟨by rw [unitaryIsotypicProj_eq_of_invertible, ← map_mul, ← map_mul, hc a],
    by rw [unitaryIsotypicProj_eq_of_invertible, ← map_star, ← map_mul, ← map_mul, hc (star a)]⟩

end IsotypicProj

section CentralDecomposition

variable {G V H : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Over finite-dimensional `H`, `Z(End_G(H)) = Z(A_σ)`. -/
theorem vnaCenter_commutant_eq_vnaCenter_groupAlgebraImage [FiniteDimensional ℂ H]
    (σ : Representation ℂ G H) (hσ : IsUnitary σ) :
    (commutantStarSubalgebra σ hσ).toVonNeumannAlgebraOfFiniteDimensional.center =
      (groupAlgebraImageStarSubalgebra σ hσ).toVonNeumannAlgebraOfFiniteDimensional.center := by
  rw [← toVonNeumannAlgebra_groupAlgebraImageStarSubalgebra_commutant σ hσ,
    VonNeumannAlgebra.center_commutant]

variable [Fintype G]

/-- `unitaryIsotypicProj ρ σ hσ ≠ 0` iff `unitaryIsotypicSubspace ρ σ` is nontrivial. -/
theorem unitaryIsotypicProj_ne_zero_iff_nontrivial (ρ : Representation ℂ G V) [ρ.IsIrreducible]
    (σ : Representation ℂ G H) (hσ : IsUnitary σ) :
    unitaryIsotypicProj ρ σ hσ ≠ 0 ↔ Nontrivial (unitaryIsotypicSubspace ρ σ) := by
  rw [Submodule.nontrivial_iff_ne_bot, ← range_unitaryIsotypicProj ρ σ hσ, ne_eq, ne_eq,
    LinearMap.range_eq_bot]
  exact not_congr ContinuousLinearMap.coe_injective.eq_iff.symm

section FiniteDimensional

variable [FiniteDimensional ℂ H]

/-- `unitaryIsotypicProj ρ σ hσ` belongs to `Z(A_σ)`. -/
theorem unitaryIsotypicProj_mem_vnaCenter_groupAlgebraImage (ρ : Representation ℂ G V)
    [ρ.IsIrreducible] (σ : Representation ℂ G H) (hσ : IsUnitary σ) :
    unitaryIsotypicProj ρ σ hσ ∈
      (groupAlgebraImageStarSubalgebra σ hσ).toVonNeumannAlgebraOfFiniteDimensional.center := by
  rw [VonNeumannAlgebra.mem_center_iff, StarSubalgebra.mem_toVonNeumannAlgebraOfFiniteDimensional,
    toVonNeumannAlgebra_groupAlgebraImageStarSubalgebra_commutant,
    StarSubalgebra.mem_toVonNeumannAlgebraOfFiniteDimensional]
  exact ⟨unitaryIsotypicProj_mem_groupAlgebraImageStarSubalgebra ρ σ hσ,
    unitaryIsotypicProj_mem_commutantStarSubalgebra ρ σ hσ⟩
/-- `unitaryIsotypicProj ρ σ hσ` belongs to `Z(End_G(H))`. -/
theorem unitaryIsotypicProj_mem_vnaCenter_commutant (ρ : Representation ℂ G V)
    [ρ.IsIrreducible] (σ : Representation ℂ G H) (hσ : IsUnitary σ) :
    unitaryIsotypicProj ρ σ hσ ∈
      (commutantStarSubalgebra σ hσ).toVonNeumannAlgebraOfFiniteDimensional.center :=
  vnaCenter_commutant_eq_vnaCenter_groupAlgebraImage σ hσ ▸
    unitaryIsotypicProj_mem_vnaCenter_groupAlgebraImage ρ σ hσ
/-- Over finite-dimensional `H`, `unitaryIsotypicProj ρ σ hσ ≠ 0` iff `0 < finrank H_ρ`. -/
theorem unitaryIsotypicProj_ne_zero_iff_finrank_pos (ρ : Representation ℂ G V) [ρ.IsIrreducible]
    (σ : Representation ℂ G H) (hσ : IsUnitary σ) :
    unitaryIsotypicProj ρ σ hσ ≠ 0 ↔ 0 < Module.finrank ℂ (unitaryIsotypicSubspace ρ σ) :=
  (unitaryIsotypicProj_ne_zero_iff_nontrivial ρ σ hσ).trans Module.finrank_pos_iff.symm

private lemma center_mul_unitaryIsotypicProj_eq_smul (ρ : Representation ℂ G V) [ρ.IsIrreducible]
    (σ : Representation ℂ G H) (hσ : IsUnitary σ) {Z : H →L[ℂ] H}
    (hZ : Z ∈
      (groupAlgebraImageStarSubalgebra σ hσ).toVonNeumannAlgebraOfFiniteDimensional.center) :
    ∃ c : ℂ, unitaryIsotypicProj ρ σ hσ * Z * unitaryIsotypicProj ρ σ hσ =
      c • unitaryIsotypicProj ρ σ hσ := by
  classical
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.card_pos (α := G)).ne')
  have _ : NeZero (Nat.card G : ℂ) := ⟨Invertible.ne_zero _⟩
  rw [VonNeumannAlgebra.mem_center_iff, StarSubalgebra.mem_toVonNeumannAlgebraOfFiniteDimensional,
    toVonNeumannAlgebra_groupAlgebraImageStarSubalgebra_commutant,
    StarSubalgebra.mem_toVonNeumannAlgebraOfFiniteDimensional] at hZ
  obtain ⟨a, ha⟩ := (mem_groupAlgebraImageStarSubalgebra_iff σ hσ).mp hZ.1
  let z_avg : ℂ[G] := (Nat.card G : ℂ)⁻¹ •
    ∑ g : G, MonoidAlgebra.of ℂ G g * a * MonoidAlgebra.of ℂ G g⁻¹
  have hz_mem : z_avg ∈ Subalgebra.center ℂ ℂ[G] := by
    rw [Subalgebra.mem_center_iff]; intro b
    induction b using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ hx hy => rw [add_mul, mul_add, hx, hy]
    | single h r =>
      dsimp only [z_avg]
      have hs : MonoidAlgebra.single h r = r • MonoidAlgebra.of ℂ G h := by
        simp [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single]
      have hcomm1 : (∑ g : G, MonoidAlgebra.of ℂ G g * a * MonoidAlgebra.of ℂ G g⁻¹) *
          MonoidAlgebra.of ℂ G h = MonoidAlgebra.of ℂ G h *
          ∑ g : G, MonoidAlgebra.of ℂ G g * a * MonoidAlgebra.of ℂ G g⁻¹ := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_equiv (_root_.Equiv.mulLeft h⁻¹) (fun _ ↦ by simp) fun g _ ↦ ?_
        change MonoidAlgebra.of ℂ G g * a * MonoidAlgebra.of ℂ G g⁻¹ * MonoidAlgebra.of ℂ G h =
          MonoidAlgebra.of ℂ G h *
            (MonoidAlgebra.of ℂ G (h⁻¹ * g) * a * MonoidAlgebra.of ℂ G (h⁻¹ * g)⁻¹)
        have hg : MonoidAlgebra.of ℂ G g =
            MonoidAlgebra.of ℂ G h * MonoidAlgebra.of ℂ G (h⁻¹ * g) := by
          rw [← map_mul, mul_inv_cancel_left]
        have hgi : MonoidAlgebra.of ℂ G g⁻¹ * MonoidAlgebra.of ℂ G h =
            MonoidAlgebra.of ℂ G (h⁻¹ * g)⁻¹ := by rw [← map_mul, mul_inv_rev, inv_inv]
        nth_rw 1 [hg]; simp only [mul_assoc, hgi]
      rw [hs, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, hcomm1, smul_comm]
  have hz_act : groupAlgebraStarAlgHom σ hσ z_avg = Z := by
    dsimp only [z_avg]; rw [map_smul, map_sum]
    have hterm : ∀ g : G, groupAlgebraStarAlgHom σ hσ
        (MonoidAlgebra.of ℂ G g * a * MonoidAlgebra.of ℂ G g⁻¹) = Z := fun g ↦ by
      rw [map_mul, map_mul, ha]; ext v
      have hcomm := (mem_commutantStarSubalgebra_iff σ hσ).mp hZ.2 g (σ g⁻¹ v)
      simp only [mul_apply_eq_comp, groupAlgebraStarAlgHom_of,
        IsUnitary.toContRepresentation_apply]
      rw [← hcomm, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
      Nat.cast_smul_eq_nsmul ℂ (Nat.card G) Z |>.symm, smul_smul,
      inv_mul_cancel₀ (Invertible.ne_zero _), one_smul]
  obtain ⟨n, d, hd, ⟨e⟩⟩ := TauCeti.exists_algEquiv_pi_matrix ℂ G
  have _ := hd
  let ρ_fam := fun i : Fin n ↦ TauCeti.blockRepresentation e i
  have _ : ∀ i, (ρ_fam i).IsIrreducible := fun i ↦ TauCeti.isIrreducible_blockRepresentation e i
  have hind : Pairwise fun i j ↦ IsEmpty ((ρ_fam i).Equiv (ρ_fam j)) :=
    fun _ _ hij ↦ TauCeti.isEmpty_equiv_blockRepresentation e hij
  have hcard := e.card_eq_card_conjClasses_of_pi_matrix
  obtain ⟨i₀, hi₀⟩ := TauCeti.ClassFunction.exists_nonempty_equiv ρ_fam hind hcard ρ
  let z_cent : Subalgebra.center ℂ ℂ[G] := ⟨z_avg, hz_mem⟩
  let b_cent := TauCeti.Representation.basisPrimitiveCentralIdempotentCenter ρ_fam hind hcard
  have hsum_z : ∑ x, (b_cent.repr z_cent x) •
      TauCeti.Representation.primitiveCentralIdempotent (ρ_fam x) = z_avg := by
    have hs := congrArg (Subtype.val : Subalgebra.center ℂ ℂ[G] → ℂ[G]) (b_cent.sum_repr z_cent)
    rw [AddSubmonoidClass.coe_finsetSum] at hs
    simpa only [SetLike.val_smul, b_cent, z_cent,
      TauCeti.Representation.coe_basisPrimitiveCentralIdempotentCenter,
      TauCeti.Representation.primitiveCentralIdempotentCenter_coe] using hs
  have hmule : TauCeti.Representation.primitiveCentralIdempotent ρ * z_avg *
      TauCeti.Representation.primitiveCentralIdempotent ρ =
      (b_cent.repr z_cent i₀) • TauCeti.Representation.primitiveCentralIdempotent ρ := by
    have heq := TauCeti.Representation.primitiveCentralIdempotent_eq_of_nonempty_equiv
      ρ (ρ_fam i₀) hi₀
    rw [heq, ← hsum_z, Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single i₀]
    · rw [mul_smul_comm, smul_mul_assoc,
        (TauCeti.Representation.isIdempotentElem_primitiveCentralIdempotent (ρ_fam i₀)).eq,
        (TauCeti.Representation.isIdempotentElem_primitiveCentralIdempotent (ρ_fam i₀)).eq]
    · intro j _ hji; rw [mul_smul_comm, smul_mul_assoc,
        TauCeti.Representation.primitiveCentralIdempotent_mul_eq_zero ρ_fam hind hji.symm,
        zero_mul, smul_zero]
    · exact fun h ↦ (h (Finset.mem_univ i₀)).elim
  exact ⟨b_cent.repr z_cent i₀, by
    rw [unitaryIsotypicProj_eq_of_invertible, ← hz_act, ← map_mul, ← map_mul, hmule, map_smul]⟩

/-- Whenever `unitaryIsotypicProj ρ σ hσ ≠ 0`, it is a minimal central projection of `A_σ`. -/
theorem isMinimalProj_vnaCenter_groupAlgebraImage_unitaryIsotypicProj
    (ρ : Representation ℂ G V) [ρ.IsIrreducible] (σ : Representation ℂ G H) (hσ : IsUnitary σ)
    (hne : unitaryIsotypicProj ρ σ hσ ≠ 0) :
    (groupAlgebraImageStarSubalgebra σ hσ).toVonNeumannAlgebraOfFiniteDimensional.center
      |>.IsMinimalProj (unitaryIsotypicProj ρ σ hσ) := by
  let M := (groupAlgebraImageStarSubalgebra σ hσ).toVonNeumannAlgebraOfFiniteDimensional
  have : FiniteDimensional ℂ M := FiniteDimensional.of_injective
    M.toStarSubalgebra.toSubalgebra.toSubmodule.subtype Subtype.val_injective
  have : FiniteDimensional ℂ M.center := FiniteDimensional.of_injective
    M.center.toStarSubalgebra.toSubalgebra.toSubmodule.subtype Subtype.val_injective
  rw [VonNeumannAlgebra.isMinimalProj_iff_corner_eq_scalars]
  exact ⟨unitaryIsotypicProj_mem_vnaCenter_groupAlgebraImage ρ σ hσ,
    isStarProjection_unitaryIsotypicProj ρ σ hσ, hne,
    fun Z hZ ↦ center_mul_unitaryIsotypicProj_eq_smul ρ σ hσ hZ⟩

/-- Whenever `unitaryIsotypicProj ρ σ hσ ≠ 0`, it is a minimal central projection of `End_G(H)`. -/
theorem isMinimalProj_vnaCenter_commutant_unitaryIsotypicProj
    (ρ : Representation ℂ G V) [ρ.IsIrreducible] (σ : Representation ℂ G H) (hσ : IsUnitary σ)
    (hne : unitaryIsotypicProj ρ σ hσ ≠ 0) :
    (commutantStarSubalgebra σ hσ).toVonNeumannAlgebraOfFiniteDimensional.center.IsMinimalProj
      (unitaryIsotypicProj ρ σ hσ) := by
  rw [vnaCenter_commutant_eq_vnaCenter_groupAlgebraImage]
  exact isMinimalProj_vnaCenter_groupAlgebraImage_unitaryIsotypicProj ρ σ hσ hne

end FiniteDimensional

section CompleteFamilyCenter

variable {ι : Type*} {W : ι → Type*}
  [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)] [∀ i, FiniteDimensional ℂ (W i)]

/-- Any real linear combination of isotypic projectors is self-adjoint. -/
theorem isSelfAdjoint_sum_real_smul_unitaryIsotypicProj (ρ : ∀ i, Representation ℂ G (W i))
    [∀ i, (ρ i).IsIrreducible] (σ : Representation ℂ G H) (hσ : IsUnitary σ)
    (s : Finset ι) (c : ι → ℝ) :
    IsSelfAdjoint (∑ i ∈ s, (c i : ℂ) • unitaryIsotypicProj (ρ i) σ hσ) := by
  change star (∑ i ∈ s, (c i : ℂ) • unitaryIsotypicProj (ρ i) σ hσ) = _
  rw [star_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [star_smul, RCLike.star_def, Complex.conj_ofReal,
    (isStarProjection_unitaryIsotypicProj (ρ i) σ hσ).isSelfAdjoint.star_eq]

variable [Fintype ι]

/-- Finset of indices `i : ι` whose isotypic projector `unitaryIsotypicProj (ρ i) σ hσ ≠ 0`. -/
@[expose] noncomputable def presentIsotypicIndices (ρ : ∀ i, Representation ℂ G (W i))
    [∀ i, (ρ i).IsIrreducible] (σ : Representation ℂ G H) (hσ : IsUnitary σ) : Finset ι :=
  let _ := Classical.decPred fun i : ι ↦ unitaryIsotypicProj (ρ i) σ hσ ≠ 0
  Finset.univ.filter fun i ↦ unitaryIsotypicProj (ρ i) σ hσ ≠ 0
/-- Definitional unfolding of `Representation.presentIsotypicIndices`. -/
theorem presentIsotypicIndices_def (ρ : ∀ i, Representation ℂ G (W i))
    [∀ i, (ρ i).IsIrreducible] (σ : Representation ℂ G H) (hσ : IsUnitary σ) :
    presentIsotypicIndices ρ σ hσ =
      let _ := Classical.decPred fun i : ι ↦ unitaryIsotypicProj (ρ i) σ hσ ≠ 0
      Finset.univ.filter fun i ↦ unitaryIsotypicProj (ρ i) σ hσ ≠ 0 := rfl
@[simp, grind =] theorem mem_presentIsotypicIndices_iff {ρ : ∀ i, Representation ℂ G (W i)}
    [∀ i, (ρ i).IsIrreducible] {σ : Representation ℂ G H} {hσ : IsUnitary σ} {i : ι} :
    i ∈ presentIsotypicIndices ρ σ hσ ↔ unitaryIsotypicProj (ρ i) σ hσ ≠ 0 := by
  classical
  simp [presentIsotypicIndices_def]
/-- Over a complete family of irreps, the nonzero isotypic projectors still sum to `1`. -/
theorem sum_presentIsotypicIndices_unitaryIsotypicProj (ρ : ∀ i, Representation ℂ G (W i))
    [∀ i, (ρ i).IsIrreducible] (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G)) (σ : Representation ℂ G H) (hσ : IsUnitary σ) :
    ∑ i ∈ presentIsotypicIndices ρ σ hσ, unitaryIsotypicProj (ρ i) σ hσ = 1 := by
  rw [← sum_unitaryIsotypicProj ρ hind hcard σ hσ]
  exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦
    not_not.mp (mt mem_presentIsotypicIndices_iff.mpr hi)

/-- **Generic central separation**: for pairwise distinct real coefficients `c i` on `present`,
the `(c i : ℂ)`-eigenspace of `∑ j ∈ present, (c j : ℂ) • P_j` is `unitaryIsotypicSubspace`. -/
theorem eigenspace_sum_real_smul_unitaryIsotypicProj (ρ : ∀ i, Representation ℂ G (W i))
    [∀ i, (ρ i).IsIrreducible] (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G)) (σ : Representation ℂ G H) (hσ : IsUnitary σ)
    (c : ι → ℝ) (hinj : Function.Injective fun i : presentIsotypicIndices ρ σ hσ ↦ c i)
    {i : ι} (hi : i ∈ presentIsotypicIndices ρ σ hσ) :
    let Z : H →L[ℂ] H :=
      ∑ j ∈ presentIsotypicIndices ρ σ hσ, (c j : ℂ) • unitaryIsotypicProj (ρ j) σ hσ
    Module.End.eigenspace (Z : H →ₗ[ℂ] H) (c i : ℂ) = unitaryIsotypicSubspace (ρ i) σ ∧
      Module.End.eigenspace (Z : H →ₗ[ℂ] H) (c i : ℂ) =
        LinearMap.range (unitaryIsotypicProj (ρ i) σ hσ : H →ₗ[ℂ] H) := by
  intro Z
  have hpj : ∀ j : ι, unitaryIsotypicProj (ρ j) σ hσ * unitaryIsotypicProj (ρ j) σ hσ =
      unitaryIsotypicProj (ρ j) σ hσ := fun j ↦
    (isStarProjection_unitaryIsotypicProj (ρ j) σ hσ).isIdempotentElem.eq
  have hact : ∀ j ∈ presentIsotypicIndices ρ σ hσ, ∀ u : H,
      unitaryIsotypicProj (ρ j) σ hσ (Z u) = (c j : ℂ) • unitaryIsotypicProj (ρ j) σ hσ u := by
    intro j hj u; simp only [Z, sum_apply, smul_apply, map_sum, map_smul]
    rw [Finset.sum_eq_single j (fun k _ hkj ↦ by
      rw [← mul_apply_eq_comp, unitaryIsotypicProj_mul_eq_zero (hind hkj.symm) σ hσ,
        zero_apply, smul_zero]) (fun h ↦ (h hj).elim)]
    exact congrArg ((c j : ℂ) • ·) (DFunLike.congr_fun (hpj j) u)
  have heq : Module.End.eigenspace (Z : H →ₗ[ℂ] H) (c i : ℂ) = unitaryIsotypicSubspace (ρ i) σ := by
    ext v; rw [Module.End.mem_eigenspace_iff, ← range_unitaryIsotypicProj (ρ i) σ hσ]; constructor
    · intro hv
      have hzero : ∀ j ∈ presentIsotypicIndices ρ σ hσ, j ≠ i →
          unitaryIsotypicProj (ρ j) σ hσ v = 0 := fun j hj hji ↦ by
        have h2 : unitaryIsotypicProj (ρ j) σ hσ (Z v) =
            (c i : ℂ) • unitaryIsotypicProj (ρ j) σ hσ v := by
          change unitaryIsotypicProj (ρ j) σ hσ ((Z : H →ₗ[ℂ] H) v) = _; rw [hv, map_smul]
        have hsub : ((c j : ℂ) - (c i : ℂ)) • unitaryIsotypicProj (ρ j) σ hσ v = 0 := by
          rw [sub_smul, ← hact j hj v, h2, sub_self]
        refine (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr fun hcc ↦ hji ?_)
        exact congrArg Subtype.val (hinj (a₁ := ⟨j, hj⟩) (a₂ := ⟨i, hi⟩)
          (Complex.ofReal_injective hcc))
      have hv_sum : ∑ j ∈ presentIsotypicIndices ρ σ hσ, unitaryIsotypicProj (ρ j) σ hσ v = v := by
        rw [← sum_apply, sum_presentIsotypicIndices_unitaryIsotypicProj ρ hind hcard σ hσ,
          one_apply_eq_self]
      rw [Finset.sum_eq_single i hzero (fun h ↦ (h hi).elim)] at hv_sum; exact ⟨v, hv_sum⟩
    · rintro ⟨w, rfl⟩
      change Z (unitaryIsotypicProj (ρ i) σ hσ w) = (c i : ℂ) • unitaryIsotypicProj (ρ i) σ hσ w
      simp only [Z, sum_apply, smul_apply]
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by
        rw [← mul_apply_eq_comp, unitaryIsotypicProj_mul_eq_zero (hind hji) σ hσ, zero_apply,
          smul_zero]) (fun h ↦ (h hi).elim)]
      exact congrArg ((c i : ℂ) • ·) (DFunLike.congr_fun (hpj i) w)
  exact ⟨heq, heq.trans (range_unitaryIsotypicProj (ρ i) σ hσ).symm⟩

section FiniteDimCenter

variable [FiniteDimensional ℂ H]

/-- The nonzero isotypic projectors of a complete family form a `ℂ`-basis of `Z(A_σ)`. -/
noncomputable def basisVnaCenterOfCompleteFamily (ρ : ∀ i, Representation ℂ G (W i))
    [∀ i, (ρ i).IsIrreducible] (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G)) (σ : Representation ℂ G H)
    (hσ : IsUnitary σ) : Module.Basis (presentIsotypicIndices ρ σ hσ) ℂ
      (groupAlgebraImageStarSubalgebra σ hσ).toVonNeumannAlgebraOfFiniteDimensional.center := by
  let M := (groupAlgebraImageStarSubalgebra σ hσ).toVonNeumannAlgebraOfFiniteDimensional
  let present := presentIsotypicIndices ρ σ hσ
  let p : present → M.center := fun i ↦ ⟨unitaryIsotypicProj (ρ i.1) σ hσ,
    unitaryIsotypicProj_mem_vnaCenter_groupAlgebraImage (ρ i.1) σ hσ⟩
  refine Module.Basis.mk (v := p)
    (Fintype.linearIndependent_iff.mpr fun c hc i₀ ↦ ?_) (fun Z _ ↦ ?_)
  · have hmul := congrArg (unitaryIsotypicProj (ρ i₀.1) σ hσ * ·)
      (by simpa [p] using congrArg (Subtype.val : M.center → H →L[ℂ] H) hc :
        ∑ i : present, c i • unitaryIsotypicProj (ρ i.1) σ hσ = 0)
    rw [mul_zero, Finset.mul_sum, Finset.sum_eq_single i₀
      (fun j _ hji ↦ by rw [mul_smul_comm,
        unitaryIsotypicProj_mul_eq_zero (hind (fun h ↦ hji (Subtype.ext h.symm))) σ hσ, smul_zero])
      (fun h ↦ (h (Finset.mem_univ i₀)).elim), mul_smul_comm,
      (isStarProjection_unitaryIsotypicProj (ρ i₀.1) σ hσ).isIdempotentElem.eq] at hmul
    exact (smul_eq_zero.mp hmul).resolve_right (mem_presentIsotypicIndices_iff.mp i₀.2)
  · have hZ_term : ∀ i : present, ∃ c : ℂ, Z.1 * (p i).1 = c • (p i).1 := fun i ↦ by
      obtain ⟨c, hc⟩ := center_mul_unitaryIsotypicProj_eq_smul (ρ i.1) σ hσ Z.2
      exact ⟨c, by rwa [VonNeumannAlgebra.mul_comm_of_mem_center (M := M) (p i).2
        (M.center_le Z.2), mul_assoc,
        (isStarProjection_unitaryIsotypicProj (ρ i.1) σ hσ).isIdempotentElem.eq] at hc⟩
    choose c hc using hZ_term
    have hZ_eq : Z = ∑ i : present, c i • p i := Subtype.ext <| by
      have hsum1 : ∑ i : present, (p i).1 = 1 :=
        (Finset.sum_coe_sort present fun i ↦ unitaryIsotypicProj (ρ i) σ hσ).trans
          (sum_presentIsotypicIndices_unitaryIsotypicProj ρ hind hcard σ hσ)
      calc Z.1 = Z.1 * ∑ i : present, (p i).1 := by rw [hsum1, mul_one]
        _ = ∑ i : present, c i • (p i).1 :=
              (Finset.mul_sum _ _ _).trans (Finset.sum_congr rfl fun i _ ↦ hc i)
        _ = (∑ i : present, c i • p i : M.center).1 := by
              rw [AddSubmonoidClass.coe_finsetSum]; simp only [SetLike.val_smul, p]
    rw [hZ_eq]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

@[simp] theorem coe_basisVnaCenterOfCompleteFamily (ρ : ∀ i, Representation ℂ G (W i))
    [∀ i, (ρ i).IsIrreducible] (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G)) (σ : Representation ℂ G H)
    (hσ : IsUnitary σ) (i : presentIsotypicIndices ρ σ hσ) :
    (basisVnaCenterOfCompleteFamily ρ hind hcard σ hσ i : H →L[ℂ] H) =
      unitaryIsotypicProj (ρ i.1) σ hσ := by
  dsimp only [basisVnaCenterOfCompleteFamily]; rw [Module.Basis.mk_apply]

/-- **Unique central decomposition**: every `Z ∈ Z(A_σ) = Z(End_G(H))` is a unique linear
combination of the nonzero isotypic projectors of a complete family of irreducibles. -/
theorem existsUnique_vnaCenter_eq_sum_unitaryIsotypicProj (ρ : ∀ i, Representation ℂ G (W i))
    [∀ i, (ρ i).IsIrreducible] (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G)) (σ : Representation ℂ G H) (hσ : IsUnitary σ)
    {Z : H →L[ℂ] H}
    (hZ : Z ∈
      (groupAlgebraImageStarSubalgebra σ hσ).toVonNeumannAlgebraOfFiniteDimensional.center) :
    ∃! c : presentIsotypicIndices ρ σ hσ → ℂ,
      Z = ∑ i : presentIsotypicIndices ρ σ hσ, c i • unitaryIsotypicProj (ρ i.1) σ hσ := by
  let b := basisVnaCenterOfCompleteFamily ρ hind hcard σ hσ
  refine ⟨fun i ↦ b.repr ⟨Z, hZ⟩ i, ?_, fun d hd ↦ funext fun i ↦ ?_⟩
  · simpa [b, coe_basisVnaCenterOfCompleteFamily] using
      (congrArg (Subtype.val : _ → H →L[ℂ] H) (b.sum_repr ⟨Z, hZ⟩)).symm
  · have hd_sub : (⟨Z, hZ⟩ :
        (groupAlgebraImageStarSubalgebra σ hσ).toVonNeumannAlgebraOfFiniteDimensional.center) =
        ∑ j : presentIsotypicIndices ρ σ hσ, d j • b j := Subtype.ext <| by
      change Z = (∑ j : presentIsotypicIndices ρ σ hσ, d j • b j :
        (groupAlgebraImageStarSubalgebra σ hσ).toVonNeumannAlgebraOfFiniteDimensional.center).1
      rw [AddSubmonoidClass.coe_finsetSum]
      simp only [SetLike.val_smul, b, coe_basisVnaCenterOfCompleteFamily]; exact hd
    have hsum : b.repr ⟨Z, hZ⟩ = ∑ j : presentIsotypicIndices ρ σ hσ, d j • b.repr (b j) := by
      rw [hd_sub, _root_.map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ _root_.map_smul b.repr (d j) (b j)
    have hrep := congrArg (fun f : presentIsotypicIndices ρ σ hσ →₀ ℂ ↦ f i) hsum
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i
      (fun j _ hji ↦ by simp [Module.Basis.repr_self, hji])
      (fun h ↦ (h (Finset.mem_univ i)).elim)] at hrep
    simpa [Module.Basis.repr_self, Finsupp.smul_apply] using hrep.symm

end FiniteDimCenter
end CompleteFamilyCenter
end CentralDecomposition

/-! ### Section 3: Compressed Block Ranks, Sum of Squares, and Irreducibility Criteria -/

section SubrepAndCompressedCommutant

variable {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The `G`-invariant subrepresentation on `LinearMap.range (P : H →ₗ[ℂ] H)`. -/
@[expose] def commutantRangeSubrep [CompleteSpace H] {σ : Representation ℂ G H} {hσ : IsUnitary σ}
    (P : H →L[ℂ] H) (hPM : P ∈ commutantStarSubalgebra σ hσ) : Subrepresentation σ where
  toSubmodule := LinearMap.range (P : H →ₗ[ℂ] H)
  apply_mem_toSubmodule g := by
    rintro _ ⟨w, rfl⟩
    exact ⟨σ g w, by
      change P (σ g w) = σ g (P w); exact (mem_commutantStarSubalgebra_iff σ hσ).mp hPM g w⟩
@[simp, grind =] theorem toSubmodule_commutantRangeSubrep [CompleteSpace H]
    {σ : Representation ℂ G H} {hσ : IsUnitary σ} (P : H →L[ℂ] H)
    (hPM : P ∈ commutantStarSubalgebra σ hσ) :
    (commutantRangeSubrep P hPM).toSubmodule = LinearMap.range (P : H →ₗ[ℂ] H) := rfl
/-- Every subrepresentation of a unitary representation `σ` inherits unitarity. -/
theorem isUnitary_subrepresentation {σ : Representation ℂ G H} (hσ : IsUnitary σ)
    (W : Subrepresentation σ) : IsUnitary W.toRepresentation := fun g v w ↦ hσ g v.1 w.1
/-- Any finite-dimensional unitary representation over `ℂ` is semisimple, for arbitrary `G`. -/
theorem isSemisimpleRepresentation_of_isUnitary [FiniteDimensional ℂ H]
    {σ : Representation ℂ G H} (hσ : IsUnitary σ) : σ.IsSemisimpleRepresentation :=
  ⟨fun W ↦ ⟨⟨W.toSubmoduleᗮ, fun g v hv w hw ↦ by
    change ⟪w, σ g v⟫_ℂ = 0; rw [hσ.inner_map_right]
    exact hv (σ g⁻¹ w) (W.apply_mem_toSubmodule g⁻¹ hw)⟩,
    Subrepresentation.isCompl_toSubmodule.mp W.toSubmodule.isCompl_orthogonal⟩⟩

section CompressedCommutantEquiv

variable [CompleteSpace H] [FiniteDimensional ℂ H]

/-- Canonical `ℂ`-linear equivalence between `compressedSubmodule P (commutantStarSubalgebra σ hσ)`
and `(commutantRangeSubrep P hPM).toRepresentation.endSubalgebra`. -/
noncomputable def compressedCommutantLinearEquivEndSubalgebra {σ : Representation ℂ G H}
    {hσ : IsUnitary σ} {P : H →L[ℂ] H} (hPM : P ∈ commutantStarSubalgebra σ hσ)
    (hP : IsStarProjection P) :
    StarSubalgebra.compressedSubmodule P (commutantStarSubalgebra σ hσ) ≃ₗ[ℂ]
      (commutantRangeSubrep P hPM).toRepresentation.endSubalgebra := by
  let U := (commutantRangeSubrep P hPM).toSubmodule
  let τ := (commutantRangeSubrep P hPM).toRepresentation
  have hPU : U.starProjection = P := by
    have hsym : (P : H →ₗ[ℂ] H).IsSymmetricProjection :=
      ⟨LinearMap.ext fun v ↦ DFunLike.congr_fun hP.isIdempotentElem.eq v,
       ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hP.isSelfAdjoint⟩
    obtain ⟨_, h⟩ := LinearMap.isSymmetricProjection_iff_eq_coe_starProjection_range.mp hsym
    exact ContinuousLinearMap.coe_injective h.symm
  have hP_mem_U : ∀ u ∈ U, P u = u := by
    rintro _ ⟨w, hw⟩; rw [← hw]; exact DFunLike.congr_fun hP.isIdempotentElem.eq w
  have hproj_comm : ∀ (g : G) (v : H),
      U.orthogonalProjectionOnto (σ g v) = τ g (U.orthogonalProjectionOnto v) := fun g v ↦
    Subtype.ext <| by
      change U.starProjection (σ g v) = σ g (U.starProjection v)
      rw [hPU]; exact (mem_commutantStarSubalgebra_iff σ hσ).mp hPM g v
  let fwd : StarSubalgebra.compressedSubmodule P (commutantStarSubalgebra σ hσ) →
      τ.endSubalgebra := fun B ↦
    ⟨LinearMap.restrict (B.1 : H →ₗ[ℂ] H) (fun u _ ↦ by
      obtain ⟨A, _, hA⟩ := StarSubalgebra.mem_compressedSubmodule_iff.mp B.2
      rw [← hA]; exact ⟨A (P u), rfl⟩),
     mem_endSubalgebra_iff.mpr fun g ↦ LinearMap.ext fun u ↦ Subtype.ext <|
      (mem_commutantStarSubalgebra_iff σ hσ).mp
        (StarSubalgebra.compressedSubmodule_le_toSubmodule hPM B.2) g u.1⟩
  let bwd : τ.endSubalgebra →
      StarSubalgebra.compressedSubmodule P (commutantStarSubalgebra σ hσ) := fun f ↦
    ⟨U.subtypeL ∘L LinearMap.toContinuousLinearMap f.1 ∘L U.orthogonalProjectionOnto,
      StarSubalgebra.mem_compressedSubmodule_iff.mpr
        ⟨U.subtypeL ∘L LinearMap.toContinuousLinearMap f.1 ∘L U.orthogonalProjectionOnto,
          (mem_commutantStarSubalgebra_iff σ hσ).mpr fun g v ↦ by
            have hfcomm : f.1 (τ g (U.orthogonalProjectionOnto v)) =
                τ g (f.1 (U.orthogonalProjectionOnto v)) :=
              LinearMap.congr_fun (mem_endSubalgebra_iff.mp f.2 g) (U.orthogonalProjectionOnto v)
            change (f.1 (U.orthogonalProjectionOnto (σ g v)) : H) =
              σ g (f.1 (U.orthogonalProjectionOnto v) : H)
            rw [hproj_comm g v, hfcomm]; rfl,
          by ext v
             change P (f.1 (U.orthogonalProjectionOnto (P v)) : H) =
               (f.1 (U.orthogonalProjectionOnto v) : H)
             rw [hP_mem_U _ (f.1 (U.orthogonalProjectionOnto (P v))).2]
             have hprojP : U.orthogonalProjectionOnto (P v) = U.orthogonalProjectionOnto v :=
               Subtype.ext (by
                 change U.starProjection (P v) = U.starProjection v
                 rw [hPU]; exact DFunLike.congr_fun hP.isIdempotentElem.eq v)
             rw [hprojP]⟩⟩
  refine
    { toFun := fwd
      invFun := bwd
      left_inv := fun B ↦ Subtype.ext <| ContinuousLinearMap.ext fun v ↦ by
        obtain ⟨A, _, hA⟩ := StarSubalgebra.mem_compressedSubmodule_iff.mp B.2
        change B.1 (U.starProjection v) = B.1 v; rw [hPU, ← hA]
        exact congrArg (fun t ↦ P (A t)) (DFunLike.congr_fun hP.isIdempotentElem.eq v)
      right_inv := fun f ↦ Subtype.ext <| LinearMap.ext fun u ↦ Subtype.ext <| by
        change (f.1 (U.orthogonalProjectionOnto u.1) : H) = (f.1 u : H)
        rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
      map_add' := fun _ _ ↦ Subtype.ext <| LinearMap.ext fun _ ↦ Subtype.ext rfl
      map_smul' := fun _ _ ↦ Subtype.ext <| LinearMap.ext fun _ ↦ Subtype.ext rfl }

end CompressedCommutantEquiv
end SubrepAndCompressedCommutant

section BlockRanks

variable {G H : Type*} [Group G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]

section FiniteG

variable [Fintype G]

omit [FiniteDimensional ℂ H] in
/-- **Compressed group-algebra block rank (`d_ρ ^ 2`)** when `unitaryIsotypicProj ρ σ hσ ≠ 0`. -/
theorem finrank_compressedSubmodule_groupAlgebraImage_of_ne_zero
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) [ρ.IsIrreducible] (σ : Representation ℂ G H) (hσ : IsUnitary σ)
    (hne : unitaryIsotypicProj ρ σ hσ ≠ 0) :
    Module.finrank ℂ (StarSubalgebra.compressedSubmodule (unitaryIsotypicProj ρ σ hσ)
      (groupAlgebraImageStarSubalgebra σ hσ)) = (Module.finrank ℂ V) ^ 2 := by
  classical
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.card_pos (α := G)).ne')
  have _ : NeZero (Nat.card G : ℂ) := ⟨Invertible.ne_zero _⟩
  obtain ⟨n, d, hd, ⟨e⟩⟩ := TauCeti.exists_algEquiv_pi_matrix ℂ G
  obtain ⟨i₀, ⟨φ⟩⟩ := TauCeti.exists_nonempty_equiv_blockRepresentation e ρ
  have hdimV : Module.finrank ℂ V = d i₀ := by
    rw [φ.toLinearEquiv.finrank_eq, Module.finrank_fin_fun]
  let e_ρ := TauCeti.Representation.primitiveCentralIdempotent ρ
  have he_ρ : e_ρ = e.symm (Pi.single i₀ 1) := by
    apply e.injective; rw [e.apply_symm_apply]; ext1 j
    have _ := hd j
    have _ : (TauCeti.blockRepresentation e j).IsIrreducible :=
      TauCeti.isIrreducible_blockRepresentation e j
    apply (Matrix.toLinAlgEquiv' (n := Fin (d j)) (R := ℂ)).injective
    have hact : Matrix.toLinAlgEquiv' (e e_ρ j) =
        (TauCeti.blockRepresentation e j).asAlgebraHom e_ρ := by
      rw [TauCeti.asAlgebraHom_blockRepresentation, TauCeti.blockAlgHom_apply]
    rw [hact, TauCeti.Representation.asAlgebraHom_primitiveCentralIdempotent]
    by_cases hij : j = i₀
    · subst hij; rw [ite_eq_left ⟨φ⟩, Pi.single_eq_same, map_one]; rfl
    · have hempty : ¬ Nonempty (ρ.Equiv (TauCeti.blockRepresentation e j)) := fun ⟨ψ⟩ ↦
        (TauCeti.isEmpty_equiv_blockRepresentation e (Ne.symm hij)).elim (φ.symm.trans ψ)
      rw [ite_eq_right hempty, Pi.single_eq_of_ne hij, map_zero]
  let P := unitaryIsotypicProj ρ σ hσ
  have hP_idem : IsIdempotentElem P :=
    (isStarProjection_unitaryIsotypicProj ρ σ hσ).isIdempotentElem
  have _ : Nontrivial hP_idem.Corner := ⟨⟨1, 0, fun h10 ↦ hne (congrArg Subtype.val h10)⟩⟩
  have _ : NeZero (d i₀) := hd i₀
  have hP_eq : P = groupAlgebraStarAlgHom σ hσ (e.symm (Pi.single i₀ 1)) := by
    dsimp [P]; rw [unitaryIsotypicProj_eq_of_invertible, ← he_ρ]
  let Φ : Matrix (Fin (d i₀)) (Fin (d i₀)) ℂ →ₗ[ℂ] (H →L[ℂ] H) :=
    { toFun M := groupAlgebraStarAlgHom σ hσ (e.symm (Pi.single i₀ M))
      map_add' M₁ M₂ := by rw [Pi.single_add, map_add, map_add]
      map_smul' c M := by rw [Pi.single_smul, map_smul, map_smul]; rfl }
  have hsingle_mul : ∀ M₁ M₂ : Matrix (Fin (d i₀)) (Fin (d i₀)) ℂ,
      Φ (M₁ * M₂) = Φ M₁ * Φ M₂ := fun M₁ M₂ ↦ by
    dsimp [Φ]; rw [← map_mul, ← map_mul]; congr 1
    have hs : (Pi.single i₀ (M₁ * M₂) : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) =
        Pi.single i₀ M₁ * Pi.single i₀ M₂ := by
      ext1 j; by_cases hij : j = i₀
      · subst hij; simp
      · simp [Pi.single_eq_of_ne hij]
    rw [hs, map_mul]
  let Φring : Matrix (Fin (d i₀)) (Fin (d i₀)) ℂ →+* hP_idem.Corner :=
    { toFun M := ⟨Φ M, (Subsemigroup.mem_corner_iff hP_idem).2
        ⟨by rw [hP_eq]; exact (hsingle_mul 1 M).symm.trans (by rw [one_mul]),
         by rw [hP_eq]; exact (hsingle_mul M 1).symm.trans (by rw [mul_one])⟩⟩
      map_one' := Subtype.ext hP_eq.symm
      map_mul' M₁ M₂ := Subtype.ext (hsingle_mul M₁ M₂)
      map_zero' := Subtype.ext (by dsimp [Φ]; rw [Pi.single_zero, map_zero, map_zero]; rfl)
      map_add' M₁ M₂ := Subtype.ext (by dsimp [Φ]; rw [Pi.single_add, map_add, map_add]; rfl) }
  have hΦ_inj : Function.Injective Φ := fun _ _ hM ↦ Φring.injective (Subtype.ext hM)
  have hΦ_range : LinearMap.range Φ =
      StarSubalgebra.compressedSubmodule P (groupAlgebraImageStarSubalgebra σ hσ) := by
    ext x; rw [LinearMap.mem_range, StarSubalgebra.mem_compressedSubmodule_iff]; constructor
    · rintro ⟨M, rfl⟩
      have hcor : P * Φ M = Φ M ∧ Φ M * P = Φ M :=
        (Subsemigroup.mem_corner_iff hP_idem).mp (Φring M).2
      exact ⟨Φ M, ⟨e.symm (Pi.single i₀ M), rfl⟩, by rw [hcor.1, hcor.2]⟩
    · rintro ⟨A, ⟨a, rfl⟩, rfl⟩; refine ⟨e a i₀, ?_⟩; dsimp [Φ]
      rw [hP_eq, ← map_mul, ← map_mul]; congr 1
      have ha_eq : e.symm (Pi.single i₀ (e a i₀)) =
          e.symm (Pi.single i₀ 1 * e a * Pi.single i₀ 1) := by
        congr 1; ext1 j; by_cases hij : j = i₀
        · subst hij; simp
        · simp [Pi.single_eq_of_ne hij]
      rw [ha_eq, map_mul, map_mul, e.symm_apply_apply]
  rw [← ((LinearEquiv.ofInjective Φ hΦ_inj).trans (LinearEquiv.ofEq _ _ hΦ_range)).finrank_eq,
    Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, hdimV, sq]

omit [FiniteDimensional ℂ H] in
/-- Compressed group-algebra block rank vanishes when `unitaryIsotypicProj ρ σ hσ = 0`. -/
theorem finrank_compressedSubmodule_groupAlgebraImage_of_eq_zero
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) [ρ.IsIrreducible] (σ : Representation ℂ G H) (hσ : IsUnitary σ)
    (h0 : unitaryIsotypicProj ρ σ hσ = 0) :
    Module.finrank ℂ (StarSubalgebra.compressedSubmodule (unitaryIsotypicProj ρ σ hσ)
      (groupAlgebraImageStarSubalgebra σ hσ)) = 0 := by
  rw [h0, StarSubalgebra.compressedSubmodule_zero, finrank_bot]

/-- **Compressed commutant block rank (`m_ρ ^ 2`)**: compressing `commutantStarSubalgebra σ hσ` by
`unitaryIsotypicProj ρ σ hσ` has complex dimension `(Module.finrank ℂ (ρ.IntertwiningMap σ)) ^ 2`.
-/
theorem finrank_compressedSubmodule_commutant_unitaryIsotypicProj
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) [ρ.IsIrreducible] (σ : Representation ℂ G H) (hσ : IsUnitary σ) :
    Module.finrank ℂ (StarSubalgebra.compressedSubmodule (unitaryIsotypicProj ρ σ hσ)
      (commutantStarSubalgebra σ hσ)) = (Module.finrank ℂ (ρ.IntertwiningMap σ)) ^ 2 := by
  classical
  let P := unitaryIsotypicProj ρ σ hσ
  have hP := isStarProjection_unitaryIsotypicProj ρ σ hσ
  have hPM := unitaryIsotypicProj_mem_commutantStarSubalgebra ρ σ hσ
  rw [(compressedCommutantLinearEquivEndSubalgebra hPM hP).finrank_eq]
  let τ := (commutantRangeSubrep P hPM).toRepresentation
  let m := Module.finrank ℂ (ρ.IntertwiningMap σ)
  have hm : m = Module.finrank ℂ (ρ.asModule →ₗ[ℂ[G]] σ.asModule) :=
    (Representation.IntertwiningMap.equivLinearMapAsModule ρ σ).finrank_eq
  have heq_sub : (commutantRangeSubrep P hPM).toSubmodule =
      (unitaryIsotypicSubrep ρ σ).toSubmodule :=
    range_unitaryIsotypicProj ρ σ hσ
  have : IsSimpleModule ℂ[G] ρ.asModule := inferInstance
  have : FiniteDimensional ℂ ρ.asModule := Module.Finite.equiv ρ.asModuleEquiv
  have : FiniteDimensional ℂ σ.asModule := Module.Finite.equiv σ.asModuleEquiv
  obtain ⟨eIso⟩ := TauCeti.nonempty_linearEquiv_isotypicComponent
    (k := ℂ) (A := ℂ[G]) (M := σ.asModule) (S := ρ.asModule)
  let e1 : τ.Equiv (unitaryIsotypicSubrep ρ σ).toRepresentation :=
    Representation.Equiv.mk (LinearEquiv.ofEq _ _ heq_sub) fun _ ↦ LinearMap.ext fun _ ↦ rfl
  let eMod : τ.asModule ≃ₗ[ℂ[G]] (Fin m → ρ.asModule) :=
    (TauCeti.Representation.asModuleLinearEquivOfEquiv e1).trans
      (((unitaryIsotypicSubrep ρ σ).asModuleEquivAsSubmodule.trans
        (.ofEq _ _ (SetLike.ext fun _ ↦ Iff.rfl))).trans (hm ▸ eIso))
  rw [((intertwiningLinearEquivEndSubalgebra τ).symm.trans
      (Representation.IntertwiningMap.equivLinearMapAsModule τ τ)).finrank_eq,
    (eMod.conjAlgEquiv ℂ).toLinearEquiv.finrank_eq,
    (endVecAlgEquivMatrixEnd (Fin m) ℂ ℂ[G] ρ.asModule).toLinearEquiv.finrank_eq,
    Module.finrank_matrix, Fintype.card_fin,
    (TauCeti.endAlgEquivSelfOfIsSimpleModule (k := ℂ) (A := ℂ[G])
      (S := ρ.asModule)).toLinearEquiv.finrank_eq, Module.finrank_self, mul_one, sq]

section CompleteFamilyRanks

variable {ι : Type*} [Fintype ι] {W : ι → Type*}
  [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)] [∀ i, FiniteDimensional ℂ (W i)]

/-- **Sum-of-squares formula for `A_σ`**: `dim A_σ = ∑_{i present} d_{ρ_i}^2`. -/
theorem finrank_groupAlgebraImageStarSubalgebra_eq_sum
    (ρ : ∀ i, Representation ℂ G (W i)) [∀ i, (ρ i).IsIrreducible]
    (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G)) (σ : Representation ℂ G H)
    (hσ : IsUnitary σ) :
    Module.finrank ℂ (groupAlgebraImageStarSubalgebra σ hσ) =
      ∑ i ∈ presentIsotypicIndices ρ σ hσ, (Module.finrank ℂ (W i)) ^ 2 := by
  let M := groupAlgebraImageStarSubalgebra σ hσ
  rw [StarSubalgebra.finrank_eq_sum_finrank_compressedSubmodule M
    (fun i ↦ unitaryIsotypicProj (ρ i) σ hσ)
    (fun i ↦ unitaryIsotypicProj_mem_groupAlgebraImageStarSubalgebra (ρ i) σ hσ)
    (fun i _ ha ↦ VonNeumannAlgebra.mul_comm_of_mem_center
      (unitaryIsotypicProj_mem_vnaCenter_groupAlgebraImage (ρ i) σ hσ)
      ((StarSubalgebra.mem_toVonNeumannAlgebraOfFiniteDimensional _).mpr ha))
    (fun i ↦ (isStarProjection_unitaryIsotypicProj (ρ i) σ hσ).isIdempotentElem)
    (fun _ _ hij ↦ unitaryIsotypicProj_mul_eq_zero (hind hij) σ hσ)
    (sum_unitaryIsotypicProj ρ hind hcard σ hσ)]
  exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦
    finrank_compressedSubmodule_groupAlgebraImage_of_eq_zero (ρ i) σ hσ
      (not_not.mp (mt mem_presentIsotypicIndices_iff.mpr hi))).symm.trans
    (Finset.sum_congr rfl fun i hi ↦ finrank_compressedSubmodule_groupAlgebraImage_of_ne_zero
      (ρ i) σ hσ (mem_presentIsotypicIndices_iff.mp hi))

/-- **Center dimension equals number of present sectors**:
`dim Z(A_σ) = dim Z(End_G(H)) = #present`. -/
theorem finrank_vnaCenter_eq_card_presentIsotypicIndices
    (ρ : ∀ i, Representation ℂ G (W i)) [∀ i, (ρ i).IsIrreducible]
    (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G)) (σ : Representation ℂ G H)
    (hσ : IsUnitary σ) :
    Module.finrank ℂ
        ((groupAlgebraImageStarSubalgebra σ hσ).toVonNeumannAlgebraOfFiniteDimensional.center) =
        (presentIsotypicIndices ρ σ hσ).card ∧
      Module.finrank ℂ
        ((commutantStarSubalgebra σ hσ).toVonNeumannAlgebraOfFiniteDimensional.center) =
        (presentIsotypicIndices ρ σ hσ).card := by
  have h1 : Module.finrank ℂ
      ((groupAlgebraImageStarSubalgebra σ hσ).toVonNeumannAlgebraOfFiniteDimensional.center) =
      (presentIsotypicIndices ρ σ hσ).card := by
    rw [Module.finrank_eq_card_basis (basisVnaCenterOfCompleteFamily ρ hind hcard σ hσ),
      Fintype.card_coe]
  exact ⟨h1, (vnaCenter_commutant_eq_vnaCenter_groupAlgebraImage σ hσ).symm ▸ h1⟩

end CompleteFamilyRanks
end FiniteG

/-- **Sum-of-squares formula for the equivariant commutant**: `dim End_G(H) = ∑_i m_i^2`. -/
theorem finrank_commutantStarSubalgebra_eq_sum [Finite G] {ι : Type*} [Fintype ι] {W : ι → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)] [∀ i, FiniteDimensional ℂ (W i)]
    (ρ : ∀ i, Representation ℂ G (W i)) [∀ i, (ρ i).IsIrreducible]
    (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G)) (σ : Representation ℂ G H)
    (hσ : IsUnitary σ) :
    Module.finrank ℂ (commutantStarSubalgebra σ hσ) =
      ∑ i, (Module.finrank ℂ ((ρ i).IntertwiningMap σ)) ^ 2 := by
  let _ := Fintype.ofFinite G
  rw [StarSubalgebra.finrank_eq_sum_finrank_compressedSubmodule (commutantStarSubalgebra σ hσ)
    (fun i ↦ unitaryIsotypicProj (ρ i) σ hσ)
    (fun i ↦ unitaryIsotypicProj_mem_commutantStarSubalgebra (ρ i) σ hσ)
    (fun i _ ha ↦ VonNeumannAlgebra.mul_comm_of_mem_center
      (unitaryIsotypicProj_mem_vnaCenter_commutant (ρ i) σ hσ)
      ((StarSubalgebra.mem_toVonNeumannAlgebraOfFiniteDimensional _).mpr ha))
    (fun i ↦ (isStarProjection_unitaryIsotypicProj (ρ i) σ hσ).isIdempotentElem)
    (fun _ _ hij ↦ unitaryIsotypicProj_mul_eq_zero (hind hij) σ hσ)
    (sum_unitaryIsotypicProj ρ hind hcard σ hσ)]
  exact Finset.sum_congr rfl fun i _ ↦
    finrank_compressedSubmodule_commutant_unitaryIsotypicProj (ρ i) σ hσ

end BlockRanks

section IrreducibilityCriterion

variable {G H : Type*} [Group G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]

/-- **Irreducibility vs compressed commutant rank-one criterion** (arbitrary group `G`). -/
theorem isIrreducible_commutantRangeSubrep_iff_finrank_compressed_eq_one
    (σ : Representation ℂ G H) (hσ : IsUnitary σ) {P : H →L[ℂ] H}
    (hPM : P ∈ commutantStarSubalgebra σ hσ) (hP : IsStarProjection P) :
    (commutantRangeSubrep P hPM).toRepresentation.IsIrreducible ↔
      Module.finrank ℂ
        (StarSubalgebra.compressedSubmodule P (commutantStarSubalgebra σ hσ)) = 1 := by
  let τ := (commutantRangeSubrep P hPM).toRepresentation
  rw [(compressedCommutantLinearEquivEndSubalgebra hPM hP).finrank_eq]
  refine ⟨fun _ ↦ (isOfRealType_iff_finrank_eq_one τ).mp
    (Representation.IsIrreducible.isOfRealType_of_isAlgClosed τ), fun hfin ↦ ?_⟩
  have _ : τ.IsSemisimpleRepresentation :=
    isSemisimpleRepresentation_of_isUnitary (isUnitary_subrepresentation hσ _)
  exact Representation.isIrreducible_of_finrank_intertwiningMap_self_eq_one
    ((intertwiningLinearEquivEndSubalgebra τ).finrank_eq.trans hfin)

/-- Every equivariant operator compresses to `c • P` on an irreducible subrepresentation. -/
theorem exists_smul_compressed_of_isIrreducible (σ : Representation ℂ G H) (hσ : IsUnitary σ)
    {P : H →L[ℂ] H} (hPM : P ∈ commutantStarSubalgebra σ hσ) (hP : IsStarProjection P)
    (hne : P ≠ 0) (hirr : (commutantRangeSubrep P hPM).toRepresentation.IsIrreducible)
    {M : H →L[ℂ] H} (hMM : M ∈ commutantStarSubalgebra σ hσ) :
    ∃ c : ℂ, P * M * P = c • P := by
  let P_sub : StarSubalgebra.compressedSubmodule P (commutantStarSubalgebra σ hσ) :=
    ⟨P, StarSubalgebra.mem_compressedSubmodule_iff.mpr
      ⟨1, one_mem _, by rw [mul_one, hP.isIdempotentElem.eq]⟩⟩
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' P_sub
    (fun h0 ↦ hne (congrArg Subtype.val h0))).mp
    ((isIrreducible_commutantRangeSubrep_iff_finrank_compressed_eq_one σ hσ hPM hP).mp hirr)
    ⟨P * M * P, StarSubalgebra.mul_mul_mem_compressedSubmodule hMM⟩
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

/-- When `P ∈ Z(End_G(H))` has irreducible range, every `M ∈ End_G(H)` acts on `range P` as `c • v`.
-/
theorem exists_smul_mul_of_isIrreducible_of_mem_center (σ : Representation ℂ G H)
    (hσ : IsUnitary σ) {P : H →L[ℂ] H} (hPM : P ∈ commutantStarSubalgebra σ hσ)
    (hP : IsStarProjection P) (hne : P ≠ 0)
    (hPc : P ∈ (commutantStarSubalgebra σ hσ).toVonNeumannAlgebraOfFiniteDimensional.center)
    (hirr : (commutantRangeSubrep P hPM).toRepresentation.IsIrreducible)
    {M : H →L[ℂ] H} (hMM : M ∈ commutantStarSubalgebra σ hσ) :
    ∃ c : ℂ, M * P = c • P ∧ ∀ v ∈ LinearMap.range (P : H →ₗ[ℂ] H), M v = c • v := by
  obtain ⟨c, hc⟩ := exists_smul_compressed_of_isIrreducible σ hσ hPM hP hne hirr hMM
  have hMP : M * P = c • P :=
    (congrArg (M * ·) hP.isIdempotentElem.eq.symm).trans <|
      (mul_assoc M P P).symm.trans <|
        (congrArg (· * P) (VonNeumannAlgebra.mul_comm_of_mem_center hPc
          ((StarSubalgebra.mem_toVonNeumannAlgebraOfFiniteDimensional _).mpr hMM)).symm).trans hc
  exact ⟨c, hMP, fun v ⟨w, hw⟩ ↦ hw ▸ DFunLike.congr_fun hMP w⟩

/-- **Forced multiplet**: an irreducible projection `P` with `2 ≤ dim (range P)` collapses the
compressed commutant to `finrank = 1`, forcing every equivariant operator to compress to `c • P`. -/
theorem forcedMultiplet_of_isIrreducible_of_two_le_finrank (σ : Representation ℂ G H)
    (hσ : IsUnitary σ) {P : H →L[ℂ] H} (hPM : P ∈ commutantStarSubalgebra σ hσ)
    (hP : IsStarProjection P) (hne : P ≠ 0)
    (hdim : 2 ≤ Module.finrank ℂ (LinearMap.range (P : H →ₗ[ℂ] H)))
    (hirr : (commutantRangeSubrep P hPM).toRepresentation.IsIrreducible) :
    Module.finrank ℂ (StarSubalgebra.compressedSubmodule P (commutantStarSubalgebra σ hσ)) = 1 ∧
      1 < Module.finrank ℂ (LinearMap.range (P : H →ₗ[ℂ] H)) ∧
      ∀ M ∈ commutantStarSubalgebra σ hσ, ∃ c : ℂ, P * M * P = c • P :=
  ⟨(isIrreducible_commutantRangeSubrep_iff_finrank_compressed_eq_one σ hσ hPM hP).mp hirr,
    by omega, fun _ hMM ↦ exists_smul_compressed_of_isIrreducible σ hσ hPM hP hne hirr hMM⟩

end IrreducibilityCriterion

/-! ### Section 4: Concrete `[Nontrivial]` Sharpness Counterexample and `S₃` 2D Standard Sector -/

section ConcreteWitnesses

/-- Diagonal sign representation of `Multiplicative (ZMod 2)` on `EuclideanSpace ℂ (Fin 2)`. -/
@[expose] def zmodTwoSignDiag :
    Representation ℂ (Multiplicative (ZMod 2)) (EuclideanSpace ℂ (Fin 2)) where
  toFun g :=
    { toFun v := WithLp.toLp 2 fun i ↦
        if i = 0 then v.ofLp 0 else (if Multiplicative.toAdd g = 0 then (1 : ℂ) else -1) * v.ofLp 1
      map_add' _ _ := by ext i; fin_cases i <;> simp [mul_add]
      map_smul' _ _ := by ext i; fin_cases i <;> simp [mul_left_comm] }
  map_one' := by ext v i; fin_cases i <;> simp
  map_mul' g h := by
    ext v i
    have h2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := rfl
    fin_cases i <;> rcases h2 (Multiplicative.toAdd g) with hg | hg <;>
      rcases h2 (Multiplicative.toAdd h) with hh | hh <;>
      simp [toAdd_mul, hg, hh, h11]
/-- Definitional unfolding of `Representation.zmodTwoSignDiag`. -/
theorem zmodTwoSignDiag_def (g : Multiplicative (ZMod 2)) (v : EuclideanSpace ℂ (Fin 2)) :
    zmodTwoSignDiag g v = WithLp.toLp 2 fun i ↦
      if i = 0 then v.ofLp 0 else (if Multiplicative.toAdd g = 0 then (1 : ℂ) else -1) * v.ofLp 1 :=
  rfl
@[simp, grind =] theorem zmodTwoSignDiag_apply_ofLp (g : Multiplicative (ZMod 2))
    (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    (zmodTwoSignDiag g v).ofLp i = if i = 0 then v.ofLp 0
      else (if Multiplicative.toAdd g = 0 then (1 : ℂ) else -1) * v.ofLp 1 := rfl
/-- `zmodTwoSignDiag` is unitary. -/
theorem isUnitary_zmodTwoSignDiag : IsUnitary zmodTwoSignDiag := fun g v w ↦ by
  have h2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    zmodTwoSignDiag_apply_ofLp, Pi.star_apply]
  rcases h2 (Multiplicative.toAdd g) with hg | hg <;> simp [hg]
/-- Self-adjoint equivariant splitting operator `diag(1, -1)` on `EuclideanSpace ℂ (Fin 2)`. -/
@[expose] noncomputable def zmodTwoSplitOp :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap (zmodTwoSignDiag (Multiplicative.ofAdd 1))
/-- Definitional unfolding of `Representation.zmodTwoSplitOp`. -/
theorem zmodTwoSplitOp_def :
    zmodTwoSplitOp = LinearMap.toContinuousLinearMap (zmodTwoSignDiag (Multiplicative.ofAdd 1)) :=
  rfl
@[simp, grind =] theorem zmodTwoSplitOp_apply_ofLp (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    (zmodTwoSplitOp v).ofLp i = if i = 0 then v.ofLp 0 else -v.ofLp 1 := by
  rw [zmodTwoSplitOp_def, LinearMap.coe_toContinuousLinearMap', zmodTwoSignDiag_apply_ofLp]
  fin_cases i <;> simp
/-- `zmodTwoSplitOp` is self-adjoint (`IsSelfAdjoint`). -/
theorem isSelfAdjoint_zmodTwoSplitOp : IsSelfAdjoint zmodTwoSplitOp := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro u v
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    ContinuousLinearMap.coe_coe, zmodTwoSplitOp_apply_ofLp, Pi.star_apply, ↓reduceIte,
    one_ne_zero, star_neg]; ring
/-- `zmodTwoSplitOp` lies in `commutantStarSubalgebra zmodTwoSignDiag`. -/
theorem zmodTwoSplitOp_mem_commutantStarSubalgebra :
    zmodTwoSplitOp ∈ commutantStarSubalgebra zmodTwoSignDiag isUnitary_zmodTwoSignDiag := by
  rw [mem_commutantStarSubalgebra_iff]; intro g v; ext i
  have h2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h2 (Multiplicative.toAdd g) with hg | hg <;> fin_cases i <;> simp [hg]

private def basisVec2 (k : Fin 2) : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (Pi.single k 1)
@[simp] private lemma basisVec2_ofLp (k i : Fin 2) :
    (basisVec2 k).ofLp i = if i = k then 1 else 0 := by simp [basisVec2, eq_comm]

/-- The compressed commutant of `zmodTwoSignDiag` at `P = 1` has complex dimension `2`. -/
theorem finrank_compressedSubmodule_one_zmodTwoSignDiag :
    Module.finrank ℂ (StarSubalgebra.compressedSubmodule
      (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (commutantStarSubalgebra zmodTwoSignDiag isUnitary_zmodTwoSignDiag)) = 2 := by
  rw [StarSubalgebra.compressedSubmodule_one]
  let b : Fin 2 → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := ![1, zmodTwoSplitOp]
  have hli : LinearIndependent ℂ b := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hsum : c 0 • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) +
        c 1 • zmodTwoSplitOp = 0 := by simpa [Fin.sum_univ_two, b] using hc
    have h0 := congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
      (T (basisVec2 0)).ofLp 0) hsum
    have h1 := congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
      (T (basisVec2 1)).ofLp 1) hsum
    simp only [add_apply, smul_apply, one_apply_eq_self, basisVec2_ofLp, zmodTwoSplitOp_apply_ofLp,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, zero_apply, PiLp.zero_apply] at h0 h1
    norm_num at h0 h1
    have hc0 : c 0 = 0 := by linear_combination (h0 + h1) / 2
    have hc1 : c 1 = 0 := by linear_combination (h0 - h1) / 2
    intro i; fin_cases i <;> simp [hc0, hc1]
  have hspan : (commutantStarSubalgebra zmodTwoSignDiag
      isUnitary_zmodTwoSignDiag).toSubalgebra.toSubmodule = Submodule.span ℂ (Set.range b) := by
    refine le_antisymm (fun A hA ↦ ?_) (Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ ?_)
    · have hcomm := (mem_commutantStarSubalgebra_iff _ _).mp hA (Multiplicative.ofAdd 1)
      have hne0 : (Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2))) ≠ 0 := by decide
      have h01 : (A (basisVec2 0)).ofLp 1 = 0 := by
        have hv := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w.ofLp 1) (hcomm (basisVec2 0))
        have hz0 : zmodTwoSignDiag (Multiplicative.ofAdd 1) (basisVec2 0) = basisVec2 0 := by
          ext i; fin_cases i <;> simp
        rw [hz0, zmodTwoSignDiag_apply_ofLp] at hv
        simp only [Fin.isValue, one_ne_zero, ↓reduceIte, hne0, neg_mul, one_mul] at hv
        exact CharZero.eq_neg_self_iff.mp hv
      have h10 : (A (basisVec2 1)).ofLp 0 = 0 := by
        have hv := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w.ofLp 0) (hcomm (basisVec2 1))
        have hz1 : zmodTwoSignDiag (Multiplicative.ofAdd 1) (basisVec2 1) = -(basisVec2 1) := by
          ext i; fin_cases i <;> simp
        rw [hz1, map_neg, PiLp.neg_apply, zmodTwoSignDiag_apply_ofLp] at hv
        simp only [Fin.isValue, ↓reduceIte] at hv; exact CharZero.eq_neg_self_iff.mp hv.symm
      let α := (A (basisVec2 0)).ofLp 0; let β := (A (basisVec2 1)).ofLp 1
      have hA_eq : A = ((α + β) / 2) • 1 + ((α - β) / 2) • zmodTwoSplitOp := by
        ext v i; have hv : v = v.ofLp 0 • basisVec2 0 + v.ofLp 1 • basisVec2 1 := by
          ext j; fin_cases j <;> simp
        conv_lhs => rw [hv, map_add, map_smul, map_smul]
        fin_cases i <;> simp [α, β, h01, h10] <;> ring
      rw [hA_eq]; exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    · subst hi; fin_cases i
      · exact one_mem (commutantStarSubalgebra zmodTwoSignDiag isUnitary_zmodTwoSignDiag)
      · exact zmodTwoSplitOp_mem_commutantStarSubalgebra
  change Module.finrank ℂ (commutantStarSubalgebra zmodTwoSignDiag
    isUnitary_zmodTwoSignDiag).toSubalgebra.toSubmodule = 2
  rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]

/-- **Sharpness counterexample**: for `zmodTwoSignDiag` and `P = 1`, `range P` is 2D with
nonscalar group action, yet reducible, its compressed commutant has `finrank = 2 ≠ 1`, and
`zmodTwoSplitOp` splits `range P` into two 1D eigenspaces. -/
theorem zmodTwoSignDiag_nonscalar_yet_reducible :
    let P : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := 1
    let hPM : P ∈ commutantStarSubalgebra zmodTwoSignDiag isUnitary_zmodTwoSignDiag := one_mem _
    IsStarProjection P ∧
      Module.finrank ℂ (LinearMap.range (P : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ]
        EuclideanSpace ℂ (Fin 2))) = 2 ∧
      (∃ g : Multiplicative (ZMod 2), ∀ c : ℂ,
        P * isUnitary_zmodTwoSignDiag.toContRepresentation g * P ≠ c • P) ∧
      ¬ (commutantRangeSubrep P hPM).toRepresentation.IsIrreducible ∧
      Module.finrank ℂ (StarSubalgebra.compressedSubmodule P
        (commutantStarSubalgebra zmodTwoSignDiag isUnitary_zmodTwoSignDiag)) = 2 ∧
      (IsSelfAdjoint zmodTwoSplitOp ∧
        zmodTwoSplitOp ∈ commutantStarSubalgebra zmodTwoSignDiag isUnitary_zmodTwoSignDiag ∧
        (∀ c : ℂ, zmodTwoSplitOp ≠ c • P) ∧
        Module.End.eigenspace (zmodTwoSplitOp : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ]
          EuclideanSpace ℂ (Fin 2)) 1 ≠ ⊥ ∧
        Module.End.eigenspace (zmodTwoSplitOp : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ]
          EuclideanSpace ℂ (Fin 2)) (-1) ≠ ⊥) := by
  intro P hPM
  have hP := IsStarProjection.one (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
  have hr : LinearMap.range (P : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) = ⊤ :=
    by ext v; simp [P]
  have hne0 : (Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2))) ≠ 0 := by decide
  refine ⟨hP, by rw [hr, finrank_top, finrank_euclideanSpace_fin],
    ⟨Multiplicative.ofAdd 1, fun c hc ↦ ?_⟩, ?_, finrank_compressedSubmodule_one_zmodTwoSignDiag,
    isSelfAdjoint_zmodTwoSplitOp, zmodTwoSplitOp_mem_commutantStarSubalgebra, fun c hc ↦ ?_,
    (Submodule.ne_bot_iff _).mpr ⟨basisVec2 0, Module.End.mem_eigenspace_iff.mpr
      (by ext i; fin_cases i <;> simp), fun h ↦ by
      have := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w.ofLp 0) h; simp at this⟩,
    (Submodule.ne_bot_iff _).mpr ⟨basisVec2 1, Module.End.mem_eigenspace_iff.mpr
      (by ext i; fin_cases i <;> simp), fun h ↦ by
      have := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w.ofLp 1) h; simp at this⟩⟩
  · have h0 := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w.ofLp 0)
      (DFunLike.congr_fun hc (basisVec2 0))
    have h1 := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w.ofLp 1)
      (DFunLike.congr_fun hc (basisVec2 1))
    simp only [P, one_mul, mul_one, IsUnitary.toContRepresentation_apply,
      zmodTwoSignDiag_apply_ofLp, basisVec2_ofLp, hne0, smul_apply, PiLp.smul_apply,
      smul_eq_mul] at h0 h1; norm_num at h0 h1; rw [← h0] at h1; norm_num at h1
  · rw [isIrreducible_commutantRangeSubrep_iff_finrank_compressed_eq_one zmodTwoSignDiag
      isUnitary_zmodTwoSignDiag hPM hP, finrank_compressedSubmodule_one_zmodTwoSignDiag]; norm_num
  · have h0 := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w.ofLp 0)
      (DFunLike.congr_fun hc (basisVec2 0))
    have h1 := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w.ofLp 1)
      (DFunLike.congr_fun hc (basisVec2 1))
    simp only [P, zmodTwoSplitOp_apply_ofLp, basisVec2_ofLp, smul_apply, one_apply_eq_self,
      PiLp.smul_apply, smul_eq_mul] at h0 h1; norm_num at h0 h1; rw [← h0] at h1; norm_num at h1

/-- Orthogonal projection `(1/3) • J` onto the 1D trivial sector of `permEuclideanThree`. -/
@[expose] noncomputable def trivProjEuclideanThree :
    EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) := (3⁻¹ : ℂ) • allOnesEuclideanThree
/-- Orthogonal projection `1 - (1/3) • J` onto the 2D standard sector of `permEuclideanThree`. -/
@[expose] noncomputable def stdProjEuclideanThree :
    EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) := 1 - trivProjEuclideanThree
/-- Definitional unfolding of `Representation.trivProjEuclideanThree`. -/
theorem trivProjEuclideanThree_def : trivProjEuclideanThree = (3⁻¹ : ℂ) • allOnesEuclideanThree :=
  rfl
/-- Definitional unfolding of `Representation.stdProjEuclideanThree`. -/
theorem stdProjEuclideanThree_def : stdProjEuclideanThree = 1 - trivProjEuclideanThree := rfl
@[simp, grind =] theorem trivProjEuclideanThree_apply_ofLp (v : EuclideanSpace ℂ (Fin 3))
    (i : Fin 3) : (trivProjEuclideanThree v).ofLp i = (3⁻¹ : ℂ) * ∑ j : Fin 3, v.ofLp j := by
  simp [trivProjEuclideanThree_def]
@[simp, grind =] theorem stdProjEuclideanThree_apply_ofLp (v : EuclideanSpace ℂ (Fin 3))
    (i : Fin 3) :
    (stdProjEuclideanThree v).ofLp i = v.ofLp i - (3⁻¹ : ℂ) * ∑ j : Fin 3, v.ofLp j := by
  simp [stdProjEuclideanThree_def]
private lemma allOnesEuclideanThree_mul_self :
    allOnesEuclideanThree * allOnesEuclideanThree = (3 : ℂ) • allOnesEuclideanThree := by
  ext v i; change (allOnesEuclideanThree (allOnesEuclideanThree v)).ofLp i = _
  simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- `trivProjEuclideanThree` is an orthogonal `$*$`-projection. -/
theorem isStarProjection_trivProjEuclideanThree : IsStarProjection trivProjEuclideanThree :=
  ⟨by change trivProjEuclideanThree * trivProjEuclideanThree = trivProjEuclideanThree
      rw [trivProjEuclideanThree_def, smul_mul_smul_comm, allOnesEuclideanThree_mul_self, smul_smul]
      norm_num,
   by change star trivProjEuclideanThree = trivProjEuclideanThree
      rw [trivProjEuclideanThree_def, star_smul, isSelfAdjoint_allOnesEuclideanThree.star_eq]
      norm_num⟩
/-- `stdProjEuclideanThree` is an orthogonal `$*$`-projection. -/
theorem isStarProjection_stdProjEuclideanThree : IsStarProjection stdProjEuclideanThree := by
  have ht := isStarProjection_trivProjEuclideanThree
  exact ⟨by change (1 - trivProjEuclideanThree) * (1 - trivProjEuclideanThree) =
              1 - trivProjEuclideanThree
            rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, ht.isIdempotentElem.eq]; abel,
         by change star (1 - trivProjEuclideanThree) = 1 - trivProjEuclideanThree
            rw [star_sub, star_one, ht.isSelfAdjoint.star_eq]⟩
/-- `trivProjEuclideanThree` lies in `commutantStarSubalgebra permEuclideanThree`. -/
theorem trivProjEuclideanThree_mem_commutantStarSubalgebra :
    trivProjEuclideanThree ∈
      commutantStarSubalgebra permEuclideanThree isUnitary_permEuclideanThree :=
  SMulMemClass.smul_mem _ allOnesEuclideanThree_mem_commutantStarSubalgebra
/-- `stdProjEuclideanThree` lies in `commutantStarSubalgebra permEuclideanThree`. -/
theorem stdProjEuclideanThree_mem_commutantStarSubalgebra :
    stdProjEuclideanThree ∈
      commutantStarSubalgebra permEuclideanThree isUnitary_permEuclideanThree :=
  sub_mem (one_mem _) trivProjEuclideanThree_mem_commutantStarSubalgebra

/-- `trivProjEuclideanThree` and `stdProjEuclideanThree` are nonzero and orthogonal. -/
theorem trivProjEuclideanThree_ne_zero_and_stdProjEuclideanThree_ne_zero :
    trivProjEuclideanThree ≠ 0 ∧ stdProjEuclideanThree ≠ 0 ∧
      trivProjEuclideanThree * stdProjEuclideanThree = 0 := by
  let e0 : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, by rw [stdProjEuclideanThree_def, mul_sub, mul_one,
    isStarProjection_trivProjEuclideanThree.isIdempotentElem.eq, sub_self]⟩
  · have h0 := congrArg (fun w : EuclideanSpace ℂ (Fin 3) ↦ w.ofLp 0) (DFunLike.congr_fun h e0)
    simp [e0, Fin.sum_univ_three] at h0
  · have h0 := congrArg (fun w : EuclideanSpace ℂ (Fin 3) ↦ w.ofLp 0) (DFunLike.congr_fun h e0)
    simp [e0, Fin.sum_univ_three] at h0; norm_num at h0

/-- The compressed commutant of `permEuclideanThree` at `stdProjEuclideanThree` has dimension `1`.
-/
theorem finrank_compressedSubmodule_commutant_stdProjEuclideanThree :
    Module.finrank ℂ (StarSubalgebra.compressedSubmodule stdProjEuclideanThree
      (commutantStarSubalgebra permEuclideanThree isUnitary_permEuclideanThree)) = 1 := by
  have hSJ : stdProjEuclideanThree * allOnesEuclideanThree = 0 := by
    rw [stdProjEuclideanThree_def, sub_mul, one_mul, trivProjEuclideanThree_def, smul_mul_assoc,
      allOnesEuclideanThree_mul_self, smul_smul]; norm_num
  have hsub : StarSubalgebra.compressedSubmodule stdProjEuclideanThree
      (commutantStarSubalgebra permEuclideanThree isUnitary_permEuclideanThree) =
      ℂ ∙ stdProjEuclideanThree := by
    ext A; rw [StarSubalgebra.mem_compressedSubmodule_iff, Submodule.mem_span_singleton]
    refine ⟨fun ⟨B, hB, hBA⟩ ↦ ?_, fun ⟨a, ha⟩ ↦ ⟨a • 1, SMulMemClass.smul_mem a (one_mem _),
      ha ▸ by rw [mul_smul_comm, smul_mul_assoc, mul_one,
        isStarProjection_stdProjEuclideanThree.isIdempotentElem.eq]⟩⟩
    obtain ⟨a, _, rfl⟩ := mem_commutantStarSubalgebra_permEuclideanThree_iff.mp hB
    exact ⟨a, hBA ▸ by rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
      smul_mul_assoc, hSJ, zero_mul, smul_zero, add_zero, mul_one,
      isStarProjection_stdProjEuclideanThree.isIdempotentElem.eq]⟩
  rw [hsub, finrank_span_singleton
    trivProjEuclideanThree_ne_zero_and_stdProjEuclideanThree_ne_zero.2.1]

/-- The range of `stdProjEuclideanThree` has complex dimension `2`. -/
theorem finrank_range_stdProjEuclideanThree :
    Module.finrank ℂ (LinearMap.range (stdProjEuclideanThree :
      EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3))) = 2 := by
  have htriv_rng : LinearMap.range (trivProjEuclideanThree :
      EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)) =
      ℂ ∙ (WithLp.toLp 2 ![1, 1, 1] : EuclideanSpace ℂ (Fin 3)) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨v, rfl⟩; exact Submodule.mem_span_singleton.mpr
        ⟨(3⁻¹ : ℂ) * ∑ j : Fin 3, v.ofLp j, by ext i; fin_cases i <;> simp⟩
    · rw [Submodule.span_singleton_le_iff_mem]; refine ⟨WithLp.toLp 2 ![1, 1, 1], ?_⟩
      ext i; fin_cases i <;> simp [Fin.sum_univ_three] <;> norm_num
  have htriv_dim : Module.finrank ℂ (LinearMap.range (trivProjEuclideanThree :
      EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3))) = 1 := by
    rw [htriv_rng, finrank_span_singleton]; intro h0
    have h00 := congrArg (fun w : EuclideanSpace ℂ (Fin 3) ↦ w.ofLp 0) h0; simp at h00
  have hker_eq : LinearMap.range (stdProjEuclideanThree :
      EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)) =
      LinearMap.ker (trivProjEuclideanThree :
        EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)) := by
    ext v; rw [LinearMap.mem_range, LinearMap.mem_ker]; refine ⟨fun ⟨w, hw⟩ ↦ hw ▸ ?_, fun hv ↦
      ⟨v, by change v - trivProjEuclideanThree v = v
             rw [show trivProjEuclideanThree v = 0 from hv, sub_zero]⟩⟩
    change (trivProjEuclideanThree * stdProjEuclideanThree) w = 0
    rw [trivProjEuclideanThree_ne_zero_and_stdProjEuclideanThree_ne_zero.2.2, zero_apply]
  have hrk := LinearMap.finrank_range_add_finrank_ker (trivProjEuclideanThree :
    EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3))
  rw [htriv_dim, finrank_euclideanSpace_fin] at hrk; rw [hker_eq]; omega

/-- The 2D standard sector `commutantRangeSubrep stdProjEuclideanThree` is irreducible. -/
theorem isIrreducible_stdSubrepEuclideanThree :
    (commutantRangeSubrep stdProjEuclideanThree
      stdProjEuclideanThree_mem_commutantStarSubalgebra).toRepresentation.IsIrreducible :=
  (isIrreducible_commutantRangeSubrep_iff_finrank_compressed_eq_one permEuclideanThree
    isUnitary_permEuclideanThree stdProjEuclideanThree_mem_commutantStarSubalgebra
    isStarProjection_stdProjEuclideanThree).mpr
    finrank_compressedSubmodule_commutant_stdProjEuclideanThree

/-- `trivProjEuclideanThree` equals the isotypic projector of the trivial representation of `S₃`. -/
theorem trivProjEuclideanThree_eq_unitaryIsotypicProj :
    trivProjEuclideanThree = unitaryIsotypicProj
      (Representation.trivial ℂ (Equiv.Perm (Fin 3)) ℂ)
      permEuclideanThree isUnitary_permEuclideanThree := by
  have hcount : ∀ i j : Fin 3,
      (Finset.univ.filter fun σ : Equiv.Perm (Fin 3) ↦ σ⁻¹ i = j).card = 2 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> decide
  have hchar : ∀ σ : Equiv.Perm (Fin 3),
      (Representation.trivial ℂ (Equiv.Perm (Fin 3)) ℂ).character σ = 1 := fun _ ↦ by
    change LinearMap.trace ℂ ℂ (1 : ℂ →ₗ[ℂ] ℂ) = 1; simp
  have hofLp_sum : ∀ (f : Equiv.Perm (Fin 3) → EuclideanSpace ℂ (Fin 3)) (i : Fin 3),
      (∑ x, f x).ofLp i = ∑ x, (f x).ofLp i := fun f i ↦ by
    classical
    induction (Finset.univ : Finset (Equiv.Perm (Fin 3))) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  ext v i; rw [unitaryIsotypicProj_apply, trivProjEuclideanThree_apply_ofLp, hofLp_sum]
  simp only [hchar, map_one, mul_one, PiLp.smul_apply, smul_eq_mul, permEuclideanThree_apply_ofLp]
  have hcard6 : (Nat.card (Equiv.Perm (Fin 3)) : ℂ) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; norm_num
  simp_rw [hcard6]; rw [← Finset.mul_sum]
  have hfib : ∑ j : Fin 3, ∑ _σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) ↦ σ⁻¹ i = j),
      v.ofLp j = ∑ σ : Equiv.Perm (Fin 3), v.ofLp (σ⁻¹ i) := by
    simpa using Finset.sum_fiberwise' (Finset.univ : Finset (Equiv.Perm (Fin 3)))
      (fun σ : Equiv.Perm (Fin 3) ↦ σ⁻¹ i) (fun j ↦ v.ofLp j)
  rw [← hfib]; simp_rw [Finset.sum_const, hcount, nsmul_eq_mul, ← Finset.mul_sum]; ring

/-- `stdProjEuclideanThree` equals the isotypic projector of `commutantRangeSubrep
stdProjEuclideanThree`. -/
theorem stdProjEuclideanThree_eq_unitaryIsotypicProj :
    let stdRep := (commutantRangeSubrep stdProjEuclideanThree
      stdProjEuclideanThree_mem_commutantStarSubalgebra).toRepresentation
    have _ : stdRep.IsIrreducible := isIrreducible_stdSubrepEuclideanThree
    stdProjEuclideanThree =
      unitaryIsotypicProj stdRep permEuclideanThree isUnitary_permEuclideanThree := by
  intro stdRep _
  let P_std := unitaryIsotypicProj stdRep permEuclideanThree isUnitary_permEuclideanThree
  have hempty : IsEmpty ((Representation.trivial ℂ (Equiv.Perm (Fin 3)) ℂ).Equiv stdRep) :=
    ⟨fun e ↦ by
      have h1 := e.toLinearEquiv.finrank_eq
      change Module.finrank ℂ ℂ = Module.finrank ℂ (LinearMap.range (stdProjEuclideanThree :
        EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3))) at h1
      rw [Module.finrank_self, finrank_range_stdProjEuclideanThree] at h1; omega⟩
  have horth : trivProjEuclideanThree * P_std = 0 :=
    trivProjEuclideanThree_eq_unitaryIsotypicProj ▸
      unitaryIsotypicProj_mul_eq_zero hempty permEuclideanThree isUnitary_permEuclideanThree
  have h1 : P_std = stdProjEuclideanThree * P_std := by
    rw [stdProjEuclideanThree_def, sub_mul, one_mul, horth, sub_zero]
  have hsub_le : (commutantRangeSubrep stdProjEuclideanThree
      stdProjEuclideanThree_mem_commutantStarSubalgebra).toSubmodule ≤
      unitaryIsotypicSubspace stdRep permEuclideanThree := fun _ hv ↦
    (by rw [isotypicComponent]; exact le_sSup ⟨(commutantRangeSubrep stdProjEuclideanThree
      stdProjEuclideanThree_mem_commutantStarSubalgebra).asModuleEquivAsSubmodule.symm⟩ :
      (commutantRangeSubrep _ _).asSubmodule ≤ _) hv
  have h2 : P_std * stdProjEuclideanThree = stdProjEuclideanThree :=
    ContinuousLinearMap.ext fun v ↦ by
      obtain ⟨w, hw⟩ := (range_unitaryIsotypicProj stdRep permEuclideanThree
        isUnitary_permEuclideanThree).symm ▸ hsub_le (LinearMap.mem_range_self _ v)
      change P_std (stdProjEuclideanThree v) = stdProjEuclideanThree v
      rw [show (stdProjEuclideanThree v : EuclideanSpace ℂ (Fin 3)) = P_std w from hw.symm]
      exact DFunLike.congr_fun (isStarProjection_unitaryIsotypicProj stdRep permEuclideanThree
        isUnitary_permEuclideanThree).isIdempotentElem.eq w
  have hs := congrArg star h2
  rw [star_mul, isStarProjection_stdProjEuclideanThree.isSelfAdjoint.star_eq,
    (isStarProjection_unitaryIsotypicProj stdRep permEuclideanThree
      isUnitary_permEuclideanThree).isSelfAdjoint.star_eq] at hs
  exact (h1.trans hs).symm

/-- The compressed group-$*$-algebra image of `permEuclideanThree` at `stdProjEuclideanThree` has
dimension `4`. -/
theorem finrank_compressedSubmodule_groupAlgebraImage_stdProjEuclideanThree :
    Module.finrank ℂ (StarSubalgebra.compressedSubmodule stdProjEuclideanThree
      (groupAlgebraImageStarSubalgebra permEuclideanThree isUnitary_permEuclideanThree)) = 4 := by
  let stdRep := (commutantRangeSubrep stdProjEuclideanThree
    stdProjEuclideanThree_mem_commutantStarSubalgebra).toRepresentation
  have _ : stdRep.IsIrreducible := isIrreducible_stdSubrepEuclideanThree
  have heq := stdProjEuclideanThree_eq_unitaryIsotypicProj; dsimp only at heq
  rw [heq, finrank_compressedSubmodule_groupAlgebraImage_of_ne_zero stdRep permEuclideanThree
    isUnitary_permEuclideanThree
    (heq ▸ trivProjEuclideanThree_ne_zero_and_stdProjEuclideanThree_ne_zero.2.1)]
  change Module.finrank ℂ (LinearMap.range (stdProjEuclideanThree :
    EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3))) ^ 2 = 4
  rw [finrank_range_stdProjEuclideanThree]; norm_num

/-- **Positive 2D `S₃` standard-sector witness**: `stdProjEuclideanThree` cuts out the 2D
irreducible standard representation with compressed group-algebra rank `4` and commutant rank `1`.
-/
private theorem permEuclideanThree_standard_sector_witness :
    IsStarProjection stdProjEuclideanThree ∧
      stdProjEuclideanThree ∈
        commutantStarSubalgebra permEuclideanThree isUnitary_permEuclideanThree ∧
      Module.finrank ℂ (LinearMap.range (stdProjEuclideanThree :
        EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3))) = 2 ∧
      (commutantRangeSubrep stdProjEuclideanThree
        stdProjEuclideanThree_mem_commutantStarSubalgebra).toRepresentation.IsIrreducible ∧
      Module.finrank ℂ (StarSubalgebra.compressedSubmodule stdProjEuclideanThree
        (groupAlgebraImageStarSubalgebra permEuclideanThree isUnitary_permEuclideanThree)) = 4 ∧
      Module.finrank ℂ (StarSubalgebra.compressedSubmodule stdProjEuclideanThree
        (commutantStarSubalgebra permEuclideanThree isUnitary_permEuclideanThree)) = 1 ∧
      (∀ M ∈ commutantStarSubalgebra permEuclideanThree isUnitary_permEuclideanThree,
        ∃ c : ℂ, stdProjEuclideanThree * M * stdProjEuclideanThree = c • stdProjEuclideanThree) :=
  ⟨isStarProjection_stdProjEuclideanThree, stdProjEuclideanThree_mem_commutantStarSubalgebra,
    finrank_range_stdProjEuclideanThree, isIrreducible_stdSubrepEuclideanThree,
    finrank_compressedSubmodule_groupAlgebraImage_stdProjEuclideanThree,
    finrank_compressedSubmodule_commutant_stdProjEuclideanThree, fun _ hM ↦
      exists_smul_compressed_of_isIrreducible permEuclideanThree isUnitary_permEuclideanThree
        stdProjEuclideanThree_mem_commutantStarSubalgebra isStarProjection_stdProjEuclideanThree
        trivProjEuclideanThree_ne_zero_and_stdProjEuclideanThree_ne_zero.2.1
        isIrreducible_stdSubrepEuclideanThree hM⟩

end ConcreteWitnesses
end Representation

end PaperLib
