module

public import PaperLib.Combinatorics.Matroid.Flat
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import TauCeti.RepresentationTheory.RepresentationRing.Induction

import Mathlib.Algebra.Order.Group.Action
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.GroupTheory.GroupAction.Quotient
import PaperLib.RepresentationTheory.RepresentationRing.Mackey
import TauCeti.RepresentationTheory.RepresentationRing.Injective

/-!
# Equivariant Matroids and Equivariant Orbit-Induction Sums

Group-equivariant matroids (`PaperLib.Matroid.Equivariant`, `PaperLib.Matroid.Aut`, flat-lattice
action, stabilizer restrictions and contractions), coefficientwise polynomial additive maps
(`PaperLib.polyMapAddHom`), and conjugation-equivariant orbit-induction sums
(`PaperLib.orbitIndSum`, `PaperLib.polyOrbitIndSum`) in `TauCeti.repRing ℂ W` and
`Polynomial (TauCeti.repRing ℂ W)` with transversal independence, the fixed-point character-trace
formula, invariant splitting, equivariant bijection invariance, Frobenius projection formulas,
degree bounds, and `Fin 2` witnesses/counterexamples.

## Main definitions
- `PaperLib.Matroid.Equivariant`, `PaperLib.Matroid.Flat.instMulAction`,
  `PaperLib.Matroid.Equivariant.restrictStabilizer`,
  `PaperLib.Matroid.Equivariant.contractStabilizer`, `PaperLib.Matroid.Aut`,
  `PaperLib.polyMapAddHom`, `PaperLib.conjStabilizerEquiv`, `PaperLib.IsConjEquivariant`,
  `PaperLib.IsPolyConjEquivariant`, `PaperLib.orbitIndSum`, `PaperLib.polyOrbitIndSum`.

## Main results
- `PaperLib.orbitIndSum_eq_sum_reps`, `PaperLib.repRingCharacter_orbitIndSum`,
  `PaperLib.orbitIndSum_split_invariant`, `PaperLib.orbitIndSum_pullbackEquiv`,
  `PaperLib.orbitIndSum_mul_repRingRes`.

## References
- K. Gedeon, N. Proudfoot, and B. Young, *The equivariant Kazhdan–Lusztig polynomial of a
  matroid*, J. Combin. Theory Ser. A **150** (2017), 267–294,
  doi:10.1016/j.jcta.2017.03.007.
- B. Elias, N. Proudfoot, and M. Wakefield, *The Kazhdan–Lusztig polynomial of a matroid*,
  Adv. Math. **299** (2016), 36–70, doi:10.1016/j.aim.2016.05.005.
- J. Oxley, *Matroid Theory*, 2nd ed., Oxford Univ. Press, 2011,
  doi:10.1093/acprof:oso/9780198566946.001.0001.
-/

public section
open Set Set.Notation TauCeti
open scoped Pointwise Matroid

namespace PaperLib

/-! ### 1. Equivariant Matroids, Flat-Lattice Actions, Stabilizer Minors, and Automorphisms -/
namespace Matroid

/-- A group `W` acts equivariantly on `M : _root_.Matroid α` if scalar multiplication by every
`w : W` preserves both the ground set `M.E` and independence in `M`. -/
@[mk_iff]
class Equivariant (W : Type*) [Group W] {α : Type*} (M : _root_.Matroid α)
    [MulAction W α] : Prop where
  /-- Scalar multiplication preserves membership in `M.E`. -/
  smul_mem_ground : ∀ (w : W) {e : α}, e ∈ M.E → w • e ∈ M.E
  /-- Scalar multiplication preserves independent subsets of `M`. -/
  smul_indep : ∀ (w : W) {I : Set α}, M.Indep I → M.Indep (w • I)

export Equivariant (smul_mem_ground smul_indep)

section EquivariantBasic
variable {W : Type*} [Group W] {α : Type*} {M : _root_.Matroid α} [MulAction W α]
  [Equivariant W M]

private lemma mapEquiv_toPerm_eq (w : W) : M.mapEquiv (MulAction.toPerm w) = M :=
  _root_.Matroid.ext_indep (Subset.antisymm (by rintro _ ⟨e, he, rfl⟩; exact smul_mem_ground w he)
    fun e he ↦ ⟨w⁻¹ • e, smul_mem_ground w⁻¹ he, smul_inv_smul w e⟩) fun I _ ↦ by
    rw [_root_.Matroid.mapEquiv_indep_iff]
    exact ⟨fun hI ↦ smul_inv_smul w I ▸ smul_indep w hI, smul_indep w⁻¹⟩

@[simp] theorem smul_ground (w : W) : w • M.E = M.E := by
  conv_rhs => rw [← mapEquiv_toPerm_eq (M := M) w]
  rw [_root_.Matroid.mapEquiv_ground_eq]; rfl

@[simp, grind =] theorem smul_mem_ground_iff (w : W) {e : α} : w • e ∈ M.E ↔ e ∈ M.E :=
  ⟨fun h ↦ inv_smul_smul w e ▸ smul_mem_ground w⁻¹ h, smul_mem_ground w⟩

@[simp] theorem smul_subset_ground_iff (w : W) {X : Set α} : w • X ⊆ M.E ↔ X ⊆ M.E :=
  ⟨fun h _ he ↦ (smul_mem_ground_iff w).mp (h ⟨_, he, rfl⟩),
    by rintro h _ ⟨e, he, rfl⟩; exact smul_mem_ground w (h he)⟩

@[simp, grind =] theorem smul_indep_iff (w : W) {I : Set α} : M.Indep (w • I) ↔ M.Indep I :=
  ⟨fun h ↦ inv_smul_smul w I ▸ smul_indep w⁻¹ h, smul_indep w⟩

@[simp] theorem smul_dep_iff (w : W) {D : Set α} : M.Dep (w • D) ↔ M.Dep D := by
  rw [_root_.Matroid.dep_iff, _root_.Matroid.dep_iff, smul_indep_iff, smul_subset_ground_iff]

@[simp] theorem smul_isBase_iff (w : W) {B : Set α} : M.IsBase (w • B) ↔ M.IsBase B := by
  conv_lhs => rw [← mapEquiv_toPerm_eq (M := M) w]
  rw [_root_.Matroid.mapEquiv_isBase_iff]
  change M.IsBase (w⁻¹ • (w • B)) ↔ M.IsBase B; rw [inv_smul_smul]

/-- Pointwise `w`-translation sends bases of `M` to bases of `M`. -/
theorem smul_isBase (w : W) {B : Set α} (hB : M.IsBase B) : M.IsBase (w • B) :=
  (smul_isBase_iff w).mpr hB

@[simp] theorem smul_isBasis_iff (w : W) {I X : Set α} :
    M.IsBasis (w • I) (w • X) ↔ M.IsBasis I X := by
  conv_lhs => rw [← mapEquiv_toPerm_eq (M := M) w]
  rw [_root_.Matroid.mapEquiv_isBasis_iff]
  change M.IsBasis (w⁻¹ • (w • I)) (w⁻¹ • (w • X)) ↔ M.IsBasis I X
  rw [inv_smul_smul, inv_smul_smul]

@[simp] theorem smul_isBasis'_iff (w : W) {I X : Set α} :
    M.IsBasis' (w • I) (w • X) ↔ M.IsBasis' I X := by
  rw [_root_.Matroid.isBasis'_iff_isBasis_inter_ground,
    _root_.Matroid.isBasis'_iff_isBasis_inter_ground]
  have hinter : w • X ∩ M.E = w • (X ∩ M.E) := by
    conv_lhs => rw [← smul_ground (M := M) w]; exact (Set.smul_set_inter (a := w)).symm
  rw [hinter, smul_isBasis_iff]

/-- Pointwise `w`-translation sends circuits of `M` to circuits of `M`. -/
theorem smul_isCircuit (w : W) {C : Set α} (hC : M.IsCircuit C) : M.IsCircuit (w • C) := by
  rw [_root_.Matroid.isCircuit_iff] at hC ⊢
  refine ⟨(smul_dep_iff w).mpr hC.1, fun D hD hDC ↦ ?_⟩
  have hsub : w⁻¹ • D ⊆ C := by simpa using Set.smul_set_mono (a := w⁻¹) hDC
  simpa using congrArg (w • ·) (hC.2 ((smul_dep_iff w⁻¹).mpr hD) hsub)

@[simp] theorem smul_isCircuit_iff (w : W) {C : Set α} : M.IsCircuit (w • C) ↔ M.IsCircuit C :=
  ⟨fun h ↦ inv_smul_smul w C ▸ smul_isCircuit w⁻¹ h, smul_isCircuit w⟩

private lemma smul_mem_closure (w : W) {X : Set α} {e : α} (he : e ∈ M.closure X) :
    w • e ∈ M.closure (w • X) := by
  obtain ⟨I, hI⟩ := M.exists_isBasis' X
  have hIw : M.IsBasis' (w • I) (w • X) := (smul_isBasis'_iff w).mpr hI
  rw [← hI.closure_eq_closure, hI.indep.mem_closure_iff'] at he
  rw [← hIw.closure_eq_closure, hIw.indep.mem_closure_iff', smul_mem_ground_iff]
  refine ⟨he.1, fun h ↦ ⟨e, he.2 ((smul_indep_iff w).mp ?_), rfl⟩⟩
  rwa [Set.smul_set_insert w e I]

/-- Pointwise scalar multiplication commutes with `M.closure`. -/
theorem smul_closure (w : W) (X : Set α) : w • M.closure X = M.closure (w • X) := by
  refine Subset.antisymm ?_ fun e he ↦ ⟨w⁻¹ • e, ?_, smul_inv_smul w e⟩
  · rintro _ ⟨e, he, rfl⟩; exact smul_mem_closure w he
  · simpa using smul_mem_closure (M := M) w⁻¹ he

@[simp] theorem smul_isFlat_iff (w : W) {F : Set α} : M.IsFlat (w • F) ↔ M.IsFlat F := by
  rw [_root_.Matroid.isFlat_iff_closure_eq, _root_.Matroid.isFlat_iff_closure_eq, ← smul_closure]
  exact ⟨fun h ↦ by simpa using congrArg (w⁻¹ • ·) h, fun h ↦ congrArg (w • ·) h⟩

/-- Pointwise `w`-translation sends flats of `M` to flats of `M`. -/
theorem smul_isFlat (w : W) {F : Set α} (hF : M.IsFlat F) : M.IsFlat (w • F) :=
  (smul_isFlat_iff w).mpr hF

/-- Extended subset rank `eRk` is invariant under `W` for any `X : Set α`. -/
@[simp] theorem smul_eRk (w : W) (X : Set α) : M.eRk (w • X) = M.eRk X := by
  obtain ⟨I, hI⟩ := M.exists_isBasis' X
  rw [← hI.encard_eq_eRk, ← ((smul_isBasis'_iff w).mpr hI).encard_eq_eRk]
  exact (MulAction.injective w).encard_image I

/-- Natural-number subset rank `rk` is invariant under `W` for any `X : Set α`. -/
@[simp] theorem smul_rk (w : W) (X : Set α) : M.rk (w • X) = M.rk X := by
  rw [_root_.Matroid.rk_def, _root_.Matroid.rk_def, smul_eRk]

/-- Induced `W`-action on the bundled flat lattice `M.Flat` of an equivariant matroid `M`. -/
instance Flat.instMulAction : MulAction W M.Flat where
  smul w F := ⟨w • (F : Set α), smul_isFlat w F.isFlat⟩
  one_smul F := SetLike.coe_injective (one_smul W (F : Set α))
  mul_smul w₁ w₂ F := SetLike.coe_injective (mul_smul w₁ w₂ (F : Set α))

@[simp, norm_cast] theorem coe_smul_flat (w : W) (F : M.Flat) :
    ((w • F : M.Flat) : Set α) = w • (F : Set α) := rfl

@[simp] theorem Flat.mem_smul_iff (w : W) {F : M.Flat} {e : α} : e ∈ w • F ↔ w⁻¹ • e ∈ F := by
  rw [← SetLike.mem_coe, coe_smul_flat, mem_smul_set_iff_inv_smul_mem, SetLike.mem_coe]

/-- The induced `W`-action on `M.Flat` is monotone on the flat lattice. -/
instance Flat.instCovariantClassSMulLE : CovariantClass W M.Flat HSMul.hSMul LE.le :=
  ⟨fun _ _ _ h ↦ Set.smul_set_mono h⟩

@[simp] theorem Flat.smul_le_smul_iff (w : W) {F₁ F₂ : M.Flat} : w • F₁ ≤ w • F₂ ↔ F₁ ≤ F₂ :=
  ⟨fun h ↦ by simpa using smul_mono_right w⁻¹ h, fun h ↦ smul_mono_right w h⟩

@[simp] theorem Flat.smul_ofClosure (w : W) (X : Set α) :
    w • _root_.Matroid.Flat.ofClosure M X = _root_.Matroid.Flat.ofClosure M (w • X) :=
  SetLike.coe_injective (smul_closure w X)

/-- Natural-number rank on `M.Flat` is invariant under the induced `W`-action. -/
theorem rk_smul_flat (w : W) (F : M.Flat) : M.rk ((w • F : M.Flat) : Set α) = M.rk (F : Set α) := by
  rw [coe_smul_flat, smul_rk]

/-- The induced `W`-action on `M.Flat` fixes `⊥`. -/
theorem Flat.smul_bot (w : W) : w • (⊥ : M.Flat) = ⊥ := _root_.smul_bot w

/-- The induced `W`-action on `M.Flat` fixes `⊤`. -/
theorem Flat.smul_top (w : W) : w • (⊤ : M.Flat) = ⊤ := _root_.smul_top w

/-- Restricting `M` to `F : M.Flat` is equivariant under `MulAction.stabilizer W F`. -/
instance Equivariant.restrictStabilizer (F : M.Flat) :
    Equivariant (MulAction.stabilizer W F) (M ↾ (F : Set α)) where
  smul_mem_ground g {e} he := by
    have hF := congrArg SetLike.coe (MulAction.mem_stabilizer_iff.mp g.2)
    rw [_root_.Matroid.restrict_ground_eq] at he ⊢; rw [← hF]; exact ⟨e, he, rfl⟩
  smul_indep g {I} hI := by
    have hF := congrArg SetLike.coe (MulAction.mem_stabilizer_iff.mp g.2)
    rw [_root_.Matroid.restrict_indep_iff] at hI ⊢
    exact ⟨smul_indep (g : W) hI.1, hF ▸ Set.smul_set_mono hI.2⟩

/-- Contracting `F : M.Flat` in `M` is equivariant under `MulAction.stabilizer W F`. -/
instance Equivariant.contractStabilizer (F : M.Flat) :
    Equivariant (MulAction.stabilizer W F) (M ／ (F : Set α)) where
  smul_mem_ground g {e} he := by
    have hF := congrArg SetLike.coe (MulAction.mem_stabilizer_iff.mp (Subgroup.inv_mem _ g.2))
    rw [_root_.Matroid.contract_ground, mem_sdiff] at he ⊢
    exact ⟨smul_mem_ground (g : W) he.1, fun hm ↦ he.2 (hF ▸ ⟨(g : W) • e, hm, inv_smul_smul _ e⟩)⟩
  smul_indep g {I} hI := by
    have hF : (g : W) • (F : Set α) = (F : Set α) :=
      congrArg SetLike.coe (MulAction.mem_stabilizer_iff.mp g.2)
    obtain ⟨J, hJ⟩ := M.exists_isBasis (F : Set α) F.subset_ground
    have hJg : M.IsBasis ((g : W) • J) (F : Set α) :=
      hF ▸ (smul_isBasis_iff (M := M) (g : W)).mpr hJ
    rw [hJ.contract_indep_iff] at hI; rw [hJg.contract_indep_iff]
    change M.Indep ((g : W) • I ∪ (g : W) • J) ∧ Disjoint (F : Set α) ((g : W) • I)
    rw [← Set.smul_set_union, ← hF]
    exact ⟨smul_indep (g : W) hI.1,
      Set.disjoint_image_of_injective (MulAction.injective (g : W)) hI.2⟩
end EquivariantBasic
section PullbackAndAut
variable {α : Type*}
/-- Pulling back a `W`-equivariant action along `φ : H →* W` gives an `H`-equivariant matroid. -/
theorem Equivariant.compHom {W H : Type*} [Group W] [Group H] (M : _root_.Matroid α)
    [MulAction W α] [Equivariant W M] (φ : H →* W) :
    let _ : MulAction H α := MulAction.compHom α φ; Equivariant H M := by
  let _ : MulAction H α := MulAction.compHom α φ
  exact ⟨fun h {_} he ↦ smul_mem_ground (φ h) he, fun h {_} hI ↦ smul_indep (φ h) hI⟩

/-- Any trivial group action (`∀ w e, w • e = e`) makes every `M : _root_.Matroid α` equivariant. -/
theorem Equivariant.of_trivial {W : Type*} [Group W] (M : _root_.Matroid α) [MulAction W α]
    (htriv : ∀ (w : W) (e : α), w • e = e) : Equivariant W M where
  smul_mem_ground _ {_} he := by rwa [htriv]
  smul_indep w {I} hI := by
    have hEq : w • I = I := by ext e; simp [mem_smul_set, htriv]
    rwa [hEq]

/-- Product action `W × H` on `M` where `H` acts trivially (`MonoidHom.fst W H`). -/
theorem Equivariant.prodFst {W : Type*} [Group W] (H : Type*) [Group H] (M : _root_.Matroid α)
    [MulAction W α] [Equivariant W M] :
    let _ : MulAction (W × H) α := MulAction.compHom α (MonoidHom.fst W H)
    Equivariant (W × H) M := Equivariant.compHom M (MonoidHom.fst W H)

/-- Product action `H × W` on `M` where `H` acts trivially (`MonoidHom.snd H W`). -/
theorem Equivariant.prodSnd (H : Type*) [Group H] {W : Type*} [Group W] (M : _root_.Matroid α)
    [MulAction W α] [Equivariant W M] :
    let _ : MulAction (H × W) α := MulAction.compHom α (MonoidHom.snd H W)
    Equivariant (H × W) M := Equivariant.compHom M (MonoidHom.snd H W)

/-- The **automorphism group** `PaperLib.Matroid.Aut M` of ground-set permutations preserving
`M.Indep`. -/
@[expose] def Aut (M : _root_.Matroid α) : Subgroup (Equiv.Perm M.E) where
  carrier := {σ : Equiv.Perm M.E | ∀ I : Set M.E, M.Indep ((↑) '' (σ '' I)) ↔ M.Indep ((↑) '' I)}
  one_mem' _ := by simp
  mul_mem' {σ τ} hσ hτ I := by
    rw [Equiv.Perm.coe_mul, Set.image_comp]; exact (hσ (τ '' I)).trans (hτ I)
  inv_mem' {σ} hσ I := by
    have h := (hσ (σ.symm '' I)).symm; rw [Equiv.Perm.inv_def]; rwa [σ.image_symm_image] at h

@[grind =] theorem mem_aut_iff {M : _root_.Matroid α} {σ : Equiv.Perm M.E} :
    σ ∈ Aut M ↔ ∀ I : Set M.E, M.Indep ((↑) '' (σ '' I)) ↔ M.Indep ((↑) '' I) := Iff.rfl

/-- `Aut M` acts equivariantly on `M.restrictSubtype M.E : _root_.Matroid M.E`. -/
instance Aut.instEquivariantRestrictSubtype (M : _root_.Matroid α) :
    Equivariant (Aut M) (M.restrictSubtype M.E) where
  smul_mem_ground _ {_} _ := by simp
  smul_indep σ {_} hI := by
    rw [_root_.Matroid.restrictSubtype_indep_iff] at hI ⊢; exact (mem_aut_iff.mp σ.2 _).2 hI

/-- Homomorphism `Aut M →* Equiv.Perm α` extending ground-set automorphisms via `extendDomain`. -/
def Aut.toPermHom (M : _root_.Matroid α) [DecidablePred (· ∈ M.E)] : Aut M →* Equiv.Perm α :=
  (Equiv.Perm.extendDomainHom (Equiv.refl M.E)).comp (Aut M).subtype

@[simp] theorem Aut.toPermHom_apply_of_mem (M : _root_.Matroid α) [DecidablePred (· ∈ M.E)]
    (σ : Aut M) {e : α} (he : e ∈ M.E) : Aut.toPermHom M σ e = (σ.1 ⟨e, he⟩ : α) := by
  simpa [Aut.toPermHom] using Equiv.Perm.extendDomain_apply_subtype σ.1 (Equiv.refl M.E) he

@[simp] theorem Aut.toPermHom_apply_of_notMem (M : _root_.Matroid α) [DecidablePred (· ∈ M.E)]
    (σ : Aut M) {e : α} (he : e ∉ M.E) : Aut.toPermHom M σ e = e := by
  simpa [Aut.toPermHom] using Equiv.Perm.extendDomain_apply_not_subtype σ.1 (Equiv.refl M.E) he

/-- Acting on `α` via `Aut.toPermHom M` makes `M` equivariant under `Aut M`. -/
theorem Aut.equivariant_of_extendDomain (M : _root_.Matroid α) [DecidablePred (· ∈ M.E)] :
    let _ : MulAction (Aut M) α :=
      MulAction.compHom α (Aut.toPermHom M); Equivariant (Aut M) M := by
  let _ : MulAction (Aut M) α := MulAction.compHom α (Aut.toPermHom M)
  refine ⟨fun σ {e} he ↦ ?_, fun σ {I} hI ↦ ?_⟩
  · change Aut.toPermHom M σ e ∈ M.E
    rw [Aut.toPermHom_apply_of_mem M σ he]; exact (σ.1 ⟨e, he⟩).2
  · have hIE := hI.subset_ground
    have himg : (Aut.toPermHom M σ) '' I = (↑) '' (σ.1 '' (M.E ↓∩ I)) := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨_, ⟨⟨x, hIE hx⟩, hx, rfl⟩, (Aut.toPermHom_apply_of_mem M σ (hIE hx)).symm⟩
      · rintro ⟨_, ⟨⟨x, hxE⟩, hxI, rfl⟩, rfl⟩
        exact ⟨x, hxI, Aut.toPermHom_apply_of_mem M σ hxE⟩
    change M.Indep ((Aut.toPermHom M σ) '' I)
    rwa [himg, mem_aut_iff.mp σ.2 (M.E ↓∩ I), Subtype.image_preimage_coe,
      inter_eq_self_of_subset_right hIE]

/-- The free matroid `_root_.Matroid.freeOn Set.univ` is equivariant under `Equiv.Perm α`. -/
instance Equivariant.freeOn_univ (α : Type*) :
    Equivariant (Equiv.Perm α) (_root_.Matroid.freeOn (Set.univ : Set α)) :=
  ⟨fun _ {_} _ ↦ mem_univ _, fun _ {_} _ ↦ _root_.Matroid.freeOn_indep (subset_univ _)⟩
end PullbackAndAut
end Matroid

/-! ### 2. Coefficientwise Additive Maps on Polynomials (`polyMapAddHom`) -/

section PolyMapAddHom
variable {R S : Type*} [Semiring R] [Semiring S]

/-- Push forward polynomial coefficients along `φ : R →+ S` via `Polynomial.toFinsupp`. -/
@[expose] noncomputable def polyMapAddHom (φ : R →+ S) : Polynomial R →+ Polynomial S where
  toFun p := .ofCoeff (Finsupp.mapRange.addMonoidHom φ p.coeff)
  map_zero' := by ext n; simp
  map_add' p q := by ext n; simp

theorem polyMapAddHom_def (φ : R →+ S) (p : Polynomial R) :
    polyMapAddHom φ p = .ofCoeff (Finsupp.mapRange.addMonoidHom φ p.coeff) := rfl

@[simp, grind =] theorem coeff_polyMapAddHom (φ : R →+ S) (p : Polynomial R) (n : ℕ) :
    (polyMapAddHom φ p).coeff n = φ (p.coeff n) := by simp [polyMapAddHom]

@[simp] theorem polyMapAddHom_C (φ : R →+ S) (r : R) :
    polyMapAddHom φ (Polynomial.C r) = Polynomial.C (φ r) := by
  ext n; rw [coeff_polyMapAddHom, Polynomial.coeff_C, Polynomial.coeff_C]; split_ifs <;> simp

@[simp] theorem polyMapAddHom_monomial (φ : R →+ S) (n : ℕ) (r : R) :
    polyMapAddHom φ (Polynomial.monomial n r) = Polynomial.monomial n (φ r) := by
  ext k; simp only [coeff_polyMapAddHom, Polynomial.coeff_monomial, Finsupp.single_apply]
  split_ifs <;> simp

@[simp] theorem polyMapAddHom_X_pow_mul (φ : R →+ S) (n : ℕ) (p : Polynomial R) :
    polyMapAddHom φ (Polynomial.X ^ n * p) = Polynomial.X ^ n * polyMapAddHom φ p := by
  ext k; rw [coeff_polyMapAddHom, Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul']
  split_ifs <;> simp

@[simp] theorem polyMapAddHom_mul_X_pow (φ : R →+ S) (p : Polynomial R) (n : ℕ) :
    polyMapAddHom φ (p * Polynomial.X ^ n) = polyMapAddHom φ p * Polynomial.X ^ n := by
  rw [← Polynomial.commute_X_pow p n, ← Polynomial.commute_X_pow (polyMapAddHom φ p) n,
    polyMapAddHom_X_pow_mul]

@[simp] theorem polyMapAddHom_comp {T : Type*} [Semiring T] (ψ : S →+ T) (φ : R →+ S) :
    polyMapAddHom (ψ.comp φ) = (polyMapAddHom ψ).comp (polyMapAddHom φ) := by ext p n; simp

/-- `polyMapAddHom` commutes with any distributive scalar action preserved by `φ`. -/
theorem polyMapAddHom_smul {M : Type*} [DistribSMul M R] [DistribSMul M S] (φ : R →+ S) (c : M)
    (hc : ∀ r : R, φ (c • r) = c • φ r) (p : Polynomial R) :
    polyMapAddHom φ (c • p) = c • polyMapAddHom φ p := by
  ext n; simp [hc]

@[simp] theorem polyMapAddHom_toAddMonoidHom_smul {A : Type*} [Semiring A] [Module A R]
    [Module A S] (f : R →ₗ[A] S) (a : A) (p : Polynomial R) :
    polyMapAddHom f.toAddMonoidHom (a • p) = a • polyMapAddHom f.toAddMonoidHom p :=
  polyMapAddHom_smul f.toAddMonoidHom a (f.map_smul a) p

/-- For `φ : R →+* S`, `polyMapAddHom (φ : R →+ S)` coincides with `Polynomial.map φ`. -/
@[simp] theorem polyMapAddHom_ringHom_eq_map (φ : R →+* S) (p : Polynomial R) :
    polyMapAddHom (φ : R →+ S) p = Polynomial.map φ p := by ext n; simp
end PolyMapAddHom
@[simp] theorem polyMapAddHom_id {R : Type*} [Semiring R] :
    polyMapAddHom (AddMonoidHom.id R) = AddMonoidHom.id (Polynomial R) := by ext p n; simp

/-! ### 3. Equivariant Orbit-Induction Sums and Character-Trace Calculus -/

section ConjEquivariant
variable {W : Type*} [Group W] {ι : Type*} [MulAction W ι]

/-- Conjugation isomorphism `MulAction.stabilizer W x ≃* MulAction.stabilizer W (w • x)`. -/
@[expose] def conjStabilizerEquiv (w : W) (x : ι) :
    MulAction.stabilizer W x ≃* MulAction.stabilizer W (w • x) where
  toFun h := ⟨w * h.1 * w⁻¹, by
    rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_smul,
      MulAction.mem_stabilizer_iff.mp h.2]⟩
  invFun u := ⟨w⁻¹ * u.1 * w, by
    rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul,
      MulAction.mem_stabilizer_iff.mp u.2, inv_smul_smul]⟩
  left_inv _ := Subtype.ext (by group)
  right_inv _ := Subtype.ext (by group)
  map_mul' _ _ := Subtype.ext (by simp [mul_assoc])

@[simp, grind =] theorem coe_conjStabilizerEquiv_apply (w : W) (x : ι)
    (h : MulAction.stabilizer W x) :
    ((conjStabilizerEquiv w x h : MulAction.stabilizer W (w • x)) : W) = w * (h : W) * w⁻¹ := rfl

@[simp, grind =] theorem coe_conjStabilizerEquiv_symm_apply (w : W) (x : ι)
    (u : MulAction.stabilizer W (w • x)) :
    (((conjStabilizerEquiv w x).symm u : MulAction.stabilizer W x) : W) = w⁻¹ * (u : W) * w := rfl

/-- Virtual induction commutes with conjugation restriction along `conjStabilizerEquiv w x`. -/
theorem repRingInd_conjStabilizerEquiv {k : Type*} [Field k] (w : W) (x : ι)
    [(MulAction.stabilizer W x).FiniteIndex] [(MulAction.stabilizer W (w • x)).FiniteIndex]
    (z : repRing k (MulAction.stabilizer W (w • x))) :
    repRingInd k (MulAction.stabilizer W x) (repRingRes k (conjStabilizerEquiv w x).toMonoidHom z) =
      repRingInd k (MulAction.stabilizer W (w • x)) z := by
  have hsub : MulAut.conj w • MulAction.stabilizer W x = MulAction.stabilizer W (w • x) :=
    (MulAction.stabilizer_smul_eq_stabilizer_map_conj w x).symm
  rw [← repRingInd_conj w (MulAction.stabilizer W x), ← repRingInd_congr hsub.symm,
    ← RingHom.comp_apply, ← RingHom.comp_apply, ← repRingRes_comp, ← repRingRes_comp]
  have hid : (conjStabilizerEquiv w x).toMonoidHom.comp
      ((conjSubgroupEquiv w (MulAction.stabilizer W x) : _ →* _).comp
        (MulEquiv.subgroupCongr hsub.symm).toMonoidHom) = MonoidHom.id _ := by
    ext u; simp [coe_conjSubgroupEquiv_apply, mul_assoc]
  rw [hid, repRingRes_id, RingHom.id_apply]

/-- Conjugation-equivariance of a stabilizer-indexed family in `repRing ℂ (stabilizer W x)`. -/
@[expose] def IsConjEquivariant (f : (x : ι) → repRing ℂ (MulAction.stabilizer W x)) : Prop :=
  ∀ (w : W) (x : ι), repRingRes ℂ (conjStabilizerEquiv w x).toMonoidHom (f (w • x)) = f x

@[grind =] theorem isConjEquivariant_iff
    {f : (x : ι) → repRing ℂ (MulAction.stabilizer W x)} : IsConjEquivariant f ↔ ∀ (w : W) (x : ι),
      repRingRes ℂ (conjStabilizerEquiv w x).toMonoidHom (f (w • x)) = f x := Iff.rfl

/-- Conjugation-equivariance of a stabilizer-indexed polynomial family. -/
@[expose] def IsPolyConjEquivariant
    (f : (x : ι) → Polynomial (repRing ℂ (MulAction.stabilizer W x))) : Prop := ∀ (w : W) (x : ι),
  Polynomial.map (repRingRes ℂ (conjStabilizerEquiv w x).toMonoidHom) (f (w • x)) = f x

@[grind =] theorem isPolyConjEquivariant_iff
    {f : (x : ι) → Polynomial (repRing ℂ (MulAction.stabilizer W x))} :
    IsPolyConjEquivariant f ↔ ∀ (w : W) (x : ι),
      Polynomial.map (repRingRes ℂ (conjStabilizerEquiv w x).toMonoidHom) (f (w • x)) = f x :=
  Iff.rfl

theorem isPolyConjEquivariant_iff_coeff
    {f : (x : ι) → Polynomial (repRing ℂ (MulAction.stabilizer W x))} :
    IsPolyConjEquivariant f ↔ ∀ d : ℕ, IsConjEquivariant (fun x ↦ (f x).coeff d) := by
  simp only [isPolyConjEquivariant_iff, isConjEquivariant_iff, AddMonoidAlgebra.ext_iff,
    Finsupp.ext_iff, Polynomial.coeff_map]
  exact ⟨fun h d w x ↦ h w x d, fun h w x d ↦ h d w x⟩

/-- Constant `1` (`fun x ↦ 1`) is conjugation-equivariant. -/
theorem isConjEquivariant_one :
    IsConjEquivariant (fun x : ι ↦ (1 : repRing ℂ (MulAction.stabilizer W x))) :=
  fun _ _ ↦ map_one _

/-- Monomial weighting by a `W`-invariant degree preserves conjugation-equivariance. -/
theorem IsConjEquivariant.monomial {deg : ι → ℕ} (hdeg : ∀ (w : W) (x : ι), deg (w • x) = deg x)
    {f : (x : ι) → repRing ℂ (MulAction.stabilizer W x)} (hf : IsConjEquivariant f) :
    IsPolyConjEquivariant (fun x ↦ Polynomial.monomial (deg x) (f x)) :=
  fun w x ↦ by rw [Polynomial.map_monomial, hdeg w x, hf w x]
end ConjEquivariant

/-- On an equivariant matroid `M`, `F ↦ monomial (M.rk F) (f F)` is conjugation-equivariant. -/
theorem Matroid.isPolyConjEquivariant_monomial_rk {W : Type*} [Group W] {α : Type*}
    {M : _root_.Matroid α} [MulAction W α] [Matroid.Equivariant W M]
    {f : (F : M.Flat) → repRing ℂ (MulAction.stabilizer W F)} (hf : IsConjEquivariant f) :
    IsPolyConjEquivariant (fun F : M.Flat ↦ Polynomial.monomial (M.rk (F : Set α)) (f F)) :=
  hf.monomial Matroid.rk_smul_flat

/-- Under `IsConjEquivariant f`, `Ind_{W_x}^W (f x)` depends only on the `W`-orbit of `x`. -/
theorem IsConjEquivariant.repRingInd_eq_of_orbitRel {W : Type*} [Group W] [Finite W]
    {ι : Type*} [MulAction W ι] {f : (x : ι) → repRing ℂ (MulAction.stabilizer W x)}
    (hf : IsConjEquivariant f) {x y : ι}
    (hxy : Quotient.mk (MulAction.orbitRel W ι) x = Quotient.mk (MulAction.orbitRel W ι) y) :
    repRingInd ℂ (MulAction.stabilizer W x) (f x) =
      repRingInd ℂ (MulAction.stabilizer W y) (f y) := by
  obtain ⟨w, rfl⟩ := Quotient.exact hxy
  rw [← repRingInd_conjStabilizerEquiv w y (f (w • y)), hf w y]

/-- **Equivariant orbit-induction sum** in `repRing ℂ W` over `MulAction.orbitRel.Quotient W ι`. -/
noncomputable def orbitIndSum (W : Type*) [Group W] [Fintype W] {ι : Type*} [Fintype ι]
    [MulAction W ι] (f : (x : ι) → repRing ℂ (MulAction.stabilizer W x)) : repRing ℂ W :=
  let _ : Fintype (MulAction.orbitRel.Quotient W ι) := Fintype.ofFinite _
  ∑ q : MulAction.orbitRel.Quotient W ι, repRingInd ℂ (MulAction.stabilizer W q.out) (f q.out)

theorem orbitIndSum_def (W : Type*) [Group W] [Fintype W] {ι : Type*} [Fintype ι] [MulAction W ι]
    [Fintype (MulAction.orbitRel.Quotient W ι)]
    (f : (x : ι) → repRing ℂ (MulAction.stabilizer W x)) : orbitIndSum W f =
      ∑ q : MulAction.orbitRel.Quotient W ι,
        repRingInd ℂ (MulAction.stabilizer W q.out) (f q.out) := by
  change (let i := Fintype.ofFinite (MulAction.orbitRel.Quotient W ι)
    @Finset.sum _ _ _ (@Finset.univ _ i) _) = _; congr!

/-- **Polynomial equivariant orbit-induction sum** in `Polynomial (repRing ℂ W)`. -/
noncomputable def polyOrbitIndSum (W : Type*) [Group W] [Fintype W] {ι : Type*} [Fintype ι]
    [MulAction W ι] (f : (x : ι) → Polynomial (repRing ℂ (MulAction.stabilizer W x))) :
    Polynomial (repRing ℂ W) :=
  let _ : Fintype (MulAction.orbitRel.Quotient W ι) := Fintype.ofFinite _
  ∑ q : MulAction.orbitRel.Quotient W ι,
    polyMapAddHom (repRingInd ℂ (MulAction.stabilizer W q.out)) (f q.out)

theorem polyOrbitIndSum_def (W : Type*) [Group W] [Fintype W] {ι : Type*} [Fintype ι]
    [MulAction W ι] [Fintype (MulAction.orbitRel.Quotient W ι)]
    (f : (x : ι) → Polynomial (repRing ℂ (MulAction.stabilizer W x))) :
    polyOrbitIndSum W f = ∑ q : MulAction.orbitRel.Quotient W ι,
      polyMapAddHom (repRingInd ℂ (MulAction.stabilizer W q.out)) (f q.out) := by
  change (let i := Fintype.ofFinite (MulAction.orbitRel.Quotient W ι)
    @Finset.sum _ _ _ (@Finset.univ _ i) _) = _; congr!

section FiniteOrbitSum
variable {W : Type*} [Group W] [Fintype W] {ι : Type*} [Fintype ι] [MulAction W ι]

@[simp, grind =] theorem coeff_polyOrbitIndSum
    (f : (x : ι) → Polynomial (repRing ℂ (MulAction.stabilizer W x))) (d : ℕ) :
    (polyOrbitIndSum W f).coeff d = orbitIndSum W (fun x ↦ (f x).coeff d) := by
  classical
  rw [polyOrbitIndSum_def, orbitIndSum_def, Polynomial.finsetSum_coeff]
  simp only [coeff_polyMapAddHom]

@[simp] theorem orbitIndSum_zero :
    orbitIndSum W (fun x : ι ↦ (0 : repRing ℂ (MulAction.stabilizer W x))) = 0 := by
  classical
  rw [orbitIndSum_def]; simp

theorem orbitIndSum_add (f g : (x : ι) → repRing ℂ (MulAction.stabilizer W x)) :
    orbitIndSum W (fun x ↦ f x + g x) = orbitIndSum W f + orbitIndSum W g := by
  classical
  rw [orbitIndSum_def, orbitIndSum_def, orbitIndSum_def, ← Finset.sum_add_distrib]
  simp only [map_add]

/-- **Independence of orbit representatives for `orbitIndSum`**. -/
theorem orbitIndSum_eq_sum_reps {f : (x : ι) → repRing ℂ (MulAction.stabilizer W x)}
    (hf : IsConjEquivariant f) (s : Finset ι)
    (hs : ∀ q : MulAction.orbitRel.Quotient W ι,
      ∃! x, x ∈ s ∧ Quotient.mk (MulAction.orbitRel W ι) x = q) :
    orbitIndSum W f = ∑ x ∈ s, repRingInd ℂ (MulAction.stabilizer W x) (f x) := by
  classical
  rw [orbitIndSum_def]
  refine Finset.sum_bij (fun q _ ↦ (hs q).choose) (fun q _ ↦ (hs q).choose_spec.1.1) ?_ ?_ ?_
  · intro q₁ _ q₂ _ hEq
    exact (hs q₁).choose_spec.1.2.symm.trans
      ((congrArg (Quotient.mk (MulAction.orbitRel W ι)) hEq).trans (hs q₂).choose_spec.1.2)
  · intro x hx
    let q : MulAction.orbitRel.Quotient W ι := Quotient.mk (MulAction.orbitRel W ι) x
    exact ⟨q, Finset.mem_univ q, ((hs q).choose_spec.2 x ⟨hx, rfl⟩).symm⟩
  · exact fun q _ ↦ hf.repRingInd_eq_of_orbitRel
      ((Quotient.out_eq' q).trans (hs q).choose_spec.1.2.symm)

/-- **Independence of orbit representatives for `polyOrbitIndSum`**. -/
theorem polyOrbitIndSum_eq_sum_reps
    {f : (x : ι) → Polynomial (repRing ℂ (MulAction.stabilizer W x))}
    (hf : IsPolyConjEquivariant f) (s : Finset ι)
    (hs : ∀ q : MulAction.orbitRel.Quotient W ι,
      ∃! x, x ∈ s ∧ Quotient.mk (MulAction.orbitRel W ι) x = q) :
    polyOrbitIndSum W f =
      ∑ x ∈ s, polyMapAddHom (repRingInd ℂ (MulAction.stabilizer W x)) (f x) := by
  ext d; rw [coeff_polyOrbitIndSum, Polynomial.finsetSum_coeff,
    orbitIndSum_eq_sum_reps (isPolyConjEquivariant_iff_coeff.mp hf d) s hs]
  simp only [coeff_polyMapAddHom]

/-- Conditional-sum form of the **character-trace fixed-point formula** for `orbitIndSum`. -/
theorem repRingCharacter_orbitIndSum_ite [DecidableEq ι]
    {f : (x : ι) → repRing ℂ (MulAction.stabilizer W x)} (hf : IsConjEquivariant f) (w : W) :
    repRingCharacter ℂ W (orbitIndSum W f) w =
      ∑ x : ι, if hw : w • x = x then
        repRingCharacter ℂ (MulAction.stabilizer W x) (f x)
          ⟨w, MulAction.mem_stabilizer_iff.mpr hw⟩ else 0 := by
  classical
  rw [orbitIndSum_def, map_sum, Finset.sum_apply, ← Finset.sum_fiberwise_of_maps_to
    (g := fun x : ι ↦ Quotient.mk (MulAction.orbitRel W ι) x) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [repRingCharacter_repRingInd, Subgroup.indClassFun_apply]
  let _ : Fintype (W ⧸ MulAction.stabilizer W q.out) := Fintype.ofFinite _
  refine (by congr! : _ = ∑ t : W ⧸ MulAction.stabilizer W q.out, _).trans
    (Finset.sum_bij (fun t _ ↦ t.out • q.out) ?_ ?_ ?_ ?_)
  · exact fun t _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Quotient.sound (s := MulAction.orbitRel W ι) ⟨t.out, rfl⟩).trans (Quotient.out_eq' q)⟩
  · intro t₁ _ t₂ _ hEq
    have hmk : (t₁.out : W ⧸ MulAction.stabilizer W q.out) = t₂.out := QuotientGroup.eq.mpr
      (by rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, hEq])
    rwa [QuotientGroup.out_eq', QuotientGroup.out_eq'] at hmk
  · intro x hx
    obtain ⟨g, rfl⟩ :=
      Quotient.exact ((Finset.mem_filter.mp hx).2.trans (Quotient.out_eq' q).symm)
    let t : W ⧸ MulAction.stabilizer W q.out := g
    have ht : t.out⁻¹ * g ∈ MulAction.stabilizer W q.out :=
      QuotientGroup.eq.mp (QuotientGroup.out_eq' t)
    exact ⟨t, Finset.mem_univ t, by
      calc t.out • q.out = t.out • ((t.out⁻¹ * g) • q.out) := by
            rw [MulAction.mem_stabilizer_iff.mp ht]
        _ = g • q.out := by rw [← mul_smul, mul_inv_cancel_left]⟩
  · intro t _
    have hiff : t.out⁻¹ * w * t.out ∈ MulAction.stabilizer W q.out ↔
        w • (t.out • q.out) = t.out • q.out := by
      rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_eq_iff]
    by_cases hm : t.out⁻¹ * w * t.out ∈ MulAction.stabilizer W q.out
    · rw [dite_eq_left hm, dite_eq_left (hiff.mp hm), ← hf t.out q.out,
        repRingCharacter_repRingRes_apply]
      exact congrArg (repRingCharacter ℂ _ (f (t.out • q.out)))
        (Subtype.ext (by simp [mul_assoc]))
    · rw [dite_eq_right hm, dite_eq_right (mt hiff.mpr hm)]

/-- **Character-trace fixed-point formula for `orbitIndSum`**. -/
theorem repRingCharacter_orbitIndSum [DecidableEq ι]
    {f : (x : ι) → repRing ℂ (MulAction.stabilizer W x)} (hf : IsConjEquivariant f) (w : W) :
    repRingCharacter ℂ W (orbitIndSum W f) w =
      ∑ x ∈ (Finset.univ.filter (fun x : ι ↦ w • x = x)).attach,
        repRingCharacter ℂ (MulAction.stabilizer W x.1) (f x.1)
          ⟨w, MulAction.mem_stabilizer_iff.mpr (Finset.mem_filter.mp x.2).2⟩ := by
  rw [repRingCharacter_orbitIndSum_ite hf w, ← Finset.sum_filter_of_ne fun x _ hne ↦ by
    by_cases hw : w • x = x
    · exact hw
    · exact absurd (dite_eq_right hw) hne, ← Finset.sum_attach]
  exact Finset.sum_congr rfl fun x _ ↦ dite_eq_left (Finset.mem_filter.mp x.2).2

/-- **Polynomial character-trace fixed-point formula** for `polyOrbitIndSum`. -/
theorem repRingCharacter_coeff_polyOrbitIndSum [DecidableEq ι]
    {f : (x : ι) → Polynomial (repRing ℂ (MulAction.stabilizer W x))}
    (hf : IsPolyConjEquivariant f) (d : ℕ) (w : W) :
    repRingCharacter ℂ W ((polyOrbitIndSum W f).coeff d) w =
      ∑ x ∈ (Finset.univ.filter (fun x : ι ↦ w • x = x)).attach,
        repRingCharacter ℂ (MulAction.stabilizer W x.1) ((f x.1).coeff d)
          ⟨w, MulAction.mem_stabilizer_iff.mpr (Finset.mem_filter.mp x.2).2⟩ := by
  rw [coeff_polyOrbitIndSum]
  exact repRingCharacter_orbitIndSum (isPolyConjEquivariant_iff_coeff.mp hf d) w

/-- **Degree-vanishing bound for `polyOrbitIndSum`**. -/
theorem coeff_polyOrbitIndSum_eq_zero_of_lt
    (f : (x : ι) → Polynomial (repRing ℂ (MulAction.stabilizer W x))) {N : ℕ}
    (hN : ∀ (x : ι) (d : ℕ), N < d → (f x).coeff d = 0) {d : ℕ} (hd : N < d) :
    (polyOrbitIndSum W f).coeff d = 0 := by
  rw [coeff_polyOrbitIndSum, show (fun x : ι ↦ (f x).coeff d) = fun _ ↦ 0 from
    funext fun x ↦ hN x d hd, orbitIndSum_zero]

/-- `natDegree` bound for `polyOrbitIndSum`. -/
theorem natDegree_polyOrbitIndSum_le
    (f : (x : ι) → Polynomial (repRing ℂ (MulAction.stabilizer W x))) {N : ℕ}
    (hN : ∀ x : ι, (f x).natDegree ≤ N) : (polyOrbitIndSum W f).natDegree ≤ N :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun _ hd ↦ coeff_polyOrbitIndSum_eq_zero_of_lt f
    (fun x _ hd' ↦ Polynomial.coeff_eq_zero_of_natDegree_lt ((hN x).trans_lt hd')) hd
end FiniteOrbitSum

/-! #### Consequences of the Character-Trace Formula -/

section Consequences
variable {W : Type*} [Group W]

private lemma repRingRes_stabilizer_congr {ι : Type*} [MulAction W ι] {y₁ y₂ : ι} (hy : y₁ = y₂)
    (f : (y : ι) → repRing ℂ (MulAction.stabilizer W y)) :
    f y₁ = repRingRes ℂ
      (MulEquiv.subgroupCongr (congrArg (MulAction.stabilizer W) hy)).toMonoidHom (f y₂) := by
  subst hy
  have hid : (MulEquiv.subgroupCongr (rfl : MulAction.stabilizer W y₁ = _)).toMonoidHom =
      MonoidHom.id _ := MonoidHom.ext fun _ ↦ rfl
  rw [hid, repRingRes_id, RingHom.id_apply]

private lemma isConjEquivariant_pullbackInj {ι₁ ι₂ : Type*} [MulAction W ι₁] [MulAction W ι₂]
    (g : ι₁ → ι₂) (hg : ∀ (w : W) (x : ι₁), g (w • x) = w • g x)
    (hstab : ∀ x : ι₁, MulAction.stabilizer W x = MulAction.stabilizer W (g x))
    {f : (y : ι₂) → repRing ℂ (MulAction.stabilizer W y)} (hf : IsConjEquivariant f) :
    IsConjEquivariant (fun x ↦
      repRingRes ℂ (MulEquiv.subgroupCongr (hstab x)).toMonoidHom (f (g x))) := by
  intro w x; dsimp only
  rw [← RingHom.comp_apply, ← repRingRes_comp, repRingRes_stabilizer_congr (hg w x) f,
    ← RingHom.comp_apply, ← repRingRes_comp, ← hf w (g x), ← RingHom.comp_apply, ← repRingRes_comp]
  congr 2

private lemma sum_char_pullbackInj {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [DecidableEq ι₂]
    [MulAction W ι₁] [MulAction W ι₂] (g : ι₁ → ι₂) (hinj : Function.Injective g)
    (hg : ∀ (w : W) (x : ι₁), g (w • x) = w • g x)
    (hstab : ∀ x : ι₁, MulAction.stabilizer W x = MulAction.stabilizer W (g x))
    (f : (y : ι₂) → repRing ℂ (MulAction.stabilizer W y)) (w : W) :
    (∑ x : ι₁, if hw : w • x = x then
        repRingCharacter ℂ (MulAction.stabilizer W x)
          (repRingRes ℂ (MulEquiv.subgroupCongr (hstab x)).toMonoidHom (f (g x)))
          ⟨w, MulAction.mem_stabilizer_iff.mpr hw⟩ else 0) =
      ∑ y ∈ Finset.univ.image g, if hw : w • y = y then
        repRingCharacter ℂ (MulAction.stabilizer W y) (f y)
          ⟨w, MulAction.mem_stabilizer_iff.mpr hw⟩ else 0 := by
  rw [Finset.sum_image fun _ _ _ _ h ↦ hinj h]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hiff : w • x = x ↔ w • g x = g x := by rw [← hg w x, hinj.eq_iff]
  by_cases hw : w • x = x
  · rw [dite_eq_left hw, dite_eq_left (hiff.mp hw), repRingCharacter_repRingRes_apply]; rfl
  · rw [dite_eq_right hw, dite_eq_right (mt hiff.mpr hw)]

section SubAction
variable {ι : Type*} [MulAction W ι]

/-- `SubMulAction` carved out by a `W`-invariant predicate `p : ι → Prop`. -/
@[expose] def invariantSubMulAction (p : ι → Prop) (hp : ∀ (w : W) (x : ι), p (w • x) ↔ p x) :
    SubMulAction W ι := ⟨{x : ι | p x}, fun w {_} hx ↦ (hp w _).mpr hx⟩

@[simp, grind =] theorem mem_invariantSubMulAction_iff {p : ι → Prop}
    {hp : ∀ (w : W) (x : ι), p (w • x) ↔ p x} {x : ι} :
    x ∈ invariantSubMulAction p hp ↔ p x := Iff.rfl

/-- Decidable membership instance for `invariantSubMulAction p hp`. -/
instance instDecidablePredMemInvariantSubMulAction (p : ι → Prop) [DecidablePred p]
    (hp : ∀ (w : W) (x : ι), p (w • x) ↔ p x) :
    DecidablePred (· ∈ invariantSubMulAction p hp) := ‹DecidablePred p›

/-- Restriction of a stabilizer-indexed family `f` to `S : SubMulAction W ι`. -/
@[expose] noncomputable def restrictSubMulAction (S : SubMulAction W ι)
    (f : (x : ι) → repRing ℂ (MulAction.stabilizer W x)) (x : S) :
    repRing ℂ (MulAction.stabilizer W x) :=
  repRingRes ℂ (MulEquiv.subgroupCongr
    (by ext w; simp [MulAction.mem_stabilizer_iff, Subtype.ext_iff])).toMonoidHom (f x.1)

/-- Polynomial version of `restrictSubMulAction`. -/
@[expose] noncomputable def polyRestrictSubMulAction (S : SubMulAction W ι)
    (f : (x : ι) → Polynomial (repRing ℂ (MulAction.stabilizer W x))) (x : S) :
    Polynomial (repRing ℂ (MulAction.stabilizer W x)) :=
  Polynomial.map (repRingRes ℂ (MulEquiv.subgroupCongr
    (by ext w; simp [MulAction.mem_stabilizer_iff, Subtype.ext_iff])).toMonoidHom) (f x.1)

@[simp] theorem coeff_polyRestrictSubMulAction (S : SubMulAction W ι)
    (f : (x : ι) → Polynomial (repRing ℂ (MulAction.stabilizer W x))) (x : S) (d : ℕ) :
    (polyRestrictSubMulAction S f x).coeff d =
      restrictSubMulAction S (fun y ↦ (f y).coeff d) x := Polynomial.coeff_map _ _

theorem IsConjEquivariant.restrictSubMulAction (S : SubMulAction W ι)
    {f : (x : ι) → repRing ℂ (MulAction.stabilizer W x)} (hf : IsConjEquivariant f) :
    IsConjEquivariant (PaperLib.restrictSubMulAction S f) :=
  isConjEquivariant_pullbackInj Subtype.val (fun _ _ ↦ rfl) _ hf

theorem IsPolyConjEquivariant.polyRestrictSubMulAction (S : SubMulAction W ι)
    {f : (x : ι) → Polynomial (repRing ℂ (MulAction.stabilizer W x))}
    (hf : IsPolyConjEquivariant f) :
    IsPolyConjEquivariant (PaperLib.polyRestrictSubMulAction S f) :=
  isPolyConjEquivariant_iff_coeff.mpr fun d ↦ by
    simp only [coeff_polyRestrictSubMulAction]
    exact (isPolyConjEquivariant_iff_coeff.mp hf d).restrictSubMulAction S
end SubAction

section EquivPullback
variable {ι₁ ι₂ : Type*} [MulAction W ι₁] [MulAction W ι₂]

/-- Pullback of a stabilizer-indexed family along a `W`-equivariant bijection `e : ι₁ ≃ ι₂`. -/
@[expose] noncomputable def pullbackEquiv (e : ι₁ ≃ ι₂)
    (he : ∀ (w : W) (x : ι₁), e (w • x) = w • e x)
    (f : (y : ι₂) → repRing ℂ (MulAction.stabilizer W y)) (x : ι₁) :
    repRing ℂ (MulAction.stabilizer W x) :=
  repRingRes ℂ (MulEquiv.subgroupCongr (by
    ext w; rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff, ← he w x,
      e.apply_eq_iff_eq])).toMonoidHom (f (e x))

/-- Polynomial pullback of a stabilizer-indexed family along a `W`-equivariant bijection. -/
@[expose] noncomputable def polyPullbackEquiv (e : ι₁ ≃ ι₂)
    (he : ∀ (w : W) (x : ι₁), e (w • x) = w • e x)
    (f : (y : ι₂) → Polynomial (repRing ℂ (MulAction.stabilizer W y))) (x : ι₁) :
    Polynomial (repRing ℂ (MulAction.stabilizer W x)) :=
  Polynomial.map (repRingRes ℂ (MulEquiv.subgroupCongr (by
    ext w; rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff, ← he w x,
      e.apply_eq_iff_eq])).toMonoidHom) (f (e x))

@[simp] theorem coeff_polyPullbackEquiv (e : ι₁ ≃ ι₂) (he : ∀ (w : W) (x : ι₁), e (w • x) = w • e x)
    (f : (y : ι₂) → Polynomial (repRing ℂ (MulAction.stabilizer W y))) (x : ι₁) (d : ℕ) :
    (polyPullbackEquiv e he f x).coeff d =
      pullbackEquiv e he (fun y ↦ (f y).coeff d) x := Polynomial.coeff_map _ _

theorem IsConjEquivariant.pullbackEquiv (e : ι₁ ≃ ι₂) (he : ∀ (w : W) (x : ι₁), e (w • x) = w • e x)
    {f : (y : ι₂) → repRing ℂ (MulAction.stabilizer W y)} (hf : IsConjEquivariant f) :
    IsConjEquivariant (PaperLib.pullbackEquiv e he f) :=
  isConjEquivariant_pullbackInj e he _ hf

theorem IsPolyConjEquivariant.polyPullbackEquiv (e : ι₁ ≃ ι₂)
    (he : ∀ (w : W) (x : ι₁), e (w • x) = w • e x)
    {f : (y : ι₂) → Polynomial (repRing ℂ (MulAction.stabilizer W y))}
    (hf : IsPolyConjEquivariant f) : IsPolyConjEquivariant (PaperLib.polyPullbackEquiv e he f) :=
  isPolyConjEquivariant_iff_coeff.mpr fun d ↦ by
    simp only [coeff_polyPullbackEquiv]
    exact (isPolyConjEquivariant_iff_coeff.mp hf d).pullbackEquiv e he
end EquivPullback

private theorem repRingInd_mul_repRingRes_complex [Finite W] (H : Subgroup W) (x : repRing ℂ H)
    (y : repRing ℂ W) : repRingInd ℂ H (x * repRingRes ℂ H.subtype y) = repRingInd ℂ H x * y := by
  apply repRingCharacter_injective; conv_rhs => rw [map_mul]
  rw [repRingCharacter_repRingInd, repRingCharacter_repRingInd, map_mul,
    repRingCharacter_repRingRes, mul_comm (repRingCharacter ℂ H x)]
  change Subgroup.indClassFun H ((fun s : H ↦ repRingCharacter ℂ W y s) *
      repRingCharacter ℂ H x) = Subgroup.indClassFun H (repRingCharacter ℂ H x) * _
  rw [Subgroup.indClassFun_comp_subtype_mul H (repRingCharacter_mem_classFunction y), mul_comm]

section FiniteConsequences
variable [Fintype W]
/-- **Splitting `orbitIndSum` along a `W`-invariant predicate `p : ι → Prop`**. -/
theorem orbitIndSum_split_invariant {ι : Type*} [Fintype ι] [MulAction W ι] {p : ι → Prop}
    [DecidablePred p] (hp : ∀ (w : W) (x : ι), p (w • x) ↔ p x)
    {f : (x : ι) → repRing ℂ (MulAction.stabilizer W x)} (hf : IsConjEquivariant f) :
    have hnot : ∀ (w : W) (x : ι), ¬ p (w • x) ↔ ¬ p x := fun w x ↦ not_congr (hp w x)
    orbitIndSum W f = orbitIndSum W (restrictSubMulAction (invariantSubMulAction p hp) f) +
      orbitIndSum W (restrictSubMulAction (invariantSubMulAction (fun x ↦ ¬ p x) hnot) f) := by
  classical
  intro hnot; apply repRingCharacter_injective; ext w
  have himg (q : ι → Prop) [DecidablePred q] (hq : ∀ (g : W) (x : ι), q (g • x) ↔ q x) :
      (Finset.univ : Finset (invariantSubMulAction q hq)).image Subtype.val =
        Finset.univ.filter q := by ext x; simp
  rw [map_add, Pi.add_apply, repRingCharacter_orbitIndSum_ite hf w,
    repRingCharacter_orbitIndSum_ite (hf.restrictSubMulAction _) w,
    repRingCharacter_orbitIndSum_ite (hf.restrictSubMulAction _) w]
  dsimp only [restrictSubMulAction]
  rw [sum_char_pullbackInj Subtype.val Subtype.val_injective (fun _ _ ↦ rfl) _ f w, himg p hp,
    sum_char_pullbackInj Subtype.val Subtype.val_injective (fun _ _ ↦ rfl) _ f w, himg _ hnot,
    Finset.sum_filter_add_sum_filter_not]

/-- **Splitting `polyOrbitIndSum` along a `W`-invariant predicate `p : ι → Prop`**. -/
theorem polyOrbitIndSum_split_invariant {ι : Type*} [Fintype ι] [MulAction W ι] {p : ι → Prop}
    [DecidablePred p] (hp : ∀ (w : W) (x : ι), p (w • x) ↔ p x)
    {f : (x : ι) → Polynomial (repRing ℂ (MulAction.stabilizer W x))}
    (hf : IsPolyConjEquivariant f) :
    have hnot : ∀ (w : W) (x : ι), ¬ p (w • x) ↔ ¬ p x := fun w x ↦ not_congr (hp w x)
    polyOrbitIndSum W f =
      polyOrbitIndSum W (polyRestrictSubMulAction (invariantSubMulAction p hp) f) +
        polyOrbitIndSum W
          (polyRestrictSubMulAction (invariantSubMulAction (fun x ↦ ¬ p x) hnot) f) := by
  intro hnot; ext d
  rw [Polynomial.coeff_add, coeff_polyOrbitIndSum, coeff_polyOrbitIndSum, coeff_polyOrbitIndSum,
    orbitIndSum_split_invariant hp (isPolyConjEquivariant_iff_coeff.mp hf d)]
  simp only [coeff_polyRestrictSubMulAction]

/-- **Equivariant bijection invariance of `orbitIndSum`**. -/
theorem orbitIndSum_pullbackEquiv {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [MulAction W ι₁]
    [MulAction W ι₂] (e : ι₁ ≃ ι₂) (he : ∀ (w : W) (x : ι₁), e (w • x) = w • e x)
    {f : (y : ι₂) → repRing ℂ (MulAction.stabilizer W y)} (hf : IsConjEquivariant f) :
    orbitIndSum W (pullbackEquiv e he f) = orbitIndSum W f := by
  classical
  apply repRingCharacter_injective; ext w
  rw [repRingCharacter_orbitIndSum_ite (hf.pullbackEquiv e he) w,
    repRingCharacter_orbitIndSum_ite hf w]
  dsimp only [pullbackEquiv]
  rw [sum_char_pullbackInj e e.injective he _ f w, show Finset.univ.image e = Finset.univ by
    ext y; simp]

/-- **Equivariant bijection invariance of `polyOrbitIndSum`**. -/
theorem polyOrbitIndSum_pullbackEquiv {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [MulAction W ι₁]
    [MulAction W ι₂] (e : ι₁ ≃ ι₂) (he : ∀ (w : W) (x : ι₁), e (w • x) = w • e x)
    {f : (y : ι₂) → Polynomial (repRing ℂ (MulAction.stabilizer W y))}
    (hf : IsPolyConjEquivariant f) :
    polyOrbitIndSum W (polyPullbackEquiv e he f) = polyOrbitIndSum W f := by
  ext d; rw [coeff_polyOrbitIndSum, coeff_polyOrbitIndSum,
    ← orbitIndSum_pullbackEquiv e he (isPolyConjEquivariant_iff_coeff.mp hf d)]
  simp only [coeff_polyPullbackEquiv]

/-- **Projection formula for `orbitIndSum`**. -/
theorem orbitIndSum_mul_repRingRes {ι : Type*} [Fintype ι] [MulAction W ι]
    (f : (x : ι) → repRing ℂ (MulAction.stabilizer W x)) (y : repRing ℂ W) :
    orbitIndSum W (fun x ↦ f x * repRingRes ℂ (MulAction.stabilizer W x).subtype y) =
      orbitIndSum W f * y := by
  classical
  rw [orbitIndSum_def, orbitIndSum_def, Finset.sum_mul]
  exact Finset.sum_congr rfl fun q _ ↦
    repRingInd_mul_repRingRes_complex (MulAction.stabilizer W q.out) (f q.out) y

/-- **Polynomial projection formula for `polyOrbitIndSum`**. -/
theorem polyOrbitIndSum_mul_map_repRingRes {ι : Type*} [Fintype ι] [MulAction W ι]
    (f : (x : ι) → Polynomial (repRing ℂ (MulAction.stabilizer W x)))
    (g : Polynomial (repRing ℂ W)) :
    polyOrbitIndSum W
        (fun x ↦ f x * Polynomial.map (repRingRes ℂ (MulAction.stabilizer W x).subtype) g) =
      polyOrbitIndSum W f * g := by
  classical
  ext d; rw [coeff_polyOrbitIndSum, Polynomial.coeff_mul, orbitIndSum_def]
  simp only [Polynomial.coeff_mul, Polynomial.coeff_map, map_sum, repRingInd_mul_repRingRes_complex]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Finset.sum_mul, ← orbitIndSum_def W (fun x ↦ (f x).coeff p.1), ← coeff_polyOrbitIndSum]
end FiniteConsequences
end Consequences

/-! ### 4. Concrete Equivariant & Non-Equivariant Witnesses on `Fin 2` -/
section Witnesses
namespace Matroid
private lemma perm_finTwo_eq_one_or_swap (σ : Equiv.Perm (Fin 2)) :
    σ = 1 ∨ σ = Equiv.swap 0 1 := by revert σ; decide

/-- Identification of subsets `Set α` with flats of `_root_.Matroid.freeOn Set.univ`. -/
def freeOnUnivFlatEquiv (α : Type*) : Set α ≃ (_root_.Matroid.freeOn (Set.univ : Set α)).Flat where
  toFun X := ⟨X, by
    rw [_root_.Matroid.isFlat_iff_closure_eq, _root_.Matroid.freeOn_closure_eq, inter_univ]⟩
  invFun F := F.1
  left_inv _ := rfl
  right_inv _ := rfl

/-- Explicit `orbitIndSum` on `Fin 2` under `Equiv.Perm (Fin 2)`: `Ind_⊥^{S₂}(1)`. -/
theorem orbitIndSum_finTwo_one :
    orbitIndSum (Equiv.Perm (Fin 2)) (fun _ : Fin 2 ↦ 1) =
      repRingInd ℂ (⊥ : Subgroup (Equiv.Perm (Fin 2))) 1 := by
  apply repRingCharacter_injective; ext σ
  rw [repRingCharacter_orbitIndSum_ite isConjEquivariant_one σ, repRingCharacter_repRingInd,
    Subgroup.indClassFun_bot]; simp only [map_one, Pi.one_apply]
  have hcard : Fintype.card (Equiv.Perm (Fin 2)) = 2 := by
    rw [Fintype.card_perm, Fintype.card_fin]; rfl
  rcases perm_finTwo_eq_one_or_swap σ with rfl | rfl
  · simp [Nat.card_eq_fintype_card, hcard]
  · rw [ite_eq_right (by decide)]
    exact Finset.sum_eq_zero fun x _ ↦ dite_eq_right (by fin_cases x <;> decide)

/-- Explicit `orbitIndSum` on `(_root_.Matroid.freeOn Set.univ).Flat` on `Fin 2`:
`2 + Ind_⊥^{S₂}(1)`. -/
theorem orbitIndSum_freeOn_finTwo_flat_one :
    let _ : Fintype (_root_.Matroid.freeOn (Set.univ : Set (Fin 2))).Flat :=
      Fintype.ofEquiv (Set (Fin 2)) (freeOnUnivFlatEquiv (Fin 2))
    orbitIndSum (Equiv.Perm (Fin 2))
      (fun _ : (_root_.Matroid.freeOn (Set.univ : Set (Fin 2))).Flat ↦ 1) =
      2 + repRingInd ℂ (⊥ : Subgroup (Equiv.Perm (Fin 2))) 1 := by
  classical
  intro instF; apply repRingCharacter_injective; ext σ
  let eFin : Finset (Fin 2) ≃ (_root_.Matroid.freeOn (Set.univ : Set (Fin 2))).Flat :=
    { toFun := fun s ↦ freeOnUnivFlatEquiv (Fin 2) s
      invFun := fun F ↦ F.1.toFinset
      left_inv := fun s ↦ Finset.ext fun x ↦ Set.mem_toFinset.trans Finset.mem_coe
      right_inv := fun F ↦ SetLike.coe_injective (Set.coe_toFinset F.1) }
  rw [repRingCharacter_orbitIndSum_ite isConjEquivariant_one σ, map_add, map_ofNat, Pi.add_apply,
    Pi.ofNat_apply, repRingCharacter_repRingInd, Subgroup.indClassFun_bot]
  simp only [map_one, Pi.one_apply, dite_eq_ite]; rw [← eFin.sum_comp]
  have hcard : Fintype.card (Equiv.Perm (Fin 2)) = 2 := by
    rw [Fintype.card_perm, Fintype.card_fin]; rfl
  rcases perm_finTwo_eq_one_or_swap σ with rfl | rfl
  · simp [Nat.card_eq_fintype_card, hcard]; norm_num
  · rw [ite_eq_right (by decide), add_zero]
    have hfix (s : Finset (Fin 2)) :
        Equiv.swap (0 : Fin 2) 1 • eFin s = eFin s ↔ s.map (Equiv.swap 0 1).toEmbedding = s := by
      rw [← SetLike.coe_set_eq, coe_smul_flat, ← Finset.coe_inj, Finset.coe_map]; rfl
    simp_rw [hfix]
    have h2 : (∑ s : Finset (Fin 2),
        if s.map (Equiv.swap (0 : Fin 2) 1).toEmbedding = s then 1 else 0) = 2 := by decide
    exact (by push_cast; rfl : _ = ((∑ s : Finset (Fin 2),
      if s.map (Equiv.swap (0 : Fin 2) 1).toEmbedding = s then 1 else 0 : ℕ) : ℂ)).trans
      (by rw [h2]; norm_num)

/-- **Non-equivariant matroid witness**: `uniqueBaseOn {0} Set.univ` on `Fin 2` is not
`Equiv.Perm (Fin 2)`-equivariant. -/
theorem not_equivariant_uniqueBaseOn_finTwo :
    ¬ Equivariant (Equiv.Perm (Fin 2)) (_root_.Matroid.uniqueBaseOn {(0 : Fin 2)} Set.univ) := by
  intro hEq
  have hind0 : (_root_.Matroid.uniqueBaseOn {(0 : Fin 2)} Set.univ).Indep {(0 : Fin 2)} := by
    rw [_root_.Matroid.uniqueBaseOn_indep_iff']; simp
  have hind1 := @Equivariant.smul_indep _ _ _ _ _ hEq (Equiv.swap (0 : Fin 2) 1) {(0 : Fin 2)} hind0
  rw [Set.smul_set_singleton, Equiv.Perm.smul_def, Equiv.swap_apply_left,
    _root_.Matroid.uniqueBaseOn_indep_iff'] at hind1
  exact absurd (mem_singleton_iff.mp (hind1 (mem_singleton 1)).1) (by decide)
end Matroid
/-- **Non-equivariant family witness**: `0 ↦ 1, 1 ↦ 0` on `Fin 2` is not conjugation-equivariant. -/
theorem not_isConjEquivariant_indicator_finTwo :
    ¬ IsConjEquivariant (W := Equiv.Perm (Fin 2)) (fun x : Fin 2 ↦ if x = 0 then 1 else 0) := by
  intro hf; have h := hf (Equiv.swap 0 1) 0
  change repRingRes ℂ (conjStabilizerEquiv (Equiv.swap (0 : Fin 2) 1) 0).toMonoidHom
    (if Equiv.swap (0 : Fin 2) 1 0 = 0 then 1 else 0) = (if (0 : Fin 2) = 0 then 1 else 0) at h
  rw [Equiv.swap_apply_left, ite_eq_right (by decide), ite_eq_left rfl, map_zero] at h
  have hchar := congrArg (fun z ↦ repRingCharacter ℂ _ z 1) h; simp at hchar
end Witnesses

end PaperLib
