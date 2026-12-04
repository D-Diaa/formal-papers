module

public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.SurfaceTopology.Annulus
public import PaperLib.Topology.SurfaceMappingClass.Defs
public import Mathlib.Combinatorics.SimpleGraph.Clique

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Topology.Circle.AddCircle
import TauCeti.Topology.Homotopy.AmbientIsotopyConj

/-!
# Proper Embedded Arcs, Essential Arc Classes, Arc Graphs, and Ideal Triangulations

Combinatorial and topological proper-arc infrastructure for bordered and punctured surfaces, proved
under standard Lean axioms:

- **Proper and essential arcs** (`TopologicalSpace.IsProperArc`,
  `TopologicalSpace.IsBoundaryParallelArc`, `TopologicalSpace.IsEssentialProperArc`,
  `TopologicalSpace.IsEssentialProperArcSet`), with homeomorphism transport and invariance.
- **Essential arc classes and relative mapping class action**
  (`TopologicalSpace.IsRelAmbientlyIsotopicSet`, `TopologicalSpace.essentialArcSetoid`,
  `TopologicalSpace.EssentialArcClass`, `TopologicalSpace.EssentialArcClass.congr`,
  `TopologicalSpace.EssentialArcClass.instMulActionRelMappingClassGroup`).
- **Interior geometric intersection numbers, arc graphs, and ideal triangulations**
  (`TopologicalSpace.arcIntersectionNum`, `TopologicalSpace.arcGraph`,
  `TopologicalSpace.arcGraphCongrIso`, `TopologicalSpace.arcGraphSmulIso`,
  `TopologicalSpace.IsIdealTriangulation`).
- **Compact annulus witnesses** (`TopologicalSpace.annulusBoundaryUTurnArc`,
  `TopologicalSpace.annulusArcClass`, `TopologicalSpace.annulusArcClass_injective`,
  `TopologicalSpace.annulusTwistHom_smul_annulusArcClass_ne`, `TopologicalSpace.annulusArcGraphHom`,
  `TopologicalSpace.annulusArcGraphEmb`): proper U-turn boundary-parallelism, fixed-point-free
  Dehn-twist action, and a genuine simple-graph embedding of the annular spanning-arc tree into
  the annular arc graph.

## Main declarations

- `TopologicalSpace.IsProperArc`, `TopologicalSpace.IsBoundaryParallelArc`,
  `TopologicalSpace.IsEssentialProperArc`, `TopologicalSpace.EssentialArcClass`,
  `TopologicalSpace.arcIntersectionNum`, `TopologicalSpace.arcGraph`,
  `TopologicalSpace.IsIdealTriangulation`
- `TopologicalSpace.annulusBoundaryUTurnArc`,
  `TopologicalSpace.isProperArc_and_not_isEssentialProperArc_annulusBoundaryUTurnArc`,
  `TopologicalSpace.annulusArcClass`, `TopologicalSpace.annulusArcClass_injective`,
  `TopologicalSpace.annulusTwistHom_smul_annulusArcClass_ne`,
  `TopologicalSpace.annulusArcGraphHom`, `TopologicalSpace.annulusArcGraphEmb`
-/

public section

open Set Topology
open scoped unitInterval

namespace TopologicalSpace
section ProperArcs
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Proper embedded arc `α : C(unitInterval, X)` relative to `A`. -/
def IsProperArc (A : Set X) (α : C(I, X)) : Prop :=
  Topology.IsEmbedding α ∧ α 0 ∈ A ∧ α 1 ∈ A ∧ ∀ t : I, (t : ℝ) ∈ Set.Ioo 0 1 → α t ∉ A

/-- Definitional unfolding of `TopologicalSpace.IsProperArc`. -/
theorem isProperArc_def (A : Set X) (α : C(I, X)) :
    IsProperArc A α =
      (Topology.IsEmbedding α ∧ α 0 ∈ A ∧ α 1 ∈ A ∧
        ∀ t : I, (t : ℝ) ∈ Set.Ioo 0 1 → α t ∉ A) := by
  rfl

/-- Logical characterization of `TopologicalSpace.IsProperArc`. -/
@[grind =] theorem isProperArc_iff {A : Set X} {α : C(I, X)} :
    IsProperArc A α ↔ Topology.IsEmbedding α ∧ α 0 ∈ A ∧ α 1 ∈ A ∧
      ∀ t : I, (t : ℝ) ∈ Set.Ioo 0 1 → α t ∉ A := by
  exact Iff.rfl

/-- For any proper arc `α` relative to `A`, `Set.range α \ A = α '' Set.Ioo 0 1`. -/
theorem IsProperArc.range_sdiff_eq_image_Ioo {A : Set X} {α : C(I, X)} (hα : IsProperArc A α) :
    Set.range α \ A = α '' Set.Ioo (0 : I) 1 := by
  ext x; refine ⟨fun ⟨⟨t, hxt⟩, hxA⟩ ↦ ?_, fun ⟨t, ht, hx⟩ ↦ hx ▸ ⟨⟨t, rfl⟩,
    hα.2.2.2 t ⟨Subtype.mk_lt_mk.mp ht.1, Subtype.mk_lt_mk.mp ht.2⟩⟩⟩
  subst hxt; exact ⟨t, ⟨Subtype.mk_lt_mk.mpr (lt_of_le_of_ne t.2.1 fun h0 ↦
      hxA ((show t = 0 from Subtype.ext h0.symm) ▸ hα.2.1)),
    Subtype.mk_lt_mk.mpr (lt_of_le_of_ne t.2.2 fun h1 ↦
      hxA ((show t = 1 from Subtype.ext h1) ▸ hα.2.2.1))⟩, rfl⟩

/-- Boundary-parallel arc `α : C(unitInterval, X)` relative to `A`. -/
def IsBoundaryParallelArc (A : Set X) (α : C(I, X)) : Prop :=
  ∃ H : C(I × I, X), (∀ t, H (0, t) = α t) ∧ (∀ t, H (1, t) ∈ A) ∧
    ∀ s, H (s, 0) ∈ A ∧ H (s, 1) ∈ A

/-- Definitional unfolding of `TopologicalSpace.IsBoundaryParallelArc`. -/
theorem isBoundaryParallelArc_def (A : Set X) (α : C(I, X)) :
    IsBoundaryParallelArc A α =
      (∃ H : C(I × I, X), (∀ t, H (0, t) = α t) ∧ (∀ t, H (1, t) ∈ A) ∧
        ∀ s, H (s, 0) ∈ A ∧ H (s, 1) ∈ A) := by
  rfl

/-- Logical characterization of `TopologicalSpace.IsBoundaryParallelArc`. -/
@[grind =] theorem isBoundaryParallelArc_iff {A : Set X} {α : C(I, X)} :
    IsBoundaryParallelArc A α ↔ ∃ H : C(I × I, X), (∀ t, H (0, t) = α t) ∧
      (∀ t, H (1, t) ∈ A) ∧ ∀ s, H (s, 0) ∈ A ∧ H (s, 1) ∈ A := by
  exact Iff.rfl

/-- Essential proper arc `α : C(unitInterval, X)` relative to `A`. -/
def IsEssentialProperArc (A : Set X) (α : C(I, X)) : Prop :=
  IsProperArc A α ∧ ¬ IsBoundaryParallelArc A α

/-- Definitional unfolding of `TopologicalSpace.IsEssentialProperArc`. -/
theorem isEssentialProperArc_def (A : Set X) (α : C(I, X)) :
    IsEssentialProperArc A α = (IsProperArc A α ∧ ¬ IsBoundaryParallelArc A α) := by
  rfl

/-- Logical characterization of `TopologicalSpace.IsEssentialProperArc`. -/
@[grind =] theorem isEssentialProperArc_iff {A : Set X} {α : C(I, X)} :
    IsEssentialProperArc A α ↔ IsProperArc A α ∧ ¬ IsBoundaryParallelArc A α := by
  exact Iff.rfl

/-- Transport of `IsProperArc` along a homeomorphism `e : X ≃ₜ Y`. -/
theorem IsProperArc.comp_homeomorph (e : X ≃ₜ Y) {A : Set X} {α : C(I, X)}
    (hα : IsProperArc A α) : IsProperArc (e '' A) ((e : C(X, Y)).comp α) :=
  ⟨e.isEmbedding.comp hα.1, ⟨α 0, hα.2.1, rfl⟩, ⟨α 1, hα.2.2.1, rfl⟩,
    fun t ht ⟨_, ha, hea⟩ ↦ hα.2.2.2 t ht (e.injective hea ▸ ha)⟩

/-- Transport of `IsBoundaryParallelArc` along a homeomorphism `e : X ≃ₜ Y`. -/
theorem IsBoundaryParallelArc.comp_homeomorph (e : X ≃ₜ Y) {A : Set X} {α : C(I, X)} :
    IsBoundaryParallelArc A α → IsBoundaryParallelArc (e '' A) ((e : C(X, Y)).comp α) :=
  fun ⟨H, h0, h1, hbd⟩ ↦ ⟨(e : C(X, Y)).comp H, fun t ↦ congrArg e (h0 t),
    fun t ↦ ⟨H (1, t), h1 t, rfl⟩, fun s ↦ ⟨⟨H (s, 0), (hbd s).1, rfl⟩, ⟨H (s, 1), (hbd s).2, rfl⟩⟩⟩

/-- Transport of `IsEssentialProperArc` along a homeomorphism `e : X ≃ₜ Y`. -/
theorem IsEssentialProperArc.comp_homeomorph (e : X ≃ₜ Y) {A : Set X} {α : C(I, X)}
    (hα : IsEssentialProperArc A α) : IsEssentialProperArc (e '' A) ((e : C(X, Y)).comp α) := by
  refine ⟨hα.1.comp_homeomorph e, fun hbp ↦ hα.2 ?_⟩
  have h1 := hbp.comp_homeomorph e.symm
  have hA : (e.symm : Y → X) '' (e '' A) = A := by rw [Set.image_image]; simp
  have hcomp : (e.symm : C(Y, X)).comp ((e : C(X, Y)).comp α) = α := by ext t; simp
  rwa [hA, hcomp] at h1

/-- Subset-level predicate asserting that `C ⊆ X` is the image of an essential proper arc. -/
def IsEssentialProperArcSet (A C : Set X) : Prop :=
  ∃ α : C(I, X), IsEssentialProperArc A α ∧ Set.range α = C

/-- Definitional unfolding of `TopologicalSpace.IsEssentialProperArcSet`. -/
theorem isEssentialProperArcSet_def (A C : Set X) :
    IsEssentialProperArcSet A C =
      (∃ α : C(I, X), IsEssentialProperArc A α ∧ Set.range α = C) := by
  rfl

/-- Logical characterization of `TopologicalSpace.IsEssentialProperArcSet`. -/
@[grind =] theorem isEssentialProperArcSet_iff {A C : Set X} :
    IsEssentialProperArcSet A C ↔ ∃ α : C(I, X), IsEssentialProperArc A α ∧ Set.range α = C := by
  exact Iff.rfl

/-- Homeomorphic image of an essential proper arc set. -/
theorem IsEssentialProperArcSet.image (e : X ≃ₜ Y) {A C : Set X} :
    IsEssentialProperArcSet A C → IsEssentialProperArcSet (e '' A) (e '' C) :=
  fun ⟨α, hα, hC⟩ ↦ hC ▸ ⟨(e : C(X, Y)).comp α, hα.comp_homeomorph e, Set.range_comp e α⟩

/-- Preimage transport of `IsEssentialProperArcSet` along `e.symm`. -/
theorem IsEssentialProperArcSet.symm_image (e : X ≃ₜ Y) {A : Set X} {C : Set Y}
    (hC : IsEssentialProperArcSet (e '' A) C) : IsEssentialProperArcSet A (e.symm '' C) := by
  simpa [Set.image_image] using hC.image e.symm

end ProperArcs
end TopologicalSpace

namespace Homeomorph
/-- Homeomorphism invariance of `TopologicalSpace.IsEssentialProperArcSet`. -/
@[simp] theorem isEssentialProperArcSet_image_iff {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) {A C : Set X} :
    TopologicalSpace.IsEssentialProperArcSet (e '' A) (e '' C) ↔
      TopologicalSpace.IsEssentialProperArcSet A C :=
  ⟨fun h ↦ by simpa [Set.image_image] using h.symm_image e, fun h ↦ h.image e⟩
end Homeomorph

namespace TopologicalSpace
section ProperArcs
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Relative ambient isotopy of subsets `C₁, C₂ ⊆ X` fixing `A` pointwise. -/
def IsRelAmbientlyIsotopicSet (A C₁ C₂ : Set X) : Prop :=
  ∃ f ∈ Homeomorph.relIsotopyIdentitySubgroup X A, (f : X ≃ₜ X) '' C₁ = C₂

/-- Definitional unfolding of `TopologicalSpace.IsRelAmbientlyIsotopicSet`. -/
theorem isRelAmbientlyIsotopicSet_def (A C₁ C₂ : Set X) :
    IsRelAmbientlyIsotopicSet A C₁ C₂ =
      (∃ f ∈ Homeomorph.relIsotopyIdentitySubgroup X A, (f : X ≃ₜ X) '' C₁ = C₂) := by
  rfl

/-- Logical characterization of `TopologicalSpace.IsRelAmbientlyIsotopicSet`. -/
@[grind =] theorem isRelAmbientlyIsotopicSet_iff {A C₁ C₂ : Set X} :
    IsRelAmbientlyIsotopicSet A C₁ C₂ ↔
      ∃ f ∈ Homeomorph.relIsotopyIdentitySubgroup X A, (f : X ≃ₜ X) '' C₁ = C₂ := by
  exact Iff.rfl

/-- Reflexivity of `IsRelAmbientlyIsotopicSet`. -/
theorem IsRelAmbientlyIsotopicSet.refl (A C : Set X) : IsRelAmbientlyIsotopicSet A C C :=
  ⟨1, one_mem _, by ext; simp⟩

/-- Symmetry of `IsRelAmbientlyIsotopicSet`. -/
theorem IsRelAmbientlyIsotopicSet.symm {A C₁ C₂ : Set X} :
    IsRelAmbientlyIsotopicSet A C₁ C₂ → IsRelAmbientlyIsotopicSet A C₂ C₁ :=
  fun ⟨f, hf, hC⟩ ↦ hC ▸ ⟨f⁻¹, inv_mem hf, by
    rw [Subgroup.coe_inv, Homeomorph.inv_def, Set.image_image]; simp⟩

/-- Transitivity of `IsRelAmbientlyIsotopicSet`. -/
theorem IsRelAmbientlyIsotopicSet.trans {A C₁ C₂ C₃ : Set X} :
    IsRelAmbientlyIsotopicSet A C₁ C₂ → IsRelAmbientlyIsotopicSet A C₂ C₃ →
      IsRelAmbientlyIsotopicSet A C₁ C₃ :=
  fun ⟨f, hf, h₁⟩ ⟨g, hg, h₂⟩ ↦ h₂ ▸ h₁ ▸ ⟨g * f, mul_mem hg hf, Set.image_comp g.1 f.1 C₁⟩

private lemma isRelIsotopic_homeoCongr_one (e : X ≃ₜ Y) {A : Set X} {f : X ≃ₜ X}
    (hf : Homeomorph.IsRelIsotopic A 1 f) :
    Homeomorph.IsRelIsotopic (e '' A) 1 (Homeomorph.homeoCongr e f) := by
  rw [Homeomorph.isRelIsotopic_one_left_iff_exists_ambientIsotopy] at hf ⊢
  obtain ⟨Φ, rfl, hfix⟩ := hf; refine ⟨Φ.transport e, ?_, fun t _ ⟨a, ha, hya⟩ ↦ ?_⟩
  · ext y; rw [TauCeti.AmbientIsotopy.finalHomeomorph_transport, Homeomorph.trans_apply,
      Homeomorph.trans_apply, Homeomorph.homeoCongr_apply_apply]
  · subst hya; rw [TauCeti.AmbientIsotopy.transport_apply, e.symm_apply_apply, hfix t a ha]

/-- Homeomorphism transport of `IsRelAmbientlyIsotopicSet`. -/
theorem IsRelAmbientlyIsotopicSet.image (e : X ≃ₜ Y) {A C₁ C₂ : Set X}
    (h : IsRelAmbientlyIsotopicSet A C₁ C₂) :
    IsRelAmbientlyIsotopicSet (e '' A) (e '' C₁) (e '' C₂) := by
  obtain ⟨f, hf, rfl⟩ := h
  refine ⟨⟨Homeomorph.homeoCongr e f.1, Homeomorph.homeoCongr_mem_fixingSubgroup e f⟩,
    Homeomorph.mem_relIsotopyIdentitySubgroup_iff.mpr
      (isRelIsotopic_homeoCongr_one e (Homeomorph.mem_relIsotopyIdentitySubgroup_iff.mp hf)), ?_⟩
  ext y; simp only [mem_image, Homeomorph.homeoCongr_apply_apply]
  exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hy⟩ ↦ ⟨f.1 x, ⟨x, hx, rfl⟩, by rwa [e.symm_apply_apply] at hy⟩,
    fun ⟨_, ⟨x, hx, rfl⟩, hy⟩ ↦ ⟨e x, ⟨x, hx, rfl⟩, by rw [e.symm_apply_apply]; exact hy⟩⟩

end ProperArcs

/-- Setoid of relative ambient isotopy fixing `A` on essential proper arc sets in `X`. -/
def essentialArcSetoid (X : Type*) [TopologicalSpace X] (A : Set X) :
    Setoid {C : Set X // IsEssentialProperArcSet A C} where
  r C₁ C₂ := IsRelAmbientlyIsotopicSet A C₁.1 C₂.1
  iseqv := ⟨fun C ↦ .refl A C.1, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Set $\mathcal{A}_0(X, A)$ of ambient-isotopy classes of essential proper arcs relative to `A`.
-/
def EssentialArcClass (X : Type*) [TopologicalSpace X] (A : Set X) : Type _ :=
  Quotient (essentialArcSetoid X A)

namespace EssentialArcClass
section Basic
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Quotient constructor from an essential proper arc subset `C ⊆ X`. -/
def mk {A : Set X} (C : Set X) (hC : IsEssentialProperArcSet A C) : EssentialArcClass X A :=
  Quotient.mk (essentialArcSetoid X A) ⟨C, hC⟩

/-- Quotient constructor from a parametrized essential proper arc `α : C(I, X)`. -/
def ofArc {A : Set X} (α : C(I, X)) (hα : IsEssentialProperArc A α) : EssentialArcClass X A :=
  mk (Set.range α) (isEssentialProperArcSet_iff.mpr ⟨α, hα, rfl⟩)

/-- Surjectivity of `EssentialArcClass.mk`. -/
theorem mk_surjective {A : Set X} (a : EssentialArcClass X A) :
    ∃ (C : Set X) (hC : IsEssentialProperArcSet A C), mk C hC = a := by
  obtain ⟨⟨C, hC⟩, rfl⟩ := Quotient.exists_rep a; exact ⟨C, hC, rfl⟩

/-- Equality criterion for `EssentialArcClass.mk` via `IsRelAmbientlyIsotopicSet`. -/
@[simp, grind =] theorem mk_eq_mk_iff {A C₁ C₂ : Set X}
    {h₁ : IsEssentialProperArcSet A C₁} {h₂ : IsEssentialProperArcSet A C₂} :
    mk C₁ h₁ = mk C₂ h₂ ↔ IsRelAmbientlyIsotopicSet A C₁ C₂ := by
  exact Quotient.eq (r := essentialArcSetoid X A)

/-- Homeomorphism transport equivalence `EssentialArcClass X A ≃ EssentialArcClass Y (e '' A)`. -/
noncomputable def congr (e : X ≃ₜ Y) (A : Set X) :
    EssentialArcClass X A ≃ EssentialArcClass Y (e '' A) where
  toFun := Quotient.lift (fun C ↦ mk (e '' C.1) (C.2.image e)) fun _ _ h ↦
    mk_eq_mk_iff.mpr (h.image e)
  invFun := Quotient.lift (fun C ↦ mk (e.symm '' C.1) (C.2.symm_image e)) fun _ _ h ↦
    mk_eq_mk_iff.mpr <| by simpa [Set.image_image] using h.image e.symm
  left_inv a := by
    obtain ⟨C, hC, rfl⟩ := mk_surjective a; change mk (e.symm '' (e '' C)) _ = mk C hC
    rw [mk_eq_mk_iff, Set.image_image]; simpa using IsRelAmbientlyIsotopicSet.refl A C
  right_inv b := by
    obtain ⟨C, hC, rfl⟩ := mk_surjective b; change mk (e '' (e.symm '' C)) _ = mk C hC
    rw [mk_eq_mk_iff, Set.image_image]; simpa using IsRelAmbientlyIsotopicSet.refl (e '' A) C

/-- Evaluation of `EssentialArcClass.congr` on arc-set representatives. -/
@[simp, grind =] theorem congr_mk (e : X ≃ₜ Y) (A C : Set X) (hC : IsEssentialProperArcSet A C) :
    congr e A (mk C hC) = mk (e '' C) (hC.image e) := by
  rfl

/-- Evaluation of `(EssentialArcClass.congr e A).symm` on arc-set representatives. -/
@[simp, grind =] theorem congr_symm_mk (e : X ≃ₜ Y) (A : Set X) (C : Set Y)
    (hC : IsEssentialProperArcSet (e '' A) C) :
    (congr e A).symm (mk C hC) = mk (e.symm '' C) (hC.symm_image e) := by
  rfl

/-- Every `f ∈ fixingSubgroup (X ≃ₜ X) A` maps `A` onto `A`. -/
theorem image_eq_self_of_fixing {A : Set X} (f : fixingSubgroup (X ≃ₜ X) A) :
    (f : X ≃ₜ X) '' A = A := by
  ext y; refine ⟨?_, fun hy ↦ ⟨y, hy, (mem_fixingSubgroup_iff (X ≃ₜ X)).mp f.2 y hy⟩⟩
  rintro ⟨x, hx, rfl⟩
  have hfx : (f : X ≃ₜ X) x = x := (mem_fixingSubgroup_iff (X ≃ₜ X)).mp f.2 x hx; rwa [hfx]

end Basic
end EssentialArcClass

/-- `f ∈ fixingSubgroup (X ≃ₜ X) A` preserves `IsEssentialProperArcSet A`. -/
theorem IsEssentialProperArcSet.fixing_image {X : Type*} [TopologicalSpace X] {A C : Set X}
    (f : fixingSubgroup (X ≃ₜ X) A) (hC : IsEssentialProperArcSet A C) :
    IsEssentialProperArcSet A ((f : X ≃ₜ X) '' C) := by
  have h := hC.image (f : X ≃ₜ X); rwa [EssentialArcClass.image_eq_self_of_fixing f] at h

/-- `f ∈ fixingSubgroup (X ≃ₜ X) A` preserves `IsEssentialProperArc A`. -/
theorem IsEssentialProperArc.fixing_comp {X : Type*} [TopologicalSpace X] {A : Set X}
    (f : fixingSubgroup (X ≃ₜ X) A) {α : C(I, X)} (hα : IsEssentialProperArc A α) :
    IsEssentialProperArc A ((f.1 : C(X, X)).comp α) := by
  have h := hα.comp_homeomorph f.1; rwa [EssentialArcClass.image_eq_self_of_fixing f] at h

namespace EssentialArcClass
section Basic
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private lemma conj_image_eq {A : Set X} (f h : fixingSubgroup (X ≃ₜ X) A) {C₁ C₂ : Set X}
    (hC : (h : X ≃ₜ X) '' C₁ = C₂) :
    ((f * h * f⁻¹ : fixingSubgroup (X ≃ₜ X) A) : X ≃ₜ X) '' ((f : X ≃ₜ X) '' C₁) =
      (f : X ≃ₜ X) '' C₂ := by
  rw [← hC]; ext y
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, Homeomorph.mul_apply, Homeomorph.inv_apply,
    mem_image]
  exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hy⟩ ↦ ⟨h.1 x, ⟨x, hx, rfl⟩, by rwa [f.1.symm_apply_apply] at hy⟩,
    fun ⟨_, ⟨x, hx, rfl⟩, hy⟩ ↦ ⟨f.1 x, ⟨x, hx, rfl⟩, by rw [f.1.symm_apply_apply]; exact hy⟩⟩

variable (X) in
/-- Group homomorphism `fixingSubgroup (X ≃ₜ X) A →* Equiv.Perm (EssentialArcClass X A)`. -/
noncomputable def fixingPermHom (A : Set X) :
    fixingSubgroup (X ≃ₜ X) A →* Equiv.Perm (EssentialArcClass X A) where
  toFun f :=
    { toFun := Quotient.lift (s := essentialArcSetoid X A)
        (fun C ↦ mk ((f : X ≃ₜ X) '' C.1) (C.2.fixing_image f))
        (by rintro _ _ ⟨h, hh, hC⟩; exact mk_eq_mk_iff.mpr ⟨f * h * f⁻¹,
          (Homeomorph.instNormalRelIsotopyIdentitySubgroup X A).conj_mem h hh f,
          conj_image_eq f h hC⟩)
      invFun := Quotient.lift (s := essentialArcSetoid X A)
        (fun C ↦ mk ((f⁻¹ : fixingSubgroup (X ≃ₜ X) A).1 '' C.1) (C.2.fixing_image f⁻¹))
        (by rintro _ _ ⟨h, hh, hC⟩; exact mk_eq_mk_iff.mpr ⟨f⁻¹ * h * (f⁻¹)⁻¹,
          (Homeomorph.instNormalRelIsotopyIdentitySubgroup X A).conj_mem h hh f⁻¹,
          conj_image_eq f⁻¹ h hC⟩)
      left_inv := fun a ↦ by
        obtain ⟨C, hC, rfl⟩ := mk_surjective a
        change mk ((f⁻¹ : fixingSubgroup (X ≃ₜ X) A).1 '' (f.1 '' C)) _ = mk C hC
        rw [mk_eq_mk_iff, Subgroup.coe_inv, Homeomorph.inv_def, Set.image_image]
        simpa using IsRelAmbientlyIsotopicSet.refl A C
      right_inv := fun a ↦ by
        obtain ⟨C, hC, rfl⟩ := mk_surjective a
        change mk (f.1 '' ((f⁻¹ : fixingSubgroup (X ≃ₜ X) A).1 '' C)) _ = mk C hC
        rw [mk_eq_mk_iff, Subgroup.coe_inv, Homeomorph.inv_def, Set.image_image]
        simpa using IsRelAmbientlyIsotopicSet.refl A C }
  map_one' := by
    ext a; obtain ⟨C, hC, rfl⟩ := mk_surjective a
    change mk ((1 : fixingSubgroup (X ≃ₜ X) A).1 '' C) _ = mk C hC
    rw [mk_eq_mk_iff]
    exact (show ((1 : fixingSubgroup (X ≃ₜ X) A) : X ≃ₜ X) '' C = C by ext; simp).symm ▸ .refl A C
  map_mul' f g := by
    ext a; obtain ⟨C, hC, rfl⟩ := mk_surjective a
    change mk ((f * g).1 '' C) _ = mk (f.1 '' (g.1 '' C)) _
    rw [mk_eq_mk_iff]; exact (Set.image_comp f.1 g.1 C) ▸ .refl A _

variable (X) in
/-- Every `f ∈ relIsotopyIdentitySubgroup X A` acts trivially on `EssentialArcClass X A`. -/
theorem relIsotopyIdentitySubgroup_le_ker_fixingPermHom (A : Set X) :
    Homeomorph.relIsotopyIdentitySubgroup X A ≤ (fixingPermHom X A).ker := by
  intro f hf; ext a; obtain ⟨C, hC, rfl⟩ := mk_surjective a
  change mk (f.1 '' C) _ = mk C hC; rw [mk_eq_mk_iff]
  exact IsRelAmbientlyIsotopicSet.symm ⟨f, hf, rfl⟩

variable (X) in
/-- Canonical action of `Homeomorph.RelMappingClassGroup X A` on `EssentialArcClass X A`. -/
noncomputable instance instMulActionRelMappingClassGroup (A : Set X) :
    MulAction (Homeomorph.RelMappingClassGroup X A) (EssentialArcClass X A) :=
  let φ : Homeomorph.RelMappingClassGroup X A →* Equiv.Perm (EssentialArcClass X A) :=
    QuotientGroup.lift (Homeomorph.relIsotopyIdentitySubgroup X A) (fixingPermHom X A)
      (relIsotopyIdentitySubgroup_le_ker_fixingPermHom X A)
  { smul := fun g a ↦ φ g a
    one_smul := fun a ↦ by change φ 1 a = a; rw [map_one]; rfl
    mul_smul := fun g₁ g₂ a ↦ by change φ (g₁ * g₂) a = φ g₁ (φ g₂ a); rw [map_mul]; rfl }

/-- Evaluation of the relative mapping class group action on arc-set representatives. -/
@[simp, grind =] theorem smul_mk {A : Set X} (f : fixingSubgroup (X ≃ₜ X) A) (C : Set X)
    (hC : IsEssentialProperArcSet A C) :
    Homeomorph.RelMappingClassGroup.mk f • mk C hC =
      mk ((f : X ≃ₜ X) '' C) (hC.fixing_image f) := by
  change QuotientGroup.lift (Homeomorph.relIsotopyIdentitySubgroup X A) (fixingPermHom X A)
    (relIsotopyIdentitySubgroup_le_ker_fixingPermHom X A)
    (Homeomorph.RelMappingClassGroup.mk f) (mk C hC) = _
  rw [Homeomorph.RelMappingClassGroup.mk_def, QuotientGroup.mk'_apply, QuotientGroup.lift_mk]; rfl

/-- Evaluation of the relative mapping class group action on parametrized proper arcs. -/
@[simp, grind =] theorem smul_ofArc {A : Set X} (f : fixingSubgroup (X ≃ₜ X) A) (α : C(I, X))
    (hα : IsEssentialProperArc A α) :
    Homeomorph.RelMappingClassGroup.mk f • ofArc α hα =
      ofArc ((f.1 : C(X, X)).comp α) (hα.fixing_comp f) := by
  change Homeomorph.RelMappingClassGroup.mk f • mk (Set.range α) _ = mk _ _
  rw [smul_mk, mk_eq_mk_iff, ContinuousMap.coe_comp, Set.range_comp]; exact .refl A _

end Basic
end EssentialArcClass

private lemma encard_image_sdiff_inter {X Y : Type*} {f : X → Y} (hf : Function.Injective f)
    (A C₁ C₂ : Set X) :
    (((f '' C₁) \ (f '' A)) ∩ ((f '' C₂) \ (f '' A))).encard = ((C₁ \ A) ∩ (C₂ \ A)).encard := by
  rw [← Set.image_sdiff hf, ← Set.image_sdiff hf, ← Set.image_inter hf, hf.encard_image]

section ArcIntersectionAndGraph
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Interior geometric intersection number $i_{\mathrm{arc}}(a, b) \in \mathbb{N}_\infty$. -/
noncomputable def arcIntersectionNum {A : Set X} (a b : EssentialArcClass X A) : ℕ∞ :=
  ⨅ (C₁ : Set X) (_ : ∃ h₁, EssentialArcClass.mk C₁ h₁ = a)
    (C₂ : Set X) (_ : ∃ h₂, EssentialArcClass.mk C₂ h₂ = b), ((C₁ \ A) ∩ (C₂ \ A)).encard

/-- Definitional unfolding of `TopologicalSpace.arcIntersectionNum`. -/
theorem arcIntersectionNum_def {A : Set X} (a b : EssentialArcClass X A) :
    arcIntersectionNum a b = ⨅ (C₁ : Set X) (_ : ∃ h₁, EssentialArcClass.mk C₁ h₁ = a)
      (C₂ : Set X) (_ : ∃ h₂, EssentialArcClass.mk C₂ h₂ = b), ((C₁ \ A) ∩ (C₂ \ A)).encard := by
  rfl

/-- Upper bound on `arcIntersectionNum` from any pair of representatives. -/
theorem arcIntersectionNum_le_encard {A : Set X} {a b : EssentialArcClass X A} {C₁ C₂ : Set X}
    {h₁ : IsEssentialProperArcSet A C₁} {h₂ : IsEssentialProperArcSet A C₂}
    (ha : EssentialArcClass.mk C₁ h₁ = a) (hb : EssentialArcClass.mk C₂ h₂ = b) :
    arcIntersectionNum a b ≤ ((C₁ \ A) ∩ (C₂ \ A)).encard :=
  iInf_le_of_le C₁ (iInf_le_of_le ⟨h₁, ha⟩ (iInf_le_of_le C₂ (iInf_le _ ⟨h₂, hb⟩)))

/-- Symmetry of the interior geometric intersection number. -/
theorem arcIntersectionNum_symm {A : Set X} (a b : EssentialArcClass X A) :
    arcIntersectionNum a b = arcIntersectionNum b a := by
  refine le_antisymm ?_ ?_ <;>
    refine le_iInf fun C₁ ↦ le_iInf fun ⟨_, ha⟩ ↦ le_iInf fun C₂ ↦ le_iInf fun ⟨_, hb⟩ ↦
      Set.inter_comm (C₂ \ A) (C₁ \ A) ▸ arcIntersectionNum_le_encard hb ha

/-- `arcIntersectionNum a b = 0` iff `a` and `b` admit interior-disjoint representatives. -/
theorem arcIntersectionNum_eq_zero_iff {A : Set X} (a b : EssentialArcClass X A) :
    arcIntersectionNum a b = 0 ↔ ∃ (C₁ : Set X) (h₁ : IsEssentialProperArcSet A C₁)
      (C₂ : Set X) (h₂ : IsEssentialProperArcSet A C₂),
      EssentialArcClass.mk C₁ h₁ = a ∧ EssentialArcClass.mk C₂ h₂ = b ∧
        Disjoint (C₁ \ A) (C₂ \ A) := by
  refine ⟨fun h0 ↦ ?_, fun ⟨C₁, h₁, C₂, h₂, ha, hb, hdisj⟩ ↦ ?_⟩
  · by_contra hno; push Not at hno
    have hge : (1 : ℕ∞) ≤ arcIntersectionNum a b :=
      le_iInf fun C₁ ↦ le_iInf fun ⟨h₁, ha⟩ ↦ le_iInf fun C₂ ↦ le_iInf fun ⟨h₂, hb⟩ ↦
        Set.one_le_encard_iff_nonempty.mpr
          (Set.not_disjoint_iff_nonempty_inter.mp (hno C₁ h₁ C₂ h₂ ha hb))
    rw [h0] at hge; exact not_lt_of_ge hge zero_lt_one
  · have hle := arcIntersectionNum_le_encard ha hb
    rw [hdisj.inter_eq, Set.encard_empty] at hle; exact le_antisymm hle bot_le

private lemma arcIntersectionNum_congr_le (e : X ≃ₜ Y) {A : Set X}
    (a b : EssentialArcClass X A) :
    arcIntersectionNum (EssentialArcClass.congr e A a) (EssentialArcClass.congr e A b) ≤
      arcIntersectionNum a b :=
  le_iInf fun C₁ ↦ le_iInf fun ⟨_, ha⟩ ↦ le_iInf fun C₂ ↦ le_iInf fun ⟨_, hb⟩ ↦
    (arcIntersectionNum_le_encard (by rw [← ha, EssentialArcClass.congr_mk])
      (by rw [← hb, EssentialArcClass.congr_mk])).trans_eq
      (encard_image_sdiff_inter e.injective A C₁ C₂)

/-- Homeomorphism invariance of `arcIntersectionNum`. -/
@[simp] theorem arcIntersectionNum_congr (e : X ≃ₜ Y) (A : Set X) (a b : EssentialArcClass X A) :
    arcIntersectionNum (EssentialArcClass.congr e A a) (EssentialArcClass.congr e A b) =
      arcIntersectionNum a b := by
  refine le_antisymm (arcIntersectionNum_congr_le e a b)
    (le_iInf fun D₁ ↦ le_iInf fun ⟨h₁, ha⟩ ↦ le_iInf fun D₂ ↦ le_iInf fun ⟨h₂, hb⟩ ↦ ?_)
  have ha' : EssentialArcClass.mk (e.symm '' D₁) (h₁.symm_image e) = a := by
    rw [← EssentialArcClass.congr_symm_mk e A D₁ h₁, ha, Equiv.symm_apply_apply]
  have hb' : EssentialArcClass.mk (e.symm '' D₂) (h₂.symm_image e) = b := by
    rw [← EssentialArcClass.congr_symm_mk e A D₂ h₂, hb, Equiv.symm_apply_apply]
  have hA : A = e.symm '' (e '' A) := by rw [Set.image_image]; simp
  refine (arcIntersectionNum_le_encard ha' hb').trans_eq ?_
  have hsub : ((e.symm '' D₁) \ A) ∩ ((e.symm '' D₂) \ A) =
      ((e.symm '' D₁) \ (e.symm '' (e '' A))) ∩ ((e.symm '' D₂) \ (e.symm '' (e '' A))) := by
    rw [← hA]
  rw [hsub]; exact encard_image_sdiff_inter e.symm.injective (e '' A) D₁ D₂

/-- Invariance of `arcIntersectionNum` under `Homeomorph.RelMappingClassGroup X A`. -/
@[simp] theorem arcIntersectionNum_smul {A : Set X} (g : Homeomorph.RelMappingClassGroup X A)
    (a b : EssentialArcClass X A) :
    arcIntersectionNum (g • a) (g • b) = arcIntersectionNum a b := by
  have hle : ∀ (k : Homeomorph.RelMappingClassGroup X A) (u v : EssentialArcClass X A),
      arcIntersectionNum (k • u) (k • v) ≤ arcIntersectionNum u v := by
    intro k u v; obtain ⟨f, rfl⟩ := Homeomorph.RelMappingClassGroup.mk_surjective A k
    refine le_iInf fun C₁ ↦ le_iInf fun ⟨_, hu⟩ ↦ le_iInf fun C₂ ↦ le_iInf fun ⟨_, hv⟩ ↦ ?_
    have hsub : (((f : X ≃ₜ X) '' C₁) \ A) ∩ (((f : X ≃ₜ X) '' C₂) \ A) =
        (((f : X ≃ₜ X) '' C₁) \ ((f : X ≃ₜ X) '' A)) ∩
          (((f : X ≃ₜ X) '' C₂) \ ((f : X ≃ₜ X) '' A)) := by
      rw [EssentialArcClass.image_eq_self_of_fixing f]
    refine (arcIntersectionNum_le_encard (by rw [← hu, EssentialArcClass.smul_mk])
      (by rw [← hv, EssentialArcClass.smul_mk])).trans_eq ?_
    rw [hsub]; exact encard_image_sdiff_inter f.1.injective A C₁ C₂
  exact le_antisymm (hle g a b) (by simpa using hle g⁻¹ (g • a) (g • b))

variable (X) in
/-- The *arc graph* $\mathcal{A}(X, A)$ on `EssentialArcClass X A`. -/
noncomputable def arcGraph (A : Set X) : SimpleGraph (EssentialArcClass X A) where
  Adj a b := a ≠ b ∧ arcIntersectionNum a b = 0
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, (arcIntersectionNum_symm _ _).symm.trans h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `TopologicalSpace.arcGraph`. -/
@[simp, grind =] theorem arcGraph_adj {A : Set X} {a b : EssentialArcClass X A} :
    (arcGraph X A).Adj a b ↔ a ≠ b ∧ arcIntersectionNum a b = 0 := by
  exact Iff.rfl

/-- Graph isomorphism `arcGraph X A ≃g arcGraph Y (e '' A)` induced by `e : X ≃ₜ Y`. -/
noncomputable def arcGraphCongrIso (e : X ≃ₜ Y) (A : Set X) :
    arcGraph X A ≃g arcGraph Y (e '' A) where
  toEquiv := EssentialArcClass.congr e A
  map_rel_iff' := by intro a b; simp [(EssentialArcClass.congr e A).injective.ne_iff]

/-- Application formula for `TopologicalSpace.arcGraphCongrIso`. -/
@[simp, grind =] theorem arcGraphCongrIso_apply (e : X ≃ₜ Y) (A : Set X)
    (a : EssentialArcClass X A) : arcGraphCongrIso e A a = EssentialArcClass.congr e A a := by
  rfl

/-- Graph automorphism `arcGraph X A ≃g arcGraph X A` induced by `g : RelMappingClassGroup X A`. -/
noncomputable def arcGraphSmulIso {A : Set X} (g : Homeomorph.RelMappingClassGroup X A) :
    arcGraph X A ≃g arcGraph X A where
  toEquiv := MulAction.toPerm g
  map_rel_iff' := by intro a b; simp

/-- Application formula for `TopologicalSpace.arcGraphSmulIso`. -/
@[simp, grind =] theorem arcGraphSmulIso_apply {A : Set X} (g : Homeomorph.RelMappingClassGroup X A)
    (a : EssentialArcClass X A) : arcGraphSmulIso g a = g • a := by
  rfl

/-- Ideal triangulation of `(X, A)` as a maximal finite clique in `arcGraph X A`. -/
def IsIdealTriangulation (A : Set X) (T : Finset (EssentialArcClass X A)) : Prop :=
  (arcGraph X A).IsClique (T : Set (EssentialArcClass X A)) ∧
    ∀ a : EssentialArcClass X A, a ∉ T → ¬ (arcGraph X A).IsClique (insert a (T : Set _))

/-- Definitional unfolding of `TopologicalSpace.IsIdealTriangulation`. -/
theorem isIdealTriangulation_def (A : Set X) (T : Finset (EssentialArcClass X A)) :
    IsIdealTriangulation A T =
      ((arcGraph X A).IsClique (T : Set (EssentialArcClass X A)) ∧
        ∀ a : EssentialArcClass X A, a ∉ T → ¬ (arcGraph X A).IsClique (insert a (T : Set _))) := by
  rfl

/-- Characterization of `IsIdealTriangulation` by interior-intersection obstruction outside `T`. -/
theorem isIdealTriangulation_iff_forall_exists_inter_ne_zero {A : Set X}
    (T : Finset (EssentialArcClass X A)) :
    IsIdealTriangulation A T ↔ (arcGraph X A).IsClique (T : Set (EssentialArcClass X A)) ∧
      ∀ a : EssentialArcClass X A, a ∉ T → ∃ b ∈ T, arcIntersectionNum a b ≠ 0 := by
  refine and_congr_right fun hcl ↦ forall₂_congr fun a ha ↦ ⟨fun hnot ↦ ?_, ?_⟩
  · by_contra hno; push Not at hno; refine hnot fun x hx y hy hxy ↦ ?_
    rcases Set.mem_insert_iff.mp hx with rfl | hxT <;>
      rcases Set.mem_insert_iff.mp hy with rfl | hyT
    · exact (hxy rfl).elim
    · exact ⟨hxy, hno y hyT⟩
    · exact ⟨hxy, (arcIntersectionNum_symm x y).trans (hno x hxT)⟩
    · exact hcl hxT hyT hxy
  · rintro ⟨b, hbT, hne⟩ hins
    exact hne (hins (Set.mem_insert a _) (Set.mem_insert_of_mem a hbT)
      fun hab ↦ ha (hab ▸ hbT)).2

end ArcIntersectionAndGraph

section AnnulusWitnesses

/-- Every spanning arc `annulusArc n` on `CompactAnnulus` is proper relative to `annulusBoundary`.
-/
theorem isProperArc_annulusArc (n : ℤ) : IsProperArc annulusBoundary (annulusArc n) :=
  ⟨isEmbedding_annulusArc n, (mem_annulusBoundary_iff _).mpr (Or.inl rfl),
    (mem_annulusBoundary_iff _).mpr (Or.inr rfl), fun t ht hbd ↦ by
      rcases (mem_annulusBoundary_iff _).mp hbd with h0 | h1
      · change (t : ℝ) = 0 at h0; linarith [ht.1]
      · change (t : ℝ) = 1 at h1; linarith [ht.2]⟩

private lemma eq_of_binary_on_unitInterval {g : I → ℝ} (hg : Continuous g)
    (hv : ∀ s : I, g s = 0 ∨ g s = 1) : g 1 = g 0 := by
  rcases hv 0 with h0 | h0 <;> rcases hv 1 with h1 | h1
  · exact h1.trans h0.symm
  · obtain ⟨s, -, hs⟩ := intermediate_value_Icc (zero_le_one' I) hg.continuousOn
      (show (1 / 2 : ℝ) ∈ Set.Icc (g 0) (g 1) by rw [h0, h1]; norm_num)
    rcases hv s with hs0 | hs1 <;> linarith
  · obtain ⟨s, -, hs⟩ := intermediate_value_Icc' (zero_le_one' I) hg.continuousOn
      (show (1 / 2 : ℝ) ∈ Set.Icc (g 1) (g 0) by rw [h1, h0]; norm_num)
    rcases hv s with hs0 | hs1 <;> linarith
  · exact h1.trans h0.symm

/-- Every spanning arc `annulusArc n` is an essential proper arc on
`(CompactAnnulus, annulusBoundary)`. -/
theorem isEssentialProperArc_annulusArc (n : ℤ) :
    IsEssentialProperArc annulusBoundary (annulusArc n) := by
  refine ⟨isProperArc_annulusArc n, fun ⟨H, h0, h1, hbd⟩ ↦ ?_⟩
  have hg0 : (H (1, 0)).2.1 = 0 :=
    (eq_of_binary_on_unitInterval (g := fun s ↦ (H (s, 0)).2.1) (by fun_prop)
      fun s ↦ (mem_annulusBoundary_iff _).mp (hbd s).1).trans (by simp [h0 0])
  have hg1 : (H (1, 1)).2.1 = 1 :=
    (eq_of_binary_on_unitInterval (g := fun s ↦ (H (s, 1)).2.1) (by fun_prop)
      fun s ↦ (mem_annulusBoundary_iff _).mp (hbd s).2).trans (by simp [h0 1])
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (zero_le_one' I)
    (Continuous.continuousOn (f := fun t ↦ (H (1, t)).2.1) (by fun_prop))
    (show (1 / 2 : ℝ) ∈ Set.Icc (H (1, 0)).2.1 (H (1, 1)).2.1 by rw [hg0, hg1]; norm_num)
  rcases (mem_annulusBoundary_iff _).mp (h1 t) with ht0 | ht1 <;> linarith

/-- Boundary-parallel proper U-turn arc `t ↦ ([t / 2], t(1 - t))` on `CompactAnnulus`. -/
noncomputable def annulusBoundaryUTurnArc : C(I, CompactAnnulus) where
  toFun t := ((((t : ℝ) / 2 : ℝ) : AddCircle (1 : ℝ)),
    ⟨(t : ℝ) * (1 - (t : ℝ)), mul_nonneg t.2.1 (sub_nonneg.mpr t.2.2),
      by nlinarith [t.2.1, t.2.2]⟩)
  continuous_toFun := ((AddCircle.continuous_mk' (1 : ℝ)).comp (by fun_prop)).prodMk
    (Continuous.subtype_mk (by fun_prop) _)

/-- Definitional unfolding of `TopologicalSpace.annulusBoundaryUTurnArc`. -/
theorem annulusBoundaryUTurnArc_def :
    (annulusBoundaryUTurnArc : I → CompactAnnulus) =
      fun t : I ↦ ((((t : ℝ) / 2 : ℝ) : AddCircle (1 : ℝ)),
        ⟨(t : ℝ) * (1 - (t : ℝ)), mul_nonneg t.2.1 (sub_nonneg.mpr t.2.2),
          by nlinarith [t.2.1, t.2.2]⟩) := by
  rfl

/-- Pointwise evaluation of `TopologicalSpace.annulusBoundaryUTurnArc`. -/
@[simp, grind =] theorem annulusBoundaryUTurnArc_apply (t : I) :
    annulusBoundaryUTurnArc t = ((((t : ℝ) / 2 : ℝ) : AddCircle (1 : ℝ)),
      ⟨(t : ℝ) * (1 - (t : ℝ)), mul_nonneg t.2.1 (sub_nonneg.mpr t.2.2),
        by nlinarith [t.2.1, t.2.2]⟩) := by
  rfl

/-- Sharpness witness: `annulusBoundaryUTurnArc` is proper relative to `annulusBoundary` yet
boundary-parallel and hence not essential. -/
theorem isProperArc_and_not_isEssentialProperArc_annulusBoundaryUTurnArc :
    IsProperArc annulusBoundary annulusBoundaryUTurnArc ∧
      ¬ IsEssentialProperArc annulusBoundary annulusBoundaryUTurnArc := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hinj : Function.Injective annulusBoundaryUTurnArc := fun t₁ t₂ h ↦ by
    have hm1 : (t₁ : ℝ) / 2 ∈ Set.Ico (0 : ℝ) (0 + 1) :=
      ⟨div_nonneg t₁.2.1 zero_le_two, by linarith [t₁.2.2]⟩
    have hm2 : (t₂ : ℝ) / 2 ∈ Set.Ico (0 : ℝ) (0 + 1) :=
      ⟨div_nonneg t₂.2.1 zero_le_two, by linarith [t₂.2.2]⟩
    exact Subtype.ext (by
      linarith [(AddCircle.coe_eq_coe_iff_of_mem_Ico hm1 hm2).mp (congrArg Prod.fst h)])
  refine ⟨⟨(annulusBoundaryUTurnArc.continuous.isClosedEmbedding hinj).isEmbedding,
    (mem_annulusBoundary_iff _).mpr (Or.inl (show (0 : ℝ) * (1 - 0) = 0 by ring)),
    (mem_annulusBoundary_iff _).mpr (Or.inl (show (1 : ℝ) * (1 - 1) = 0 by ring)),
    fun t ht hbd ↦ by
      rcases (mem_annulusBoundary_iff _).mp hbd with h0 | h1
      · change (t : ℝ) * (1 - (t : ℝ)) = 0 at h0
        rcases mul_eq_zero.mp h0 with h | h <;> linarith [ht.1, ht.2]
      · change (t : ℝ) * (1 - (t : ℝ)) = 1 at h1; nlinarith [sq_nonneg ((t : ℝ) - 1 / 2)]⟩,
    fun hess ↦ hess.2 ⟨⟨fun p ↦ ((((p.2 : ℝ) / 2 : ℝ) : AddCircle (1 : ℝ)),
      ⟨(1 - (p.1 : ℝ)) * ((p.2 : ℝ) * (1 - (p.2 : ℝ))),
        mul_nonneg (sub_nonneg.mpr p.1.2.2) (mul_nonneg p.2.2.1 (sub_nonneg.mpr p.2.2.2)),
        by nlinarith [p.1.2.1, p.1.2.2, p.2.2.1, p.2.2.2,
          mul_nonneg p.2.2.1 (sub_nonneg.mpr p.2.2.2),
          show (p.2 : ℝ) * (1 - (p.2 : ℝ)) ≤ 1 by nlinarith [p.2.2.1, p.2.2.2]]⟩),
      ((AddCircle.continuous_mk' (1 : ℝ)).comp (by fun_prop)).prodMk
        (Continuous.subtype_mk (by fun_prop) _)⟩,
      fun t ↦ Prod.ext rfl (Subtype.ext
        (show (1 - (0 : ℝ)) * ((t : ℝ) * (1 - (t : ℝ))) = (t : ℝ) * (1 - (t : ℝ)) by ring)),
      fun _ ↦ (mem_annulusBoundary_iff _).mpr (Or.inl (show (1 - (1 : ℝ)) * _ = 0 by ring)),
      fun _ ↦ ⟨(mem_annulusBoundary_iff _).mpr (Or.inl (show _ * ((0 : ℝ) * (1 - 0)) = 0 by ring)),
        (mem_annulusBoundary_iff _).mpr (Or.inl (show _ * ((1 : ℝ) * (1 - 1)) = 0 by ring))⟩⟩⟩

/-- Essential proper arc class $\alpha_n \in \mathcal{A}_0(\mathbb{A}, \partial\mathbb{A})$ of
`annulusArc n`. -/
noncomputable def annulusArcClass (n : ℤ) :
    EssentialArcClass CompactAnnulus annulusBoundary :=
  EssentialArcClass.ofArc (annulusArc n) (isEssentialProperArc_annulusArc n)

/-- Definitional unfolding of `TopologicalSpace.annulusArcClass`. -/
theorem annulusArcClass_def (n : ℤ) :
    annulusArcClass n =
      EssentialArcClass.ofArc (annulusArc n) (isEssentialProperArc_annulusArc n) := by
  rfl

private def interpUnit (s a b : I) : I :=
  ⟨(1 - (s : ℝ)) * (a : ℝ) + (s : ℝ) * (b : ℝ),
    add_nonneg (mul_nonneg (sub_nonneg.mpr s.2.2) a.2.1) (mul_nonneg s.2.1 b.2.1),
    by nlinarith [s.2.1, s.2.2, a.2.2, b.2.2]⟩

/-- Injectivity of `annulusArcClass : ℤ → EssentialArcClass CompactAnnulus annulusBoundary`. -/
theorem annulusArcClass_injective : Function.Injective annulusArcClass := by
  intro m n hmn
  change EssentialArcClass.mk (Set.range (annulusArc m)) _ =
    EssentialArcClass.mk (Set.range (annulusArc n)) _ at hmn
  rw [EssentialArcClass.mk_eq_mk_iff] at hmn
  obtain ⟨f, hf, hrange⟩ := hmn
  obtain ⟨Φ, -, hfix, hΦ0, hΦ1⟩ :=
    Homeomorph.isRelIsotopic_iff.mp (Homeomorph.mem_relIsotopyIdentitySubgroup_iff.mp hf)
  let γ : C(I, CompactAnnulus) := (f.1 : C(CompactAnnulus, CompactAnnulus)).comp (annulusArc m)
  have hH₁ : ContinuousMap.HomotopicRel (annulusArc m) γ {(0 : I), 1} :=
    ⟨{ toFun := fun p ↦ (Φ (p.1, annulusArc m p.2)).2
       continuous_toFun := by fun_prop
       map_zero_left := fun t ↦ hΦ0 (annulusArc m t)
       map_one_left := fun t ↦ hΦ1 (annulusArc m t)
       prop' := fun s t ht ↦ by
         rcases ht with rfl | rfl
         · change (Φ (s, annulusArc m 0)).2 = annulusArc m 0
           rw [annulusArc_zero_right, hfix s (0, 0) ((mem_annulusBoundary_iff _).mpr (Or.inl rfl))]
         · change (Φ (s, annulusArc m 1)).2 = annulusArc m 1
           rw [annulusArc_one_right,
             hfix s (0, 1) ((mem_annulusBoundary_iff _).mpr (Or.inr rfl))] }⟩
  have hγ_eq : ∀ t : I, γ t = annulusArc n (γ t).2 := fun t ↦ by
    obtain ⟨u, hu⟩ : γ t ∈ Set.range (annulusArc n) := hrange ▸ ⟨annulusArc m t, ⟨t, rfl⟩, rfl⟩
    have hu2 : u = (γ t).2 := by simpa [annulusArc_apply] using (congrArg Prod.snd hu)
    exact hu2 ▸ hu.symm
  have hγ0 : (γ 0).2 = 0 := by
    have hf0 : f.1 (0, 0) = (0, 0) :=
      (mem_fixingSubgroup_iff _).mp f.2 (0, 0) ((mem_annulusBoundary_iff _).mpr (Or.inl rfl))
    change (f.1 (annulusArc m 0)).2 = 0; rw [annulusArc_zero_right, hf0]
  have hγ1 : (γ 1).2 = 1 := by
    have hf1 : f.1 (0, 1) = (0, 1) :=
      (mem_fixingSubgroup_iff _).mp f.2 (0, 1) ((mem_annulusBoundary_iff _).mpr (Or.inr rfl))
    change (f.1 (annulusArc m 1)).2 = 1; rw [annulusArc_one_right, hf1]
  have hH₂ : ContinuousMap.HomotopicRel γ (annulusArc n) {(0 : I), 1} :=
    ⟨{ toFun := fun p ↦ annulusArc n (interpUnit p.1 (γ p.2).2 p.2)
       continuous_toFun := (annulusArc n).continuous.comp
         (Continuous.subtype_mk (f := fun p : I × I ↦ (1 - (p.1 : ℝ)) * ((γ p.2).2 : ℝ) +
           (p.1 : ℝ) * (p.2 : ℝ)) (by fun_prop) _)
       map_zero_left := fun t ↦ by
         change annulusArc n (interpUnit 0 (γ t).2 t) = γ t
         rw [show interpUnit 0 (γ t).2 t = (γ t).2 from Subtype.ext (by simp [interpUnit]),
           ← hγ_eq t]
       map_one_left := fun t ↦ by
         change annulusArc n (interpUnit 1 (γ t).2 t) = annulusArc n t
         rw [show interpUnit 1 (γ t).2 t = t from Subtype.ext (by simp [interpUnit])]
       prop' := fun s t ht ↦ by
         rcases ht with rfl | rfl
         · change annulusArc n (interpUnit s (γ 0).2 0) = γ 0
           rw [hγ0, show interpUnit s 0 0 = 0 from Subtype.ext (by simp [interpUnit]),
             hγ_eq 0, hγ0]
         · change annulusArc n (interpUnit s (γ 1).2 1) = γ 1
           rw [hγ1, show interpUnit s 1 1 = 1 from Subtype.ext (by
               change (1 - (s : ℝ)) * 1 + (s : ℝ) * 1 = 1; ring), hγ_eq 1, hγ1] }⟩
  exact (annulusArc_homotopicRel_iff m n).mp (hH₁.trans hH₂)

/-- Equivariance of `annulusArcClass` under `[annulusTwist k]`. -/
@[simp, grind =] theorem annulusTwist_mk_smul_annulusArcClass (k n : ℤ) :
    Homeomorph.RelMappingClassGroup.mk (annulusTwist k) • annulusArcClass n =
      annulusArcClass (k + n) := by
  change Homeomorph.RelMappingClassGroup.mk _ • EssentialArcClass.ofArc _ _ =
    EssentialArcClass.ofArc _ _
  rw [EssentialArcClass.smul_ofArc]
  change EssentialArcClass.mk _ _ = EssentialArcClass.mk _ _
  rw [EssentialArcClass.mk_eq_mk_iff]
  have hcomp : ((annulusTwist k).1 : C(CompactAnnulus, CompactAnnulus)).comp (annulusArc n) =
      annulusArc (k + n) :=
    ContinuousMap.ext fun t ↦ congrFun (annulusTwistHomeo_comp_annulusArc k n) t
  rw [hcomp]; exact .refl _ _

/-- Equivariance of `annulusArcClass` under the annular Dehn twist homomorphism. -/
@[grind =] theorem annulusTwistHom_smul_annulusArcClass (k n : ℤ) :
    annulusTwistHom (Multiplicative.ofAdd k) • annulusArcClass n = annulusArcClass (k + n) := by
  simp

/-- Every nontrivial power `k ≠ 0` of the annular Dehn twist acts without fixed points on
spanning arc classes `annulusArcClass n`. -/
theorem annulusTwistHom_smul_annulusArcClass_ne {k : ℤ} (hk : k ≠ 0) (n : ℤ) :
    annulusTwistHom (Multiplicative.ofAdd k) • annulusArcClass n ≠ annulusArcClass n := by
  rw [annulusTwistHom_smul_annulusArcClass, annulusArcClass_injective.ne_iff]; omega

private lemma exists_lift_relIsotopy_comp_annulusArc
    {f : fixingSubgroup (CompactAnnulus ≃ₜ CompactAnnulus) annulusBoundary}
    (hf : f ∈ Homeomorph.relIsotopyIdentitySubgroup CompactAnnulus annulusBoundary) (k c : ℤ) :
    ∃ x : C(I, ℝ), x 0 = (c : ℝ) ∧ x 1 = (c : ℝ) + (k : ℝ) ∧
      ∀ t : I, ((x t : ℝ) : AddCircle (1 : ℝ)) = (f.1 (annulusArc k t)).1 := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  obtain ⟨Φ, -, hfix, hΦ0, hΦ1⟩ :=
    Homeomorph.isRelIsotopic_iff.mp (Homeomorph.mem_relIsotopyIdentitySubgroup_iff.mp hf)
  let H : C(I × I, AddCircle (1 : ℝ)) :=
    ⟨fun p ↦ (Φ (p.1, annulusArc k p.2)).2.1, by fun_prop⟩
  let x₀ : C(I, ℝ) := ⟨fun t ↦ (c : ℝ) + (k : ℝ) * (t : ℝ), by fun_prop⟩
  have hc0 : ((c : ℝ) : AddCircle (1 : ℝ)) = 0 :=
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨c, by simp⟩
  have hH0 : ∀ t : I, H (0, t) = ((x₀ t : ℝ) : AddCircle (1 : ℝ)) := fun t ↦ by
    change (Φ (0, annulusArc k t)).2.1 = (((c : ℝ) + (k : ℝ) * (t : ℝ) : ℝ) : AddCircle (1 : ℝ))
    rw [hΦ0 (annulusArc k t), annulusArc_apply, QuotientAddGroup.mk_add, hc0, zero_add]
    rfl
  have hcov : IsCoveringMap ((↑) : ℝ → AddCircle (1 : ℝ)) :=
    AddCircle.isCoveringMap_coe (𝕜 := ℝ) (p := (1 : ℝ))
  let L : C(I × I, ℝ) := hcov.liftHomotopy H x₀ hH0
  have hL_lifts : ∀ p : I × I, ((L p : ℝ) : AddCircle (1 : ℝ)) = H p :=
    fun p ↦ congrFun (hcov.liftHomotopy_lifts H x₀ hH0) p
  have hL0 : ∀ s : I, L (s, 0) = L (0, 0) := fun s ↦ by
    refine hcov.const_of_comp (L.continuous.comp (continuous_id.prodMk continuous_const))
      (fun s₁ s₂ ↦ ?_) s 0
    have h₁ : ((L (s₁, 0) : ℝ) : AddCircle (1 : ℝ)) = (Φ (s₁, annulusArc k 0)).2.1 :=
      hL_lifts (s₁, 0)
    have h₂ : ((L (s₂, 0) : ℝ) : AddCircle (1 : ℝ)) = (Φ (s₂, annulusArc k 0)).2.1 :=
      hL_lifts (s₂, 0)
    rw [annulusArc_zero_right, hfix s₁ (0, 0) ((mem_annulusBoundary_iff _).mpr (Or.inl rfl))] at h₁
    rw [annulusArc_zero_right, hfix s₂ (0, 0) ((mem_annulusBoundary_iff _).mpr (Or.inl rfl))] at h₂
    exact h₁.trans h₂.symm
  have hL1 : ∀ s : I, L (s, 1) = L (0, 1) := fun s ↦ by
    refine hcov.const_of_comp (L.continuous.comp (continuous_id.prodMk continuous_const))
      (fun s₁ s₂ ↦ ?_) s 0
    have h₁ : ((L (s₁, 1) : ℝ) : AddCircle (1 : ℝ)) = (Φ (s₁, annulusArc k 1)).2.1 :=
      hL_lifts (s₁, 1)
    have h₂ : ((L (s₂, 1) : ℝ) : AddCircle (1 : ℝ)) = (Φ (s₂, annulusArc k 1)).2.1 :=
      hL_lifts (s₂, 1)
    rw [annulusArc_one_right, hfix s₁ (0, 1) ((mem_annulusBoundary_iff _).mpr (Or.inr rfl))] at h₁
    rw [annulusArc_one_right, hfix s₂ (0, 1) ((mem_annulusBoundary_iff _).mpr (Or.inr rfl))] at h₂
    exact h₁.trans h₂.symm
  refine ⟨⟨fun t ↦ L (1, t), L.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    ?_, ?_, fun t ↦ ?_⟩
  · change L (1, 0) = (c : ℝ)
    rw [hL0 1, hcov.liftHomotopy_zero]; dsimp only [x₀]; simp
  · change L (1, 1) = (c : ℝ) + (k : ℝ)
    rw [hL1 1, hcov.liftHomotopy_zero]; dsimp only [x₀]; simp
  · exact (hL_lifts (1, t)).trans (congrArg Prod.fst (hΦ1 (annulusArc k t)))

private lemma continuousOn_Icc_avoid_bounds {f : I → ℝ} (hf : Continuous f) {a b : ℝ}
    (h0 : a < f 0 ∧ f 0 < b) (hne : ∀ t : I, f t ≠ a ∧ f t ≠ b) : a < f 1 ∧ f 1 < b := by
  refine ⟨?_, ?_⟩
  · by_contra hle; push Not at hle
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc' (zero_le_one' I) hf.continuousOn
      (show a ∈ Set.Icc (f 1) (f 0) from ⟨hle, h0.1.le⟩)
    exact (hne t).1 ht
  · by_contra hle; push Not at hle
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (zero_le_one' I) hf.continuousOn
      (show b ∈ Set.Icc (f 0) (f 1) from ⟨h0.2.le, hle⟩)
    exact (hne t).2 ht

private lemma not_adj_arcGraph_annulusArcClass_of_add_two_le {m n : ℤ} (hmn : n + 2 ≤ m) :
    ¬ (arcGraph CompactAnnulus annulusBoundary).Adj (annulusArcClass m) (annulusArcClass n) := by
  intro hadj
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  rw [arcGraph_adj, arcIntersectionNum_eq_zero_iff] at hadj
  obtain ⟨-, C₁, h₁, C₂, h₂, hC₁, hC₂, hdisj⟩ := hadj
  have hC₁' : EssentialArcClass.mk (Set.range (annulusArc m))
      (isEssentialProperArcSet_iff.mpr ⟨annulusArc m, isEssentialProperArc_annulusArc m, rfl⟩) =
      EssentialArcClass.mk C₁ h₁ := hC₁.symm
  have hC₂' : EssentialArcClass.mk (Set.range (annulusArc n))
      (isEssentialProperArcSet_iff.mpr ⟨annulusArc n, isEssentialProperArc_annulusArc n, rfl⟩) =
      EssentialArcClass.mk C₂ h₂ := hC₂.symm
  rw [EssentialArcClass.mk_eq_mk_iff] at hC₁' hC₂'
  obtain ⟨f₁, hf₁, rfl⟩ := hC₁'
  obtain ⟨f₂, hf₂, rfl⟩ := hC₂'
  let γ₁ : C(I, CompactAnnulus) := (f₁.1 : C(CompactAnnulus, CompactAnnulus)).comp (annulusArc m)
  let γ₂ : C(I, CompactAnnulus) := (f₂.1 : C(CompactAnnulus, CompactAnnulus)).comp (annulusArc n)
  obtain ⟨x₁, hx₁0, hx₁1, hx₁_coe⟩ := exists_lift_relIsotopy_comp_annulusArc hf₁ m 0
  obtain ⟨x₂, hx₂0, hx₂1, hx₂_coe⟩ := exists_lift_relIsotopy_comp_annulusArc hf₂ n 1
  have hγ₁0 : γ₁ 0 = (0, 0) := by
    change f₁.1 (annulusArc m 0) = (0, 0)
    rw [annulusArc_zero_right]
    exact (mem_fixingSubgroup_iff _).mp f₁.2 (0, 0) ((mem_annulusBoundary_iff _).mpr (Or.inl rfl))
  have hγ₁1 : γ₁ 1 = (0, 1) := by
    change f₁.1 (annulusArc m 1) = (0, 1)
    rw [annulusArc_one_right]
    exact (mem_fixingSubgroup_iff _).mp f₁.2 (0, 1) ((mem_annulusBoundary_iff _).mpr (Or.inr rfl))
  have hγ₂0 : γ₂ 0 = (0, 0) := by
    change f₂.1 (annulusArc n 0) = (0, 0)
    rw [annulusArc_zero_right]
    exact (mem_fixingSubgroup_iff _).mp f₂.2 (0, 0) ((mem_annulusBoundary_iff _).mpr (Or.inl rfl))
  have hγ₂1 : γ₂ 1 = (0, 1) := by
    change f₂.1 (annulusArc n 1) = (0, 1)
    rw [annulusArc_one_right]
    exact (mem_fixingSubgroup_iff _).mp f₂.2 (0, 1) ((mem_annulusBoundary_iff _).mpr (Or.inr rfl))
  have hnotbd₁ : ∀ s : I, (s : ℝ) ∈ Set.Ioo 0 1 → γ₁ s ∉ annulusBoundary := fun s hs hmem ↦ by
    have ha := (isProperArc_annulusArc m).2.2.2 s hs
    rw [← EssentialArcClass.image_eq_self_of_fixing f₁] at hmem
    obtain ⟨p, hp, hpeq⟩ := hmem
    exact ha (f₁.1.injective hpeq ▸ hp)
  have hnotbd₂ : ∀ t : I, (t : ℝ) ∈ Set.Ioo 0 1 → γ₂ t ∉ annulusBoundary := fun t ht hmem ↦ by
    have ha := (isProperArc_annulusArc n).2.2.2 t ht
    rw [← EssentialArcClass.image_eq_self_of_fixing f₂] at hmem
    obtain ⟨p, hp, hpeq⟩ := hmem
    exact ha (f₂.1.injective hpeq ▸ hp)
  have hIoo₁ : ∀ s : I, (s : ℝ) ∈ Set.Ioo 0 1 → 0 < (γ₁ s).2.1 ∧ (γ₁ s).2.1 < 1 := fun s hs ↦ by
    have hbd := hnotbd₁ s hs
    rw [mem_annulusBoundary_iff, not_or] at hbd
    exact ⟨lt_of_le_of_ne (γ₁ s).2.2.1 (Ne.symm hbd.1), lt_of_le_of_ne (γ₁ s).2.2.2 hbd.2⟩
  have hIoo₂ : ∀ t : I, (t : ℝ) ∈ Set.Ioo 0 1 → 0 < (γ₂ t).2.1 ∧ (γ₂ t).2.1 < 1 := fun t ht ↦ by
    have hbd := hnotbd₂ t ht
    rw [mem_annulusBoundary_iff, not_or] at hbd
    exact ⟨lt_of_le_of_ne (γ₂ t).2.2.1 (Ne.symm hbd.1), lt_of_le_of_ne (γ₂ t).2.2.2 hbd.2⟩
  let u : I × I → ℝ := fun p ↦ x₁ p.1 - x₂ p.2
  let v : I × I → ℝ := fun p ↦ (γ₁ p.1).2.1 - (γ₂ p.2).2.1
  let z : I × I → ℂ := fun p ↦ (u p : ℂ) + (v p : ℂ) * Complex.I
  have hu_cont : Continuous u := (x₁.continuous.comp continuous_fst).sub
    (x₂.continuous.comp continuous_snd)
  have hv_cont : Continuous v :=
    (continuous_subtype_val.comp (continuous_snd.comp (γ₁.continuous.comp continuous_fst))).sub
      (continuous_subtype_val.comp (continuous_snd.comp (γ₂.continuous.comp continuous_snd)))
  have hz_cont : Continuous z := (Complex.continuous_ofReal.comp hu_cont).add
    ((Complex.continuous_ofReal.comp hv_cont).mul continuous_const)
  have hz_ne : ∀ p : I × I, z p ≠ 0 := fun ⟨s, t⟩ hz0 ↦ by
    have hu0 : u (s, t) = 0 := by
      have hre := congrArg Complex.re hz0
      simpa [z] using hre
    have hv0 : v (s, t) = 0 := by
      have him := congrArg Complex.im hz0
      simpa [z] using him
    have hx_eq : x₁ s = x₂ t := sub_eq_zero.mp hu0
    have hy_eq : (γ₁ s).2.1 = (γ₂ t).2.1 := sub_eq_zero.mp hv0
    have hγ_eq : γ₁ s = γ₂ t := Prod.ext
      ((hx₁_coe s).symm.trans ((congrArg ((↑) : ℝ → AddCircle (1 : ℝ)) hx_eq).trans (hx₂_coe t)))
      (Subtype.ext hy_eq)
    rcases eq_or_ne s 0 with rfl | hs0
    · have ht0 : (γ₂ t).2.1 = 0 := by rw [← hy_eq, hγ₁0]; rfl
      rcases eq_or_ne t 0 with rfl | ht_ne0
      · have h_u00 : u (0, 0) = -1 := by
          dsimp only [u]; rw [hx₁0, hx₂0]; norm_num
        linarith
      · rcases eq_or_ne t 1 with rfl | ht_ne1
        · rw [hγ₂1] at ht0; norm_num at ht0
        · have htIoo : (t : ℝ) ∈ Set.Ioo 0 1 :=
            ⟨lt_of_le_of_ne t.2.1 (fun h ↦ ht_ne0 (Subtype.ext h.symm)),
              lt_of_le_of_ne t.2.2 (fun h ↦ ht_ne1 (Subtype.ext h))⟩
          linarith [(hIoo₂ t htIoo).1]
    · rcases eq_or_ne s 1 with rfl | hs1
      · have ht1 : (γ₂ t).2.1 = 1 := by rw [← hy_eq, hγ₁1]; rfl
        rcases eq_or_ne t 1 with rfl | ht_ne1
        · have h_u11 : u (1, 1) = (m : ℝ) - (1 + (n : ℝ)) := by
            dsimp only [u]; rw [hx₁1, hx₂1]; ring
          have hge1 : (1 : ℝ) ≤ (m : ℝ) - (1 + (n : ℝ)) := by
            exact_mod_cast (by omega : 1 ≤ m - (1 + n))
          linarith
        · rcases eq_or_ne t 0 with rfl | ht_ne0
          · rw [hγ₂0] at ht1; norm_num at ht1
          · have htIoo : (t : ℝ) ∈ Set.Ioo 0 1 :=
              ⟨lt_of_le_of_ne t.2.1 (fun h ↦ ht_ne0 (Subtype.ext h.symm)),
                lt_of_le_of_ne t.2.2 (fun h ↦ ht_ne1 (Subtype.ext h))⟩
            linarith [(hIoo₂ t htIoo).2]
      · have hsIoo : (s : ℝ) ∈ Set.Ioo 0 1 :=
          ⟨lt_of_le_of_ne s.2.1 (fun h ↦ hs0 (Subtype.ext h.symm)),
            lt_of_le_of_ne s.2.2 (fun h ↦ hs1 (Subtype.ext h))⟩
        have hy_s := hIoo₁ s hsIoo
        have ht_ne0 : t ≠ 0 := by
          rintro rfl; rw [hγ₂0] at hy_eq; change (γ₁ s).2.1 = 0 at hy_eq; linarith [hy_s.1]
        have ht_ne1 : t ≠ 1 := by
          rintro rfl; rw [hγ₂1] at hy_eq; change (γ₁ s).2.1 = 1 at hy_eq; linarith [hy_s.2]
        have htIoo : (t : ℝ) ∈ Set.Ioo 0 1 :=
          ⟨lt_of_le_of_ne t.2.1 (fun h ↦ ht_ne0 (Subtype.ext h.symm)),
            lt_of_le_of_ne t.2.2 (fun h ↦ ht_ne1 (Subtype.ext h))⟩
        have hmem1 : γ₁ s ∈ ((f₁ : CompactAnnulus ≃ₜ CompactAnnulus) '' Set.range (annulusArc m)) \
            annulusBoundary := ⟨⟨annulusArc m s, ⟨s, rfl⟩, rfl⟩, hnotbd₁ s hsIoo⟩
        have hmem2 : γ₂ t ∈ ((f₂ : CompactAnnulus ≃ₜ CompactAnnulus) '' Set.range (annulusArc n)) \
            annulusBoundary := ⟨⟨annulusArc n t, ⟨t, rfl⟩, rfl⟩, hnotbd₂ t htIoo⟩
        exact Set.disjoint_left.mp hdisj hmem1 (hγ_eq ▸ hmem2)
  let c : C(I × I, Circle) :=
    ⟨fun p ↦ ⟨z p / (‖z p‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr (hz_ne p))])⟩,
      Continuous.subtype_mk (hz_cont.div (Complex.continuous_ofReal.comp hz_cont.norm)
        fun p ↦ Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hz_ne p))) _⟩
  let H : C(I × I, AddCircle (1 : ℝ)) :=
    (⟨_, (AddCircle.homeomorphCircle one_ne_zero).symm.continuous⟩ :
      C(Circle, AddCircle (1 : ℝ))).comp c
  have hcov : IsCoveringMap ((↑) : ℝ → AddCircle (1 : ℝ)) :=
    AddCircle.isCoveringMap_coe (𝕜 := ℝ) (p := (1 : ℝ))
  have h00_H : H (0, 0) = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
    have hc00 : c (0, 0) = -1 := by
      ext
      have hu00 : u (0, 0) = -1 := by dsimp only [u]; rw [hx₁0, hx₂0]; norm_num
      have hv00 : v (0, 0) = 0 := by dsimp only [v]; rw [hγ₁0, hγ₂0]; norm_num
      have hz00 : z (0, 0) = -1 := by
        apply Complex.ext <;> simp [z, hu00, hv00]
      change (z (0, 0) / (‖z (0, 0)‖ : ℂ)) = -(1 : ℂ)
      rw [hz00, norm_neg, norm_one, Complex.ofReal_one, div_one]
    dsimp only [H]; rw [ContinuousMap.comp_apply, ContinuousMap.coe_mk, hc00]
    rw [Homeomorph.symm_apply_eq, AddCircle.homeomorphCircle_apply,
      AddCircle.toCircle_half_period one_ne_zero]
  let H_left : C(I, AddCircle (1 : ℝ)) :=
    H.comp ((ContinuousMap.const I (0 : I)).prodMk (ContinuousMap.id I))
  have h00_left : H_left 0 = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := h00_H
  let f₀ : C(I, ℝ) := hcov.liftPath H_left (1 / 2) h00_left
  have hf₀_lifts : ∀ t : I, H (0, t) = ((f₀ t : ℝ) : AddCircle (1 : ℝ)) := fun t ↦
    (congrFun (hcov.liftPath_lifts H_left (1 / 2) h00_left) t).symm
  let F : C(I × I, ℝ) := hcov.liftHomotopy H f₀ hf₀_lifts
  have hF_lifts : ∀ p : I × I, ((F p : ℝ) : AddCircle (1 : ℝ)) = H p :=
    fun p ↦ congrFun (hcov.liftHomotopy_lifts H f₀ hf₀_lifts) p
  have hF00 : F (0, 0) = 1 / 2 := by
    rw [hcov.liftHomotopy_zero]; exact hcov.liftPath_zero H_left (1 / 2) h00_left
  have hc_im_eq : ∀ p : I × I, (c p : ℂ).im = v p / ‖z p‖ := fun p ↦ by
    change (z p / (‖z p‖ : ℂ)).im = v p / ‖z p‖
    rw [Complex.div_ofReal_im]; simp [z]
  have h_avoid_neg_I : ∀ p : I × I, 0 ≤ v p →
      ((F p : ℝ) : AddCircle (1 : ℝ)) ≠ ((-1 / 4 : ℝ) : AddCircle (1 : ℝ)) := fun p hv hp ↦ by
    have him : 0 ≤ (c p : ℂ).im := by rw [hc_im_eq]; exact div_nonneg hv (norm_nonneg _)
    have hH : H p = ((-1 / 4 : ℝ) : AddCircle (1 : ℝ)) := (hF_lifts p).symm.trans hp
    have hc_eq : c p = AddCircle.toCircle ((-1 / 4 : ℝ) : AddCircle (1 : ℝ)) := by
      rw [← AddCircle.homeomorphCircle_apply one_ne_zero]
      exact (AddCircle.homeomorphCircle one_ne_zero).symm_apply_eq.mp hH
    have hsin : (c p : ℂ).im = -1 := by
      rw [hc_eq, AddCircle.im_toCircle_coe]
      rw [show (2 * Real.pi / 1 * (-1 / 4 : ℝ)) = -(Real.pi / 2) by ring, Real.sin_neg,
        Real.sin_pi_div_two]
    linarith
  have h_avoid_pos_I : ∀ p : I × I, v p ≤ 0 →
      ((F p : ℝ) : AddCircle (1 : ℝ)) ≠ ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) := fun p hv hp ↦ by
    have him : (c p : ℂ).im ≤ 0 := by
      rw [hc_im_eq]; exact div_nonpos_of_nonpos_of_nonneg hv (norm_nonneg _)
    have hH : H p = ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) := (hF_lifts p).symm.trans hp
    have hc_eq : c p = AddCircle.toCircle ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) := by
      rw [← AddCircle.homeomorphCircle_apply one_ne_zero]
      exact (AddCircle.homeomorphCircle one_ne_zero).symm_apply_eq.mp hH
    have hsin : (c p : ℂ).im = 1 := by
      rw [hc_eq, AddCircle.im_toCircle_coe]
      rw [show (2 * Real.pi / 1 * (1 / 4 : ℝ)) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    linarith
  have h34_coe : ((3 / 4 : ℝ) : AddCircle (1 : ℝ)) = ((-1 / 4 : ℝ) : AddCircle (1 : ℝ)) := by
    rw [show (3 / 4 : ℝ) = 1 + (-1 / 4 : ℝ) by norm_num, QuotientAddGroup.mk_add,
      (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨1, by simp⟩, zero_add]
  have h54_coe : ((5 / 4 : ℝ) : AddCircle (1 : ℝ)) = ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) := by
    rw [show (5 / 4 : ℝ) = 1 + (1 / 4 : ℝ) by norm_num, QuotientAddGroup.mk_add,
      (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨1, by simp⟩, zero_add]
  have h_avoid_bot_edge : ∀ s : I, F (s, 0) ≠ -1 / 4 ∧ F (s, 0) ≠ 3 / 4 := fun s ↦ by
    have hv : 0 ≤ v (s, 0) := by
      dsimp only [v]; rw [hγ₂0]; exact sub_nonneg.mpr (γ₁ s).2.2.1
    exact ⟨fun h ↦ h_avoid_neg_I (s, 0) hv (by rw [h]),
      fun h ↦ h_avoid_neg_I (s, 0) hv (by rw [h, h34_coe])⟩
  have h_avoid_right_edge : ∀ t : I, F (1, t) ≠ -1 / 4 ∧ F (1, t) ≠ 3 / 4 := fun t ↦ by
    have hv : 0 ≤ v (1, t) := by dsimp only [v]; rw [hγ₁1]; exact sub_nonneg.mpr (γ₂ t).2.2.2
    exact ⟨fun h ↦ h_avoid_neg_I (1, t) hv (by rw [h]),
      fun h ↦ h_avoid_neg_I (1, t) hv (by rw [h, h34_coe])⟩
  have h_avoid_left_edge : ∀ t : I, F (0, t) ≠ 1 / 4 ∧ F (0, t) ≠ 5 / 4 := fun t ↦ by
    have hv : v (0, t) ≤ 0 := by dsimp only [v]; rw [hγ₁0]; exact sub_nonpos.mpr (γ₂ t).2.2.1
    exact ⟨fun h ↦ h_avoid_pos_I (0, t) hv (by rw [h]),
      fun h ↦ h_avoid_pos_I (0, t) hv (by rw [h, h54_coe])⟩
  have h_avoid_top_edge : ∀ s : I, F (s, 1) ≠ 1 / 4 ∧ F (s, 1) ≠ 5 / 4 := fun s ↦ by
    have hv : v (s, 1) ≤ 0 := by dsimp only [v]; rw [hγ₂1]; exact sub_nonpos.mpr (γ₁ s).2.2.2
    exact ⟨fun h ↦ h_avoid_pos_I (s, 1) hv (by rw [h]),
      fun h ↦ h_avoid_pos_I (s, 1) hv (by rw [h, h54_coe])⟩
  have hF10 : -1 / 4 < F (1, 0) ∧ F (1, 0) < 3 / 4 :=
    continuousOn_Icc_avoid_bounds (F.continuous.comp (continuous_id.prodMk continuous_const))
      (by dsimp only [Function.comp_apply, id_eq]; rw [hF00]; constructor <;> norm_num)
      h_avoid_bot_edge
  have hF11_bot : -1 / 4 < F (1, 1) ∧ F (1, 1) < 3 / 4 :=
    continuousOn_Icc_avoid_bounds (F.continuous.comp (continuous_const.prodMk continuous_id))
      hF10 h_avoid_right_edge
  have hF01 : 1 / 4 < F (0, 1) ∧ F (0, 1) < 5 / 4 :=
    continuousOn_Icc_avoid_bounds (F.continuous.comp (continuous_const.prodMk continuous_id))
      (by dsimp only [Function.comp_apply, id_eq]; rw [hF00]; constructor <;> norm_num)
      h_avoid_left_edge
  have hF11_top : 1 / 4 < F (1, 1) ∧ F (1, 1) < 5 / 4 :=
    continuousOn_Icc_avoid_bounds (F.continuous.comp (continuous_id.prodMk continuous_const))
      hF01 h_avoid_top_edge
  have hH11 : H (1, 1) = 0 := by
    have hc11 : c (1, 1) = 1 := by
      ext
      have hu11 : 0 < u (1, 1) := by
        have hpos : (1 : ℝ) ≤ (m : ℝ) - (1 + (n : ℝ)) := by
          exact_mod_cast (by omega : 1 ≤ m - (1 + n))
        dsimp only [u]; rw [hx₁1, hx₂1]; push_cast; linarith
      have hv11 : v (1, 1) = 0 := by dsimp only [v]; rw [hγ₁1, hγ₂1]; norm_num
      have hz11 : z (1, 1) = (u (1, 1) : ℂ) := Complex.ext (by simp [z]) (by simp [z, hv11])
      have hnorm : ‖z (1, 1)‖ = u (1, 1) := by
        rw [hz11, Complex.norm_real, Real.norm_of_nonneg hu11.le]
      change z (1, 1) / (‖z (1, 1)‖ : ℂ) = (1 : ℂ)
      rw [hnorm, hz11, div_self (Complex.ofReal_ne_zero.mpr hu11.ne')]
    dsimp only [H]
    rw [ContinuousMap.comp_apply, ContinuousMap.coe_mk, hc11, AddCircle.homeomorphCircle_symm_one]
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp ((hF_lifts (1, 1)).trans hH11)
  rw [zsmul_one] at hk
  have hk_bounds : 1 / 4 < (k : ℝ) ∧ (k : ℝ) < 3 / 4 := ⟨hk ▸ hF11_top.1, hk ▸ hF11_bot.2⟩
  rcases le_or_gt k 0 with hk0 | hk1
  · have : (k : ℝ) ≤ 0 := Int.cast_nonpos.mpr hk0; linarith
  · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ k)
    linarith

/-- Graph homomorphism `annulusArcGraph →g arcGraph CompactAnnulus annulusBoundary` sending
`annulusArc n` to `annulusArcClass n`. -/
noncomputable def annulusArcGraphHom :
    annulusArcGraph →g arcGraph CompactAnnulus annulusBoundary where
  toFun α := annulusArcClass (annulusArcGraphIso α)
  map_rel' {α₁ α₂} hadj := by
    obtain ⟨n, hn⟩ := α₁.2; obtain ⟨m, hm⟩ := α₂.2
    have hα₁ : α₁ = ⟨annulusArc n, ⟨n, rfl⟩⟩ := Subtype.ext hn.symm
    have hα₂ : α₂ = ⟨annulusArc m, ⟨m, rfl⟩⟩ := Subtype.ext hm.symm
    subst hα₁ hα₂
    rw [annulusArcGraphIso_apply_annulusArc, annulusArcGraphIso_apply_annulusArc, arcGraph_adj,
      annulusArcClass_injective.ne_iff]
    rw [annulusArcGraph_adj_iff] at hadj
    refine ⟨fun hnm ↦ hadj.1 (hnm ▸ rfl), (arcIntersectionNum_eq_zero_iff _ _).mpr
      ⟨Set.range (annulusArc n),
        isEssentialProperArcSet_iff.mpr ⟨annulusArc n, isEssentialProperArc_annulusArc n, rfl⟩,
        Set.range (annulusArc m),
        isEssentialProperArcSet_iff.mpr ⟨annulusArc m, isEssentialProperArc_annulusArc m, rfl⟩,
        rfl, rfl, ?_⟩⟩
    rw [(isProperArc_annulusArc n).range_sdiff_eq_image_Ioo,
      (isProperArc_annulusArc m).range_sdiff_eq_image_Ioo]
    exact hadj.2

/-- Pointwise evaluation of `TopologicalSpace.annulusArcGraphHom`. -/
@[simp, grind =] theorem annulusArcGraphHom_apply (α : Set.range annulusArc) :
    annulusArcGraphHom α = annulusArcClass (annulusArcGraphIso α) := by
  rfl

/-- Injectivity of `annulusArcGraphHom`. -/
theorem annulusArcGraphHom_injective : Function.Injective annulusArcGraphHom :=
  fun _ _ h ↦ annulusArcGraphIso.toEquiv.injective (annulusArcClass_injective h)

/-- Genuine simple-graph embedding
`annulusArcGraph ↪g arcGraph CompactAnnulus annulusBoundary` sending `annulusArc n` to
`annulusArcClass n`. -/
noncomputable def annulusArcGraphEmb :
    annulusArcGraph ↪g arcGraph CompactAnnulus annulusBoundary where
  toEmbedding := ⟨annulusArcGraphHom, annulusArcGraphHom_injective⟩
  map_rel_iff' {α₁ α₂} := by
    refine ⟨fun hadj ↦ ?_, fun hadj ↦ annulusArcGraphHom.map_rel hadj⟩
    obtain ⟨m, hm⟩ := α₁.2; obtain ⟨n, hn⟩ := α₂.2
    have hα₁ : α₁ = ⟨annulusArc m, ⟨m, rfl⟩⟩ := Subtype.ext hm.symm
    have hα₂ : α₂ = ⟨annulusArc n, ⟨n, rfl⟩⟩ := Subtype.ext hn.symm
    subst hα₁ hα₂
    change (arcGraph CompactAnnulus annulusBoundary).Adj
      (annulusArcGraphHom ⟨annulusArc m, ⟨m, rfl⟩⟩)
      (annulusArcGraphHom ⟨annulusArc n, ⟨n, rfl⟩⟩) at hadj
    rw [annulusArcGraphHom_apply, annulusArcGraphHom_apply, annulusArcGraphIso_apply_annulusArc,
      annulusArcGraphIso_apply_annulusArc] at hadj
    by_contra hnot
    rw [annulusArcGraph_adj_iff, disjoint_image_Ioo_annulusArc_iff] at hnot
    have hne : m ≠ n := fun heq ↦ by subst heq; exact hadj.ne rfl
    have hnatAbs : (m - n).natAbs ≠ 1 := fun h1 ↦
      hnot ⟨fun heq ↦ hne (annulusArc_injective (congrArg Subtype.val heq)), h1⟩
    rcases le_or_gt m n with hle | hgt
    · have hn_ge : m + 2 ≤ n := by omega
      exact not_adj_arcGraph_annulusArcClass_of_add_two_le hn_ge hadj.symm
    · have hm_ge : n + 2 ≤ m := by omega
      exact not_adj_arcGraph_annulusArcClass_of_add_two_le hm_ge hadj

/-- Pointwise evaluation of `TopologicalSpace.annulusArcGraphEmb`. -/
@[simp, grind =] theorem annulusArcGraphEmb_apply (α : Set.range annulusArc) :
    annulusArcGraphEmb α = annulusArcClass (annulusArcGraphIso α) := by
  rfl

end AnnulusWitnesses
end TopologicalSpace
