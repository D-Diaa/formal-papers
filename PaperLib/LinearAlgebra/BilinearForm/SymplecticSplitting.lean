module

public import PaperLib.LinearAlgebra.BilinearForm.CotangentLagrangian
public import PaperLib.LinearAlgebra.BilinearForm.Adjoint
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.LinearAlgebra.BilinearForm.LagrangianBasis
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Symplectic Submodules, Isotropic Complements, and Adjoint Splittings

For a bilinear form `B : LinearMap.BilinForm R M`, a submodule `W ≤ M` is *symplectic* (or
*nondegenerate*) when `Disjoint W (B.orthogonal W)`. This module develops:

1. The general predicate `LinearMap.BilinForm.IsSymplecticSubmodule` with invariance under
   `IsometryEquiv`, equivalence with `(B.restrict W).Nondegenerate` for reflexive forms,
   finite-dimensional equivalence with `IsCompl W (B.orthogonal W)`, and orthogonal-sum closure.
2. Radical–symplectic splittings for arbitrary submodules `W` of a reflexive bilinear space: the
   radical `W ⊓ B.orthogonal W` is isotropic and equals `(LinearMap.ker (B.restrict W)).map
   W.subtype`, while every complement `S ≤ W` of the radical inside `W` is symplectic and splits
   orthogonally in finite dimension.
3. Characteristic-free isotropic dual-partner construction
   (`IsAlt.exists_isIsotropic_compl_of_isIsotropic`) and the canonical four-summand orthogonal
   decomposition (`IsAlt.exists_symplectic_isotropic_decomp`) of a finite-dimensional nondegenerate
   alternating space relative to any subspace `W`, with `IsCompl`/`DirectSum.IsInternal` bridges.
4. Adjoint splitting of `Module.End R M` into `B.selfAdjointSubmodule` and `B.skewAdjointSubmodule`
   when `2` is invertible and `B` is a symmetric or skew-symmetric perfect pairing, together with
   inverse-flat uniqueness `apply_toDual_symm` for `B.toDual`.
5. Explicit `[Nontrivial]` positive and negative witnesses separating symplectic submodules from
   isotropic ones and certifying nontrivial self-adjoint and skew-adjoint components.

## Main declarations

- `IsSymplecticSubmodule`, `isSymplecticSubmodule_def`, `isSymplecticSubmodule_iff`,
  `IsometryEquiv.isSymplecticSubmodule_map_iff`, `isSymplecticSubmodule_iff_nondegenerate_restrict`,
  `isSymplecticSubmodule_iff_isCompl_orthogonal`, `isSymplecticSubmodule_sup`:
  symplectic-submodule predicate, normal forms, isometric invariance, nondegeneracy and
  orthogonal-complement characterizations, and stability under orthogonal sums.
- `isIsotropic_inf_orthogonal`, `ker_restrict_map_eq_inf_orthogonal`,
  `IsRefl.isSymplecticSubmodule_compl_of_inf_orthogonal`,
  `IsRefl.nondegenerate_restrict_compl_of_inf_orthogonal`,
  `IsRefl.isCompl_orthogonal_compl_of_inf_orthogonal`,
  `IsRefl.nondegenerate_restrict_orthogonal_compl_of_inf_orthogonal`, `exists_compl_inf_orthogonal`:
  radical isotropy, kernel identification, and symplectic properties of radical complements.
- `isInternal_finTwo_iff_isCompl`, `isInternal_finThree_of_isCompl`,
  `isInternal_finFour_of_isCompl`, `IsometryEquiv.prodRestrictOfIsCompl`:
  convenience bridges between `IsCompl`, `DirectSum.IsInternal`, and orthogonal product isometries.
- `IsAlt.exists_isIsotropic_compl_of_isIsotropic`, `IsAlt.exists_symplectic_isotropic_decomp`:
  characteristic-free dual isotropic complement (with `R' ≃ₗ[K] Module.Dual K R` via `B`) and
  canonical orthogonal decomposition `V = S ⊕ (R ⊕ R') ⊕ T` adapted to `W = S ⊕ R` with
  `B.orthogonal W = R ⊕ T`.
- `apply_toDual_symm`, `eq_toDual_symm_iff`, `selfAdjointPart`, `skewAdjointPart`,
  `mem_selfAdjointSubmodule_iff_leftAdjoint_eq`, `mem_skewAdjointSubmodule_iff_leftAdjoint_eq`,
  `selfAdjointPart_mem_selfAdjointSubmodule`, `skewAdjointPart_mem_skewAdjointSubmodule`,
  `selfAdjointPart_add_skewAdjointPart`, `isCompl_selfAdjointSubmodule_skewAdjointSubmodule`,
  `selfAdjointSkewAdjointEquiv`:
  inverse-flat uniqueness and canonical splitting of `Module.End R M` into self-adjoint and
  skew-adjoint endomorphisms.
- `exists_isSymplecticSubmodule_and_not_isSymplecticSubmodule`,
  `exists_selfAdjointPart_ne_zero_and_skewAdjointPart_ne_zero`:
  nontrivial positive and negative separation witnesses.
-/

@[expose] public section

namespace LinearMap.BilinForm

open LinearMap (BilinForm)
open Module Submodule PaperLib.LinearMap.BilinForm

/-! ### Part 1: Symplectic Submodules -/

section SymplecticSemiring

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
variable {B : BilinForm R M} {W U : Submodule R M}

/-- A submodule `W` of a bilinear space `(M, B)` is *symplectic* (or *nondegenerate*) if it meets
its orthogonal complement trivially: `Disjoint W (B.orthogonal W)`. -/
def IsSymplecticSubmodule (B : BilinForm R M) (W : Submodule R M) : Prop :=
  Disjoint W (B.orthogonal W)

/-- Definitional equality unfolding `LinearMap.BilinForm.IsSymplecticSubmodule`. -/
lemma isSymplecticSubmodule_def (B : BilinForm R M) (W : Submodule R M) :
    B.IsSymplecticSubmodule W = Disjoint W (B.orthogonal W) := rfl

/-- Normal-form characterization of `IsSymplecticSubmodule` via `Disjoint W (B.orthogonal W)`. -/
@[simp, grind =]
lemma isSymplecticSubmodule_iff : B.IsSymplecticSubmodule W ↔ Disjoint W (B.orthogonal W) :=
  Iff.rfl

/-- `W` is symplectic if and only if its radical `W ⊓ B.orthogonal W` is `⊥`. -/
lemma isSymplecticSubmodule_iff_inf_eq_bot :
    B.IsSymplecticSubmodule W ↔ W ⊓ B.orthogonal W = ⊥ :=
  disjoint_iff

/-- A submodule that is both isotropic and symplectic must be `⊥`. -/
lemma IsIsotropic.eq_bot_of_isSymplecticSubmodule (hiso : IsIsotropic B W)
    (hsymp : B.IsSymplecticSubmodule W) : W = ⊥ :=
  disjoint_self.mp (hsymp.mono_right (isIsotropic_iff_le.mp hiso))

/-- The zero submodule is symplectic for every bilinear form. -/
lemma isSymplecticSubmodule_bot (B : BilinForm R M) : B.IsSymplecticSubmodule ⊥ := by simp

/-- The ambient module `⊤` is symplectic if and only if `B` is right-separating. -/
lemma isSymplecticSubmodule_top_iff_separatingRight :
    B.IsSymplecticSubmodule ⊤ ↔ B.SeparatingRight := by
  rw [isSymplecticSubmodule_iff, top_disjoint, Submodule.eq_bot_iff]
  refine ⟨fun h x hx ↦ h x (mem_orthogonal_iff.mpr fun y _ ↦ hx y), fun h x hx ↦ h x fun y ↦ ?_⟩
  exact mem_orthogonal_iff.mp hx y Submodule.mem_top

/-- If `B` is nondegenerate, then the ambient module `⊤` is symplectic. -/
lemma isSymplecticSubmodule_top_of_nondegenerate (hnd : B.Nondegenerate) :
    B.IsSymplecticSubmodule ⊤ :=
  isSymplecticSubmodule_top_iff_separatingRight.mpr hnd.2

/-- For a reflexive bilinear form `B`, `⊤` is symplectic if and only if `B` is nondegenerate. -/
lemma isSymplecticSubmodule_top_iff (hB : B.IsRefl) :
    B.IsSymplecticSubmodule ⊤ ↔ B.Nondegenerate :=
  isSymplecticSubmodule_top_iff_separatingRight.trans
    ⟨fun h ↦ ⟨fun x hx ↦ h x fun y ↦ hB.eq_zero (hx y), h⟩, fun h ↦ h.2⟩

/-- Any submodule on which `B` restricts to a nondegenerate form is symplectic, without
reflexivity. -/
lemma isSymplecticSubmodule_of_nondegenerate_restrict (hnd : (B.restrict W).Nondegenerate) :
    B.IsSymplecticSubmodule W :=
  disjoint_orthogonal_of_restrict_nondegenerate hnd

/-- The orthogonal sum `U ⊔ W` of two symplectic submodules with `W ≤ B.orthogonal U` is again
symplectic (without requiring reflexivity). -/
theorem isSymplecticSubmodule_sup (hU : B.IsSymplecticSubmodule U)
    (hW : B.IsSymplecticSubmodule W) (hUW : W ≤ B.orthogonal U) :
    B.IsSymplecticSubmodule (U ⊔ W) := by
  rw [isSymplecticSubmodule_iff, Submodule.disjoint_def]
  intro x hx hxo
  obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
  have huo : u ∈ B.orthogonal U := mem_orthogonal_iff.mpr fun u' hu' ↦ by
    have hsum : B u' (u + w) = 0 := mem_orthogonal_iff.mp hxo u' (Submodule.mem_sup_left hu')
    have hu'w : B u' w = 0 := mem_orthogonal_iff.mp (hUW hw) u' hu'
    simpa [hu'w] using hsum
  have hu0 : u = 0 := Submodule.disjoint_def.mp hU u hu huo
  have hwo : w ∈ B.orthogonal W := mem_orthogonal_iff.mpr fun w' hw' ↦ by
    have hsum : B w' (u + w) = 0 := mem_orthogonal_iff.mp hxo w' (Submodule.mem_sup_right hw')
    simpa [hu0] using hsum
  have hw0 : w = 0 := Submodule.disjoint_def.mp hW w hw hwo
  simp [hu0, hw0]

end SymplecticSemiring

section SymplecticIsometry

variable {R M₁ M₂ : Type*} [CommSemiring R] [AddCommMonoid M₁] [AddCommMonoid M₂]
  [Module R M₁] [Module R M₂]
variable {B₁ : BilinForm R M₁} {B₂ : BilinForm R M₂}

/-- An isometric equivalence preserves and reflects symplectic submodules. -/
theorem IsometryEquiv.isSymplecticSubmodule_map_iff (f : B₁.IsometryEquiv B₂)
    (W : Submodule R M₁) :
    B₂.IsSymplecticSubmodule (W.map (f : M₁ ≃ₗ[R] M₂).toLinearMap) ↔
      B₁.IsSymplecticSubmodule W := by
  simp only [isSymplecticSubmodule_iff, PaperLib.LinearMap.BilinForm.IsometryEquiv.orthogonal_map,
    Submodule.disjoint_def, Submodule.mem_map, LinearEquiv.coe_coe]
  refine ⟨fun h x hx hxo ↦ (f : M₁ ≃ₗ[R] M₂).injective ?_,
    fun h y ⟨x, hx, hfx⟩ ⟨x', hx', hfx'⟩ ↦ ?_⟩
  · simpa using h (f x) ⟨x, hx, rfl⟩ ⟨x, hxo, rfl⟩
  · obtain rfl : x = x' := (f : M₁ ≃ₗ[R] M₂).injective (hfx.trans hfx'.symm)
    rw [← hfx, h x hx hx', map_zero]

end SymplecticIsometry

section SymplecticCommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable {B : BilinForm R M} {W : Submodule R M}

/-- For a reflexive bilinear form over a commutative ring, a submodule `W` is symplectic if and
only if the restriction `B.restrict W` is nondegenerate. -/
theorem isSymplecticSubmodule_iff_nondegenerate_restrict (hB : B.IsRefl) :
    B.IsSymplecticSubmodule W ↔ (B.restrict W).Nondegenerate :=
  (restrict_nondegenerate_iff_disjoint_orthogonal hB).symm

end SymplecticCommRing

section SymplecticField

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable {B : BilinForm K V} {W : Submodule K V}

/-- On a finite-dimensional reflexive bilinear space, `W` is symplectic if and only if
`IsCompl W (B.orthogonal W)`. -/
theorem isSymplecticSubmodule_iff_isCompl_orthogonal (hB : B.IsRefl) :
    B.IsSymplecticSubmodule W ↔ IsCompl W (B.orthogonal W) :=
  (isCompl_orthogonal_iff_disjoint hB).symm

/-- On a finite-dimensional nondegenerate reflexive bilinear space, `B.orthogonal W` is symplectic
if and only if `W` is symplectic. -/
theorem isSymplecticSubmodule_orthogonal_iff (hB : B.IsRefl) (hnd : B.Nondegenerate) :
    B.IsSymplecticSubmodule (B.orthogonal W) ↔ B.IsSymplecticSubmodule W := by
  rw [isSymplecticSubmodule_iff, isSymplecticSubmodule_iff, orthogonal_orthogonal hnd hB,
    disjoint_comm]

end SymplecticField

/-! ### Part 2: Radical–Symplectic Complements and Orthogonal Direct-Sum Helpers -/

section RadicalSemiring

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
variable {B : BilinForm R M} {W S : Submodule R M}

/-- The radical `W ⊓ B.orthogonal W` of any submodule `W` is isotropic. -/
theorem isIsotropic_inf_orthogonal (B : BilinForm R M) (W : Submodule R M) :
    IsIsotropic B (W ⊓ B.orthogonal W) :=
  inf_le_right.trans (B.orthogonal_le inf_le_left)

/-- Any submodule `S ≤ W` is orthogonal to the radical `W ⊓ B.orthogonal W`. -/
lemma inf_orthogonal_le_orthogonal_of_le (hSW : S ≤ W) :
    W ⊓ B.orthogonal W ≤ B.orthogonal S :=
  inf_le_right.trans (B.orthogonal_le hSW)

/-- For a reflexive bilinear form, the radical `W ⊓ B.orthogonal W` equals the image of
`LinearMap.ker (B.restrict W)` in `M`. -/
theorem ker_restrict_map_eq_inf_orthogonal (hB : B.IsRefl) (W : Submodule R M) :
    (LinearMap.ker (B.restrict W)).map W.subtype = W ⊓ B.orthogonal W := by
  refine le_antisymm ?_ (inf_orthogonal_self_le_ker_restrict hB)
  rintro x ⟨⟨w, hw⟩, hker, rfl⟩
  refine ⟨hw, mem_orthogonal_iff.mpr fun y hy ↦ hB.eq_zero ?_⟩
  simpa [LinearMap.mem_ker] using congr($hker ⟨y, hy⟩)

/-- For a reflexive bilinear form, any complement `S ≤ W` of the radical `W ⊓ B.orthogonal W`
inside `W` is symplectic. -/
theorem IsRefl.isSymplecticSubmodule_compl_of_inf_orthogonal (hB : B.IsRefl)
    (hSW : S ≤ W) (hdisj : Disjoint S (W ⊓ B.orthogonal W))
    (hsup : S ⊔ (W ⊓ B.orthogonal W) = W) :
    B.IsSymplecticSubmodule S := by
  rw [isSymplecticSubmodule_iff, Submodule.disjoint_def]
  intro x hx hxo
  have hxWo : x ∈ B.orthogonal W := mem_orthogonal_iff.mpr fun w hw ↦ by
    obtain ⟨s, hs, r, hr, rfl⟩ := Submodule.mem_sup.mp (hsup.symm ▸ hw)
    have hsx : B s x = 0 := mem_orthogonal_iff.mp hxo s hs
    have hrx : B r x = 0 := hB.eq_zero (mem_orthogonal_iff.mp hr.2 x (hSW hx))
    simp [hsx, hrx]
  exact Submodule.disjoint_def.mp hdisj x hx ⟨hSW hx, hxWo⟩

end RadicalSemiring

section RadicalCommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable {B : BilinForm R M} {W S : Submodule R M}

/-- For a reflexive bilinear form over a commutative ring, the restriction of `B` to any
complement `S ≤ W` of the radical `W ⊓ B.orthogonal W` inside `W` is nondegenerate. -/
theorem IsRefl.nondegenerate_restrict_compl_of_inf_orthogonal (hB : B.IsRefl)
    (hSW : S ≤ W) (hdisj : Disjoint S (W ⊓ B.orthogonal W))
    (hsup : S ⊔ (W ⊓ B.orthogonal W) = W) :
    (B.restrict S).Nondegenerate :=
  (isSymplecticSubmodule_iff_nondegenerate_restrict hB).mp
    (hB.isSymplecticSubmodule_compl_of_inf_orthogonal hSW hdisj hsup)

end RadicalCommRing

section RadicalField

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {B : BilinForm K V} {W S : Submodule K V}

/-- Over a field, every subspace `W` admits a complement `S ≤ W` to its radical
`W ⊓ B.orthogonal W` inside `W`. -/
theorem exists_compl_inf_orthogonal (B : BilinForm K V) (W : Submodule K V) :
    ∃ S : Submodule K V, S ≤ W ∧ Disjoint S (W ⊓ B.orthogonal W) ∧
      S ⊔ (W ⊓ B.orthogonal W) = W := by
  obtain ⟨S₀, hS₀⟩ := Submodule.exists_isCompl ((W ⊓ B.orthogonal W).comap W.subtype)
  refine ⟨S₀.map W.subtype, Submodule.map_subtype_le W S₀, ?_, ?_⟩
  · rw [Submodule.disjoint_def]
    rintro x ⟨s, hs, rfl⟩ hxR
    have hs0 : s = 0 := Submodule.disjoint_def.mp hS₀.disjoint.symm s hs hxR
    simp [hs0]
  · have hmap : ((W ⊓ B.orthogonal W).comap W.subtype).map W.subtype = W ⊓ B.orthogonal W := by
      rw [Submodule.map_comap_subtype, inf_of_le_right inf_le_left]
    rw [← hmap, ← Submodule.map_sup, sup_comm, hS₀.sup_eq_top, Submodule.map_top,
      Submodule.range_subtype]

variable [FiniteDimensional K V]

/-- On a finite-dimensional reflexive bilinear space, any complement `S ≤ W` of the radical
`W ⊓ B.orthogonal W` inside `W` satisfies `IsCompl S (B.orthogonal S)`. -/
theorem IsRefl.isCompl_orthogonal_compl_of_inf_orthogonal (hB : B.IsRefl)
    (hSW : S ≤ W) (hdisj : Disjoint S (W ⊓ B.orthogonal W))
    (hsup : S ⊔ (W ⊓ B.orthogonal W) = W) :
    IsCompl S (B.orthogonal S) :=
  (isSymplecticSubmodule_iff_isCompl_orthogonal hB).mp
    (hB.isSymplecticSubmodule_compl_of_inf_orthogonal hSW hdisj hsup)

/-- On a finite-dimensional nondegenerate reflexive bilinear space, the restriction of `B` to
`B.orthogonal S` is nondegenerate for any complement `S ≤ W` of `W ⊓ B.orthogonal W` inside `W`. -/
theorem IsRefl.nondegenerate_restrict_orthogonal_compl_of_inf_orthogonal (hB : B.IsRefl)
    (hnd : B.Nondegenerate) (hSW : S ≤ W) (hdisj : Disjoint S (W ⊓ B.orthogonal W))
    (hsup : S ⊔ (W ⊓ B.orthogonal W) = W) :
    (B.restrict (B.orthogonal S)).Nondegenerate :=
  nondegenerate_restrict_orthogonal_of_isCompl hB hnd
    (hB.isCompl_orthogonal_compl_of_inf_orthogonal hSW hdisj hsup)

end RadicalField

section DirectSumHelpers

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- `DirectSum.IsInternal ![P, Q]` is equivalent to `IsCompl P Q`. -/
theorem isInternal_finTwo_iff_isCompl (P Q : Submodule R M) :
    DirectSum.IsInternal ![P, Q] ↔ IsCompl P Q :=
  DirectSum.isInternal_submodule_iff_isCompl ![P, Q] (by decide : (0 : Fin 2) ≠ 1)
    (by ext i; fin_cases i <;> simp)

/-- If `IsCompl P (Q ⊔ T)` and `Disjoint Q T`, then `DirectSum.IsInternal ![P, Q, T]`. -/
theorem isInternal_finThree_of_isCompl {P Q T : Submodule R M} (hP : IsCompl P (Q ⊔ T))
    (hQT : Disjoint Q T) :
    DirectSum.IsInternal ![P, Q, T] := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨fun i ↦ ?_, eq_top_iff.mpr <| hP.sup_eq_top ▸
    sup_le (le_iSup ![P, Q, T] 0) (sup_le (le_iSup ![P, Q, T] 1) (le_iSup ![P, Q, T] 2))⟩
  fin_cases i
  · exact hP.disjoint.mono_right <| iSup_le fun j ↦ iSup_le fun hj ↦ by
      fin_cases j <;> [exact (hj rfl).elim; exact le_sup_left; exact le_sup_right]
  · have hdisj : Disjoint Q (P ⊔ T) :=
      (hQT.symm.disjoint_sup_left_of_disjoint_sup_right
        (hP.disjoint.mono_right (sup_comm (a := T) (b := Q) ▸ le_rfl))).symm
    exact hdisj.mono_right <| iSup_le fun j ↦ iSup_le fun hj ↦ by
      fin_cases j <;> [exact le_sup_left; exact (hj rfl).elim; exact le_sup_right]
  · have hdisj : Disjoint T (P ⊔ Q) :=
      (hQT.disjoint_sup_left_of_disjoint_sup_right hP.disjoint).symm
    exact hdisj.mono_right <| iSup_le fun j ↦ iSup_le fun hj ↦ by
      fin_cases j <;> [exact le_sup_left; exact le_sup_right; exact (hj rfl).elim]

/-- If `IsCompl P ((R₁ ⊔ R₂) ⊔ T)`, `Disjoint (R₁ ⊔ R₂) T`, and `Disjoint R₁ R₂`, then
`DirectSum.IsInternal ![P, R₁, R₂, T]`. -/
theorem isInternal_finFour_of_isCompl {P R₁ R₂ T : Submodule R M}
    (hP : IsCompl P ((R₁ ⊔ R₂) ⊔ T)) (hRT : Disjoint (R₁ ⊔ R₂) T) (hR : Disjoint R₁ R₂) :
    DirectSum.IsInternal ![P, R₁, R₂, T] := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  have hPR : Disjoint P (R₁ ⊔ R₂) := hP.disjoint.mono_right le_sup_left
  have hPR_T : Disjoint (P ⊔ (R₁ ⊔ R₂)) T :=
    hRT.disjoint_sup_left_of_disjoint_sup_right hP.disjoint
  refine ⟨fun i ↦ ?_, eq_top_iff.mpr <| hP.sup_eq_top ▸
    sup_le (le_iSup ![P, R₁, R₂, T] 0)
      (sup_le (sup_le (le_iSup ![P, R₁, R₂, T] 1) (le_iSup ![P, R₁, R₂, T] 2))
        (le_iSup ![P, R₁, R₂, T] 3))⟩
  fin_cases i
  · exact hP.disjoint.mono_right <| iSup_le fun j ↦ iSup_le fun hj ↦ by
      fin_cases j <;>
        [exact (hj rfl).elim; exact le_sup_left.trans le_sup_left;
         exact le_sup_right.trans le_sup_left; exact le_sup_right]
  · have hPR2_R1 : Disjoint R₁ (P ⊔ R₂) :=
      (hR.symm.disjoint_sup_left_of_disjoint_sup_right
        (hPR.mono_right (sup_comm (a := R₂) (b := R₁) ▸ le_rfl))).symm
    have hPR2_R1_T : Disjoint (R₁ ⊔ (P ⊔ R₂)) T := by rwa [sup_left_comm]
    exact (hPR2_R1.disjoint_sup_right_of_disjoint_sup_left hPR2_R1_T).mono_right <|
      iSup_le fun j ↦ iSup_le fun hj ↦ by
        fin_cases j <;>
          [exact le_sup_left.trans le_sup_left; exact (hj rfl).elim;
           exact le_sup_right.trans le_sup_left; exact le_sup_right]
  · have hPR1_R2 : Disjoint R₂ (P ⊔ R₁) := (hR.disjoint_sup_left_of_disjoint_sup_right hPR).symm
    have hPR1_R2_T : Disjoint (R₂ ⊔ (P ⊔ R₁)) T := by
      have heq : R₂ ⊔ (P ⊔ R₁) = P ⊔ (R₁ ⊔ R₂) := by rw [sup_left_comm, sup_comm R₂ R₁]
      exact heq ▸ hPR_T
    exact (hPR1_R2.disjoint_sup_right_of_disjoint_sup_left hPR1_R2_T).mono_right <|
      iSup_le fun j ↦ iSup_le fun hj ↦ by
        fin_cases j <;>
          [exact le_sup_left.trans le_sup_left; exact le_sup_right.trans le_sup_left;
           exact (hj rfl).elim; exact le_sup_right]
  · exact hPR_T.symm.mono_right <| iSup_le fun j ↦ iSup_le fun hj ↦ by
      fin_cases j <;>
        [exact le_sup_left; exact le_sup_left.trans le_sup_right;
         exact le_sup_right.trans le_sup_right; exact (hj rfl).elim]

/-- An orthogonal complementary pair `IsCompl P Q` with `Q ≤ B.orthogonal P` on a reflexive
bilinear space induces an isometric equivalence `(B.restrict P).prod (B.restrict Q) ≅ B` whose
underlying linear equivalence is `Submodule.prodEquivOfIsCompl P Q hPQ`. -/
noncomputable def IsometryEquiv.prodRestrictOfIsCompl {B : BilinForm R M} (hB : B.IsRefl)
    (P Q : Submodule R M) (hPQ : IsCompl P Q) (horth : Q ≤ B.orthogonal P) :
    ((B.restrict P).prod (B.restrict Q)).IsometryEquiv B :=
  ⟨P.prodEquivOfIsCompl Q hPQ, fun x y ↦ by
    have hxy : B x.1 y.2 = 0 := mem_orthogonal_iff.mp (horth y.2.2) x.1 x.1.2
    have hyx : B x.2 y.1 = 0 := hB.eq_zero (mem_orthogonal_iff.mp (horth x.2.2) y.1 y.1.2)
    simp [hxy, hyx]⟩

/-- Explicit underlying linear equivalence of `IsometryEquiv.prodRestrictOfIsCompl`. -/
lemma IsometryEquiv.prodRestrictOfIsCompl_def {B : BilinForm R M} (hB : B.IsRefl)
    (P Q : Submodule R M) (hPQ : IsCompl P Q) (horth : Q ≤ B.orthogonal P) :
    (IsometryEquiv.prodRestrictOfIsCompl hB P Q hPQ horth).toLinearEquiv =
      P.prodEquivOfIsCompl Q hPQ := rfl

/-- Applying `IsometryEquiv.prodRestrictOfIsCompl` adds the two subspace components in `M`. -/
@[simp, grind =]
lemma IsometryEquiv.prodRestrictOfIsCompl_apply {B : BilinForm R M} (hB : B.IsRefl)
    (P Q : Submodule R M) (hPQ : IsCompl P Q) (horth : Q ≤ B.orthogonal P) (x : P × Q) :
    IsometryEquiv.prodRestrictOfIsCompl hB P Q hPQ horth x = (x.1 : M) + x.2 :=
  Submodule.coe_prodEquivOfIsCompl' P Q hPQ x

end DirectSumHelpers

/-! ### Part 3: Isotropic Dual-Partner and Four-Summand Symplectic–Isotropic Decomposition -/

section SymplecticDecomposition

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable {B : BilinForm K V}

/-- **Characteristic-free isotropic dual partner**: given a finite-dimensional nondegenerate
alternating space `(V, B)` and an isotropic subspace `R ≤ V`, there exists an isotropic subspace
`R' ≤ V` disjoint from `R`, of equal dimension, such that `R ⊔ R'` is symplectic (so
`(B.restrict (R ⊔ R')).Nondegenerate` and `IsCompl (R ⊔ R') (B.orthogonal (R ⊔ R'))`), together with
a linear isomorphism `e : R' ≃ₗ[K] Module.Dual K R` induced by `B` (`e y x = B y x`). -/
theorem IsAlt.exists_isIsotropic_compl_of_isIsotropic (hB : B.IsAlt) (hnd : B.Nondegenerate)
    {R : Submodule K V} (hR : IsIsotropic B R) :
    ∃ (R' : Submodule K V) (e : R' ≃ₗ[K] Module.Dual K R),
      IsIsotropic B R' ∧ Disjoint R R' ∧ Module.finrank K R' = Module.finrank K R ∧
      B.IsSymplecticSubmodule (R ⊔ R') ∧ (B.restrict (R ⊔ R')).Nondegenerate ∧
      IsCompl (R ⊔ R') (B.orthogonal (R ⊔ R')) ∧ ∀ (y : R') (x : R), e y x = B y x := by
  let eR : Basis (Fin (Module.finrank K R)) K R := Module.finBasis K R
  let f : Fin (Module.finrank K R) → V := fun i ↦
    (B.toDual hnd).symm (Subspace.dualLift R (eR.coord i))
  have hfe : ∀ i j, B (f i) (eR j) = if i = j then 1 else 0 := fun i j ↦ by
    by_cases hij : i = j <;> simp [f, hij]
  have he : ∀ i j, B (eR i) (eR j) = 0 := fun i j ↦
    isIsotropic_iff_forall.mp hR (eR i) (eR i).2 (eR j) (eR j).2
  obtain ⟨f', hf'e, hf'f'⟩ := hB.exists_dual_isotropic_family (fun i ↦ (eR i : V)) f he hfe
  let R' : Submodule K V := Submodule.span K (Set.range f')
  have hR'_iso : IsIsotropic B R' := by
    rw [isIsotropic_span_iff]
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact hf'f' i j
  have hf'_li : LinearIndependent K f' := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hBi : B (∑ j, c j • f' j) (eR i) = 0 := by rw [hc, map_zero, LinearMap.zero_apply]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      hf'e] at hBi
    simpa using hBi
  have hfin : Module.finrank K R' = Module.finrank K R := by
    rw [finrank_span_eq_card hf'_li, Fintype.card_fin]
  have hdisj : Disjoint R R' := by
    rw [Submodule.disjoint_def]
    intro x hxR hxR'
    rw [Submodule.mem_span_range_iff_exists_fun] at hxR'
    obtain ⟨c, rfl⟩ := hxR'
    have hc : ∀ i, c i = 0 := fun i ↦ by
      have hBi : B (∑ j, c j • f' j) (eR i) = 0 :=
        isIsotropic_iff_forall.mp hR _ hxR (eR i) (eR i).2
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        hf'e] at hBi
      simpa using hBi
    simp [hc]
  have hsymp : B.IsSymplecticSubmodule (R ⊔ R') := by
    rw [isSymplecticSubmodule_iff, Submodule.disjoint_def]
    intro x hx hxo
    obtain ⟨r, hr, r', hr', rfl⟩ := Submodule.mem_sup.mp hx
    rw [Submodule.mem_span_range_iff_exists_fun] at hr'
    obtain ⟨c, rfl⟩ := hr'
    have hc : ∀ i, c i = 0 := fun i ↦ by
      have hBi : B (eR i) (r + ∑ j, c j • f' j) = 0 :=
        mem_orthogonal_iff.mp hxo (eR i) (Submodule.mem_sup_left (eR i).2)
      have hir : B (eR i) r = 0 := isIsotropic_iff_forall.mp hR (eR i) (eR i).2 r hr
      have hsum : B (eR i) (∑ j, c j • f' j) = -c i := by
        simp only [map_sum, map_smul, smul_eq_mul]
        calc
          ∑ j, c j * B (eR i) (f' j) = ∑ j, c j * -(if j = i then 1 else 0) :=
            Finset.sum_congr rfl fun j _ ↦ by rw [← hB.neg_eq (f' j) (eR i), hf'e j i]
          _ = -c i := by simp
      rw [map_add, hir, zero_add, hsum, neg_eq_zero] at hBi
      exact hBi
    have hr'0 : (∑ j, c j • f' j) = 0 := by simp [hc]
    have hr0 : r = 0 := by
      have hre : ∀ i, eR.repr ⟨r, hr⟩ i = 0 := fun i ↦ by
        have hBi : B (f' i) (r + ∑ j, c j • f' j) = 0 := mem_orthogonal_iff.mp hxo (f' i)
          (Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩))
        rw [hr'0, add_zero] at hBi
        have hr_exp : r = ∑ j, eR.repr ⟨r, hr⟩ j • (eR j : V) := by
          have := congr_arg R.subtype (eR.sum_repr ⟨r, hr⟩).symm
          simpa only [map_sum, map_smul, Submodule.coe_subtype] using this
        rw [hr_exp, map_sum] at hBi
        simp only [map_smul, smul_eq_mul, hf'e] at hBi
        simpa using hBi
      have hsub : (⟨r, hr⟩ : R) = 0 := eR.ext_elem fun i ↦ by simpa using hre i
      exact congr_arg Subtype.val hsub
    simp [hr0, hr'0]
  have hndRR' : (B.restrict (R ⊔ R')).Nondegenerate :=
    (isSymplecticSubmodule_iff_nondegenerate_restrict hB.isRefl).mp hsymp
  have hcomplRR' : IsCompl (R ⊔ R') (B.orthogonal (R ⊔ R')) :=
    (isSymplecticSubmodule_iff_isCompl_orthogonal hB.isRefl).mp hsymp
  let φ : R' →ₗ[K] Module.Dual K R := B.compl₁₂ R'.subtype R.subtype
  have hφ_inj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨y, hy⟩ hker
    rw [LinearMap.mem_ker] at hker
    have hyo : y ∈ B.orthogonal (R ⊔ R') := mem_orthogonal_iff.mpr fun w hw ↦ by
      obtain ⟨r, hr, r', hr', rfl⟩ := Submodule.mem_sup.mp hw
      have hry : B r y = 0 := hB.isRefl.eq_zero (by simpa [φ] using congr($hker ⟨r, hr⟩))
      have hr'y : B r' y = 0 := isIsotropic_iff_forall.mp hR'_iso r' hr' y hy
      simp [hry, hr'y]
    exact Subtype.ext (Submodule.disjoint_def.mp hsymp y (Submodule.mem_sup_right hy) hyo)
  have hφ_bij : Function.Bijective φ :=
    ⟨hφ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [hfin, Subspace.dual_finrank_eq])).mp hφ_inj⟩
  exact ⟨R', LinearEquiv.ofBijective φ hφ_bij, hR'_iso, hdisj, hfin, hsymp, hndRR', hcomplRR',
    fun _ _ ↦ rfl⟩

/-- **Four-summand symplectic–isotropic decomposition**: for any subspace `W` of a
finite-dimensional nondegenerate alternating space `(V, B)` (in arbitrary characteristic), letting
`R := W ⊓ B.orthogonal W` be the radical of `W`, there exist subspaces `S, R', T ≤ V` such that:
- `W = S ⊔ R` with `Disjoint S R`, and `B.orthogonal W = R ⊔ T` with `Disjoint R T`;
- `R'` is isotropic, `Disjoint R R'`, and `Module.finrank K R' = Module.finrank K R`;
- `S`, `R ⊔ R'`, and `T` are pairwise orthogonal symplectic subspaces whose restrictions
  `B.restrict S`, `B.restrict (R ⊔ R')`, `B.restrict T` are nondegenerate and alternating;
- `DirectSum.IsInternal ![S, R ⊔ R', T]` and `DirectSum.IsInternal ![S, R, R', T]`. -/
theorem IsAlt.exists_symplectic_isotropic_decomp (hB : B.IsAlt) (hnd : B.Nondegenerate)
    (W : Submodule K V) :
    let R := W ⊓ B.orthogonal W
    ∃ S R' T : Submodule K V,
      W = S ⊔ R ∧ Disjoint S R ∧
      B.orthogonal W = R ⊔ T ∧ Disjoint R T ∧
      IsIsotropic B R' ∧ Disjoint R R' ∧ Module.finrank K R' = Module.finrank K R ∧
      R ⊔ R' ≤ B.orthogonal S ∧ T ≤ B.orthogonal S ∧ T ≤ B.orthogonal (R ⊔ R') ∧
      B.IsSymplecticSubmodule S ∧ (B.restrict S).Nondegenerate ∧ (B.restrict S).IsAlt ∧
      B.IsSymplecticSubmodule (R ⊔ R') ∧ (B.restrict (R ⊔ R')).Nondegenerate ∧
        (B.restrict (R ⊔ R')).IsAlt ∧
      B.IsSymplecticSubmodule T ∧ (B.restrict T).Nondegenerate ∧ (B.restrict T).IsAlt ∧
      DirectSum.IsInternal ![S, R ⊔ R', T] ∧ DirectSum.IsInternal ![S, R, R', T] := by
  intro R
  obtain ⟨S, hSW, hSR_disj, hSR_sup⟩ := B.exists_compl_inf_orthogonal W
  have hS_symp : B.IsSymplecticSubmodule S :=
    hB.isRefl.isSymplecticSubmodule_compl_of_inf_orthogonal hSW hSR_disj hSR_sup
  have hS_nd : (B.restrict S).Nondegenerate :=
    (isSymplecticSubmodule_iff_nondegenerate_restrict hB.isRefl).mp hS_symp
  have hS_compl : IsCompl S (B.orthogonal S) :=
    (isSymplecticSubmodule_iff_isCompl_orthogonal hB.isRefl).mp hS_symp
  let U := B.orthogonal S
  have hU_nd : (B.restrict U).Nondegenerate :=
    nondegenerate_restrict_orthogonal_of_isCompl hB.isRefl hnd hS_compl
  have hU_alt : (B.restrict U).IsAlt := fun x ↦ hB x
  have hRU : R ≤ U := inf_orthogonal_le_orthogonal_of_le hSW
  let R_U : Submodule K U := R.comap U.subtype
  have hR_U_map : R_U.map U.subtype = R := by
    rw [Submodule.map_comap_subtype, inf_of_le_right hRU]
  have hR_U_iso : IsIsotropic (B.restrict U) R_U := by
    rw [isIsotropic_iff_forall]
    intro x hx y hy
    exact isIsotropic_iff_forall.mp (isIsotropic_inf_orthogonal B W) x hx y hy
  obtain ⟨R'_U, _, hR'_U_iso, hRR'_U_disj, hRR'_U_fin, hRR'_U_symp, -, -, -⟩ :=
    hU_alt.exists_isIsotropic_compl_of_isIsotropic hU_nd hR_U_iso
  let R' : Submodule K V := R'_U.map U.subtype
  have hR'U : R' ≤ U := Submodule.map_subtype_le U R'_U
  have hR'_iso : IsIsotropic B R' := by
    rw [isIsotropic_iff_forall]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact isIsotropic_iff_forall.mp hR'_U_iso x hx y hy
  have hRR'_disj : Disjoint R R' := by
    rw [Submodule.disjoint_def]
    rintro x hxR ⟨y, hyR', rfl⟩
    have hy0 : y = 0 := Submodule.disjoint_def.mp hRR'_U_disj y hxR hyR'
    simp [hy0]
  have hRR'_fin : Module.finrank K R' = Module.finrank K R := by
    calc
      Module.finrank K R' = Module.finrank K R'_U := Submodule.finrank_map_subtype_eq U R'_U
      _ = Module.finrank K R_U := hRR'_U_fin
      _ = Module.finrank K (R_U.map U.subtype) := (Submodule.finrank_map_subtype_eq U R_U).symm
      _ = Module.finrank K R := by rw [hR_U_map]
  have hRR'_le_U : R ⊔ R' ≤ U := sup_le hRU hR'U
  have hRR'_symp : B.IsSymplecticSubmodule (R ⊔ R') := by
    rw [isSymplecticSubmodule_iff, Submodule.disjoint_def]
    intro x hx hxo
    have hxU : x ∈ U := hRR'_le_U hx
    have hmap : (R_U ⊔ R'_U).map U.subtype = R ⊔ R' := by rw [Submodule.map_sup, hR_U_map]
    have hx_sup : (⟨x, hxU⟩ : U) ∈ R_U ⊔ R'_U := by
      obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp (hmap.symm ▸ hx)
      exact (Subtype.ext hyx : y = ⟨x, hxU⟩) ▸ hy
    have hx_orth : (⟨x, hxU⟩ : U) ∈ (B.restrict U).orthogonal (R_U ⊔ R'_U) :=
      mem_orthogonal_iff.mpr fun y hy ↦
        mem_orthogonal_iff.mp hxo y (hmap ▸ Submodule.mem_map_of_mem hy)
    exact congr_arg Subtype.val (Submodule.disjoint_def.mp hRR'_U_symp ⟨x, hxU⟩ hx_sup hx_orth)
  have hRR'_nd : (B.restrict (R ⊔ R')).Nondegenerate :=
    (isSymplecticSubmodule_iff_nondegenerate_restrict hB.isRefl).mp hRR'_symp
  have hSRR'_symp : B.IsSymplecticSubmodule (S ⊔ (R ⊔ R')) :=
    isSymplecticSubmodule_sup hS_symp hRR'_symp hRR'_le_U
  let T : Submodule K V := B.orthogonal (S ⊔ (R ⊔ R'))
  have hSRR'_compl : IsCompl (S ⊔ (R ⊔ R')) T :=
    (isSymplecticSubmodule_iff_isCompl_orthogonal hB.isRefl).mp hSRR'_symp
  have hT_nd : (B.restrict T).Nondegenerate :=
    nondegenerate_restrict_orthogonal_of_isCompl hB.isRefl hnd hSRR'_compl
  have hT_symp : B.IsSymplecticSubmodule T :=
    (isSymplecticSubmodule_iff_nondegenerate_restrict hB.isRefl).mpr hT_nd
  have hTU : T ≤ U := B.orthogonal_le le_sup_left
  have hT_RR' : T ≤ B.orthogonal (R ⊔ R') := B.orthogonal_le le_sup_right
  have hRR'_T_disj : Disjoint (R ⊔ R') T := hSRR'_compl.disjoint.mono_left le_sup_right
  have hRT_disj : Disjoint R T := hRR'_T_disj.mono_left le_sup_left
  have hS_RRT_compl : IsCompl S ((R ⊔ R') ⊔ T) := by
    refine ⟨hS_compl.disjoint.mono_right (sup_le hRR'_le_U hTU), codisjoint_iff.mpr ?_⟩
    rw [← sup_assoc]
    exact hSRR'_compl.sup_eq_top
  have hWo : B.orthogonal W = R ⊔ T := by
    refine le_antisymm ?_ (sup_le inf_le_right (B.orthogonal_le ?_))
    · intro x hx
      obtain ⟨u, hu, t, ht, rfl⟩ :=
        Submodule.mem_sup.mp (hSRR'_compl.sup_eq_top ▸ Submodule.mem_top (x := x))
      obtain ⟨s, hs, v, hv, rfl⟩ := Submodule.mem_sup.mp hu
      obtain ⟨r, hr, r', hr', rfl⟩ := Submodule.mem_sup.mp hv
      have hs0 : s = 0 := by
        have hso : s ∈ B.orthogonal S := mem_orthogonal_iff.mpr fun s' hs' ↦ by
          have hall : B s' (s + (r + r') + t) = 0 := mem_orthogonal_iff.mp hx s' (hSW hs')
          have hs'r : B s' r = 0 := mem_orthogonal_iff.mp (hRU hr) s' hs'
          have hs'r' : B s' r' = 0 := mem_orthogonal_iff.mp (hR'U hr') s' hs'
          have hs't : B s' t = 0 := mem_orthogonal_iff.mp (hTU ht) s' hs'
          simpa [hs'r, hs'r', hs't] using hall
        exact Submodule.disjoint_def.mp hS_symp s hs hso
      have hr'0 : r' = 0 := by
        have hr'o : r' ∈ B.orthogonal (R ⊔ R') := mem_orthogonal_iff.mpr fun w hw ↦ by
          obtain ⟨r₁, hr₁, r₂, hr₂, rfl⟩ := Submodule.mem_sup.mp hw
          have hr1_all : B r₁ (s + (r + r') + t) = 0 := mem_orthogonal_iff.mp hx r₁ hr₁.1
          have hr1_s : B r₁ s = 0 := hB.isRefl.eq_zero (mem_orthogonal_iff.mp (hRU hr₁) s hs)
          have hr1_r : B r₁ r = 0 :=
            isIsotropic_iff_forall.mp (isIsotropic_inf_orthogonal B W) r₁ hr₁ r hr
          have hr1_t : B r₁ t = 0 :=
            mem_orthogonal_iff.mp (hT_RR' ht) r₁ (Submodule.mem_sup_left hr₁)
          have hr1_r' : B r₁ r' = 0 := by simpa [hr1_s, hr1_r, hr1_t] using hr1_all
          have hr2_r' : B r₂ r' = 0 := isIsotropic_iff_forall.mp hR'_iso r₂ hr₂ r' hr'
          simp [hr1_r', hr2_r']
        exact Submodule.disjoint_def.mp hRR'_symp r' (Submodule.mem_sup_right hr') hr'o
      simpa [hs0, hr'0] using Submodule.add_mem_sup hr ht
    · rw [← hSR_sup]
      exact sup_le le_sup_left (le_sup_left.trans le_sup_right)
  exact ⟨S, R', T, hSR_sup.symm, hSR_disj, hWo, hRT_disj, hR'_iso, hRR'_disj, hRR'_fin,
    hRR'_le_U, hTU, hT_RR', hS_symp, hS_nd, fun x ↦ hB x, hRR'_symp, hRR'_nd, fun x ↦ hB x,
    hT_symp, hT_nd, fun x ↦ hB x, isInternal_finThree_of_isCompl hS_RRT_compl hRR'_T_disj,
    isInternal_finFour_of_isCompl hS_RRT_compl hRR'_T_disj hRR'_disj⟩

end SymplecticDecomposition

/-! ### Part 4: Inverse-Flat Uniqueness and Adjoint Splitting of `Module.End R M` -/

section ToDualUniqueness

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Inverse-flat uniqueness for `B.toDual`: `x = (B.toDual hB).symm φ` if and only if
`∀ v, B x v = φ v`. -/
theorem eq_toDual_symm_iff {B : BilinForm K V} (hB : B.Nondegenerate) {φ : Module.Dual K V}
    {x : V} : x = (B.toDual hB).symm φ ↔ ∀ v, B x v = φ v := by
  refine ⟨fun h v ↦ by rw [h, apply_toDual_symm_apply], fun h ↦ (B.toDual hB).injective ?_⟩
  ext v
  simpa [toDual_def] using h v

/-- Applying `B.toDual hB` uniquely characterizes `(B.toDual hB).symm φ`: if `B x v = φ v` for all
`v`, then `(B.toDual hB).symm φ = x`. -/
theorem apply_toDual_symm {B : BilinForm K V} (hB : B.Nondegenerate) {φ : Module.Dual K V}
    {x : V} (hx : ∀ v, B x v = φ v) : (B.toDual hB).symm φ = x :=
  ((eq_toDual_symm_iff hB).mpr hx).symm

end ToDualUniqueness

section AdjointSubmodules

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable {B : BilinForm R M} [B.IsPerfPair]

/-- An endomorphism `f` lies in `B.selfAdjointSubmodule` if and only if `B.leftAdjoint f = f`. -/
theorem mem_selfAdjointSubmodule_iff_leftAdjoint_eq (f : Module.End R M) :
    f ∈ B.selfAdjointSubmodule ↔ B.leftAdjoint f = f := by
  rw [LinearMap.mem_selfAdjointSubmodule, LinearMap.IsSelfAdjoint,
    isAdjointPair_iff_eq_leftAdjoint, eq_comm]

/-- An endomorphism `f` lies in `B.skewAdjointSubmodule` if and only if `B.leftAdjoint f = -f`. -/
theorem mem_skewAdjointSubmodule_iff_leftAdjoint_eq (f : Module.End R M) :
    f ∈ B.skewAdjointSubmodule ↔ B.leftAdjoint f = -f := by
  rw [LinearMap.mem_skewAdjointSubmodule, LinearMap.IsSkewAdjoint]
  refine (isAdjointPair_iff_eq_leftAdjoint (B := B) (g := f) (f := -f)).trans ?_
  rw [map_neg]
  exact ⟨fun h ↦ by simpa using congr_arg Neg.neg h.symm, fun h ↦ by rw [h, neg_neg]⟩

end AdjointSubmodules

section AdjointSplitting

variable {R M : Type*} [CommRing R] [Invertible (2 : R)] [AddCommGroup M] [Module R M]

/-- The **self-adjoint projection** on `Module.End R M` associated with a perfect pairing `B`,
defined by `f ↦ (⅟2 : R) • (f + B.leftAdjoint f)`. -/
noncomputable def selfAdjointPart (B : BilinForm R M) [B.IsPerfPair] :
    Module.End R M →ₗ[R] Module.End R M :=
  (⅟(2 : R)) • (LinearMap.id + B.leftAdjoint)

/-- Explicit definition of `LinearMap.BilinForm.selfAdjointPart`. -/
lemma selfAdjointPart_def (B : BilinForm R M) [B.IsPerfPair] :
    B.selfAdjointPart = (⅟(2 : R)) • (LinearMap.id + B.leftAdjoint) := rfl

/-- Evaluating `B.selfAdjointPart` at `f` yields `(⅟2 : R) • (f + B.leftAdjoint f)`. -/
@[simp, grind =]
lemma selfAdjointPart_apply (B : BilinForm R M) [B.IsPerfPair] (f : Module.End R M) :
    B.selfAdjointPart f = (⅟(2 : R)) • (f + B.leftAdjoint f) := rfl

/-- The **skew-adjoint projection** on `Module.End R M` associated with a perfect pairing `B`,
defined by `f ↦ (⅟2 : R) • (f - B.leftAdjoint f)`. -/
noncomputable def skewAdjointPart (B : BilinForm R M) [B.IsPerfPair] :
    Module.End R M →ₗ[R] Module.End R M :=
  (⅟(2 : R)) • (LinearMap.id - B.leftAdjoint)

/-- Explicit definition of `LinearMap.BilinForm.skewAdjointPart`. -/
lemma skewAdjointPart_def (B : BilinForm R M) [B.IsPerfPair] :
    B.skewAdjointPart = (⅟(2 : R)) • (LinearMap.id - B.leftAdjoint) := rfl

/-- Evaluating `B.skewAdjointPart` at `f` yields `(⅟2 : R) • (f - B.leftAdjoint f)`. -/
@[simp, grind =]
lemma skewAdjointPart_apply (B : BilinForm R M) [B.IsPerfPair] (f : Module.End R M) :
    B.skewAdjointPart f = (⅟(2 : R)) • (f - B.leftAdjoint f) := rfl

/-- Every endomorphism `f` decomposes as `B.selfAdjointPart f + B.skewAdjointPart f = f`. -/
@[grind =]
theorem selfAdjointPart_add_skewAdjointPart (B : BilinForm R M) [B.IsPerfPair]
    (f : Module.End R M) : B.selfAdjointPart f + B.skewAdjointPart f = f := by
  rw [selfAdjointPart_apply, skewAdjointPart_apply, ← smul_add, add_add_sub_cancel, ← two_smul R,
    smul_smul, invOf_mul_self, one_smul]

/-- For a symmetric or skew-symmetric perfect pairing with `Invertible (2 : R)`,
`B.selfAdjointPart f` lies in `B.selfAdjointSubmodule`. -/
theorem selfAdjointPart_mem_selfAdjointSubmodule {B : BilinForm R M} [B.IsPerfPair]
    (hB : B.IsSymm ∨ B.IsSkewSymm) (f : Module.End R M) :
    B.selfAdjointPart f ∈ B.selfAdjointSubmodule := by
  rw [mem_selfAdjointSubmodule_iff_leftAdjoint_eq, selfAdjointPart_apply, map_smul, map_add,
    leftAdjoint_leftAdjoint_of_isSymm_or_isSkewSymm hB, add_comm]

/-- For a symmetric or skew-symmetric perfect pairing with `Invertible (2 : R)`,
`B.skewAdjointPart f` lies in `B.skewAdjointSubmodule`. -/
theorem skewAdjointPart_mem_skewAdjointSubmodule {B : BilinForm R M} [B.IsPerfPair]
    (hB : B.IsSymm ∨ B.IsSkewSymm) (f : Module.End R M) :
    B.skewAdjointPart f ∈ B.skewAdjointSubmodule := by
  rw [mem_skewAdjointSubmodule_iff_leftAdjoint_eq, skewAdjointPart_apply, map_smul, map_sub,
    leftAdjoint_leftAdjoint_of_isSymm_or_isSkewSymm hB, ← smul_neg, neg_sub]

/-- `B.selfAdjointPart` acts as the identity on `B.selfAdjointSubmodule`. -/
theorem selfAdjointPart_of_mem_selfAdjointSubmodule {B : BilinForm R M} [B.IsPerfPair]
    {f : Module.End R M} (hf : f ∈ B.selfAdjointSubmodule) : B.selfAdjointPart f = f := by
  rw [selfAdjointPart_apply, (mem_selfAdjointSubmodule_iff_leftAdjoint_eq f).mp hf, ← two_smul R,
    smul_smul, invOf_mul_self, one_smul]

/-- `B.selfAdjointPart` vanishes on `B.skewAdjointSubmodule`. -/
theorem selfAdjointPart_of_mem_skewAdjointSubmodule {B : BilinForm R M} [B.IsPerfPair]
    {f : Module.End R M} (hf : f ∈ B.skewAdjointSubmodule) : B.selfAdjointPart f = 0 := by
  rw [selfAdjointPart_apply, (mem_skewAdjointSubmodule_iff_leftAdjoint_eq f).mp hf,
    add_neg_cancel, smul_zero]

/-- `B.skewAdjointPart` vanishes on `B.selfAdjointSubmodule`. -/
theorem skewAdjointPart_of_mem_selfAdjointSubmodule {B : BilinForm R M} [B.IsPerfPair]
    {f : Module.End R M} (hf : f ∈ B.selfAdjointSubmodule) : B.skewAdjointPart f = 0 := by
  rw [skewAdjointPart_apply, (mem_selfAdjointSubmodule_iff_leftAdjoint_eq f).mp hf,
    sub_self, smul_zero]

/-- `B.skewAdjointPart` acts as the identity on `B.skewAdjointSubmodule`. -/
theorem skewAdjointPart_of_mem_skewAdjointSubmodule {B : BilinForm R M} [B.IsPerfPair]
    {f : Module.End R M} (hf : f ∈ B.skewAdjointSubmodule) : B.skewAdjointPart f = f := by
  rw [skewAdjointPart_apply, (mem_skewAdjointSubmodule_iff_leftAdjoint_eq f).mp hf,
    sub_neg_eq_add, ← two_smul R, smul_smul, invOf_mul_self, one_smul]

/-- **Adjoint splitting theorem**: over any commutative ring with `Invertible (2 : R)` and any
symmetric or skew-symmetric perfect pairing `B`, the submodules `B.selfAdjointSubmodule` and
`B.skewAdjointSubmodule` are complementary in `Module.End R M`. -/
theorem isCompl_selfAdjointSubmodule_skewAdjointSubmodule {B : BilinForm R M} [B.IsPerfPair]
    (hB : B.IsSymm ∨ B.IsSkewSymm) :
    IsCompl B.selfAdjointSubmodule B.skewAdjointSubmodule := by
  refine ⟨Submodule.disjoint_def.mpr fun f hfs hfk ↦ ?_, codisjoint_iff.mpr ?_⟩
  · rw [← selfAdjointPart_of_mem_selfAdjointSubmodule hfs,
      selfAdjointPart_of_mem_skewAdjointSubmodule hfk]
  · refine eq_top_iff.mpr fun f _ ↦ ?_
    rw [← B.selfAdjointPart_add_skewAdjointPart f]
    exact Submodule.add_mem_sup (selfAdjointPart_mem_selfAdjointSubmodule hB f)
      (skewAdjointPart_mem_skewAdjointSubmodule hB f)

/-- Canonical `R`-linear isomorphism
`B.selfAdjointSubmodule × B.skewAdjointSubmodule ≃ₗ[R] Module.End R M` induced by the adjoint
splitting. -/
noncomputable def selfAdjointSkewAdjointEquiv {B : BilinForm R M} [B.IsPerfPair]
    (hB : B.IsSymm ∨ B.IsSkewSymm) :
    (B.selfAdjointSubmodule × B.skewAdjointSubmodule) ≃ₗ[R] Module.End R M :=
  Submodule.prodEquivOfIsCompl B.selfAdjointSubmodule B.skewAdjointSubmodule
    (isCompl_selfAdjointSubmodule_skewAdjointSubmodule hB)

/-- Explicit definition of `selfAdjointSkewAdjointEquiv`. -/
lemma selfAdjointSkewAdjointEquiv_def {B : BilinForm R M} [B.IsPerfPair]
    (hB : B.IsSymm ∨ B.IsSkewSymm) :
    selfAdjointSkewAdjointEquiv hB =
      Submodule.prodEquivOfIsCompl B.selfAdjointSubmodule B.skewAdjointSubmodule
        (isCompl_selfAdjointSubmodule_skewAdjointSubmodule hB) := rfl

/-- Applying `selfAdjointSkewAdjointEquiv hB` adds the self-adjoint and skew-adjoint components. -/
@[simp, grind =]
lemma selfAdjointSkewAdjointEquiv_apply {B : BilinForm R M} [B.IsPerfPair]
    (hB : B.IsSymm ∨ B.IsSkewSymm) (p : B.selfAdjointSubmodule × B.skewAdjointSubmodule) :
    selfAdjointSkewAdjointEquiv hB p = (p.1 : Module.End R M) + p.2 :=
  Submodule.coe_prodEquivOfIsCompl' _ _ _ p

/-- Applying `(selfAdjointSkewAdjointEquiv hB).symm` splits `f` into
`(B.selfAdjointPart f, B.skewAdjointPart f)`. -/
@[simp, grind =]
lemma selfAdjointSkewAdjointEquiv_symm_apply {B : BilinForm R M} [B.IsPerfPair]
    (hB : B.IsSymm ∨ B.IsSkewSymm) (f : Module.End R M) :
    (selfAdjointSkewAdjointEquiv hB).symm f =
      (⟨B.selfAdjointPart f, selfAdjointPart_mem_selfAdjointSubmodule hB f⟩,
        ⟨B.skewAdjointPart f, skewAdjointPart_mem_skewAdjointSubmodule hB f⟩) := by
  apply (selfAdjointSkewAdjointEquiv hB).injective
  rw [LinearEquiv.apply_symm_apply, selfAdjointSkewAdjointEquiv_apply,
    selfAdjointPart_add_skewAdjointPart]

end AdjointSplitting

/-! ### Part 5: Non-Vacuity and Separation Witnesses -/

section Witnesses

variable (R : Type*) [CommRing R]

/-- The ambient cotangent space `⊤ ≤ R × Dual R R` is symplectic for `cotangent R R`. -/
theorem isSymplecticSubmodule_top_cotangent :
    (cotangent R R).IsSymplecticSubmodule ⊤ := by
  rw [isSymplecticSubmodule_top_iff_separatingRight]
  rintro ⟨v, α⟩ h
  have hv : v = 0 := by simpa [cotangent_apply] using h (0, LinearMap.id)
  have hα : α = 0 := LinearMap.ext fun r ↦ by simpa [cotangent_apply, hv] using h (r, 0)
  exact Prod.ext hv hα

section NontrivialWitnesses

variable [Nontrivial R]

/-- The zero section `cotangentZeroSection R R` is isotropic and not symplectic for `cotangent R R`
over any nontrivial commutative ring `R`. -/
theorem not_isSymplecticSubmodule_cotangentZeroSection :
    ¬ (cotangent R R).IsSymplecticSubmodule (cotangentZeroSection R R) := fun h ↦ by
  have hbot : cotangentZeroSection R R = ⊥ :=
    LinearMap.BilinForm.IsIsotropic.eq_bot_of_isSymplecticSubmodule
      (isLagrangian_cotangentZeroSection (R := R) (M := R)).isIsotropic h
  have hmem : ((1 : R), (0 : Module.Dual R R)) ∈ cotangentZeroSection R R :=
    (mem_cotangentZeroSection_iff (R := R) (M := R) (x := (1, 0))).mpr rfl
  rw [hbot, Submodule.mem_bot] at hmem
  exact one_ne_zero (congr_arg Prod.fst hmem)

/-- Positive and negative witness: over any nontrivial commutative ring `R`, `(R × Dual R R,
cotangent R R)` contains both a nonzero symplectic submodule (`⊤`) and a nonzero isotropic
non-symplectic submodule (`cotangentZeroSection R R`). -/
theorem exists_isSymplecticSubmodule_and_not_isSymplecticSubmodule :
    ∃ W₁ W₂ : Submodule R (R × Module.Dual R R),
      W₁ ≠ ⊥ ∧ (cotangent R R).IsSymplecticSubmodule W₁ ∧
      W₂ ≠ ⊥ ∧ IsIsotropic (cotangent R R) W₂ ∧ ¬ (cotangent R R).IsSymplecticSubmodule W₂ := by
  refine ⟨⊤, cotangentZeroSection R R, ?_, isSymplecticSubmodule_top_cotangent R, ?_,
    (isLagrangian_cotangentZeroSection (R := R) (M := R)).isIsotropic,
    not_isSymplecticSubmodule_cotangentZeroSection R⟩
  · intro hbot
    have hmem : ((1 : R), (0 : Module.Dual R R)) ∈ (⊥ : Submodule R (R × Module.Dual R R)) :=
      hbot ▸ Submodule.mem_top
    rw [Submodule.mem_bot] at hmem
    exact one_ne_zero (congr_arg Prod.fst hmem)
  · intro hbot
    have hmem : ((1 : R), (0 : Module.Dual R R)) ∈ cotangentZeroSection R R :=
      (mem_cotangentZeroSection_iff (R := R) (M := R) (x := (1, 0))).mpr rfl
    rw [hbot, Submodule.mem_bot] at hmem
    exact one_ne_zero (congr_arg Prod.fst hmem)

/-- Non-vacuity witness for the adjoint splitting: over any nontrivial commutative ring `R` with
`Invertible (2 : R)`, the shift endomorphism `![x 0, x 1] ↦ ![x 1, 0]` on `(Fin 2 → R,
dotBilinFinTwo R)` has both nonzero self-adjoint part and nonzero skew-adjoint part. -/
theorem exists_selfAdjointPart_ne_zero_and_skewAdjointPart_ne_zero [Invertible (2 : R)] :
    ∃ f : Module.End R (Fin 2 → R),
      (dotBilinFinTwo R).selfAdjointPart f ≠ 0 ∧ (dotBilinFinTwo R).skewAdjointPart f ≠ 0 := by
  let f : Module.End R (Fin 2 → R) :=
    (LinearMap.single R (fun _ : Fin 2 ↦ R) 0).comp (LinearMap.proj 1)
  have hf_adj : (dotBilinFinTwo R).leftAdjoint f =
      (LinearMap.single R (fun _ : Fin 2 ↦ R) 1).comp (LinearMap.proj 0) := by
    symm; rw [eq_leftAdjoint_iff]; intro x y; simp [f]
  have hnot0 : ∀ g : Module.End R (Fin 2 → R), (g (![0, 1] : Fin 2 → R)) 0 = ⅟(2 : R) → g ≠ 0 :=
    fun g hg h0 ↦ by
      have h1 : (⅟(2 : R)) = 0 := hg.symm.trans (by simp [h0])
      exact one_ne_zero (α := R)
        (by simpa [mul_invOf_self] using congr_arg (fun r : R ↦ (2 : R) * r) h1)
  exact ⟨f, hnot0 _ (by simp [selfAdjointPart_apply, hf_adj, f]),
    hnot0 _ (by simp [skewAdjointPart_apply, hf_adj, f])⟩

end NontrivialWitnesses
end Witnesses

end LinearMap.BilinForm
