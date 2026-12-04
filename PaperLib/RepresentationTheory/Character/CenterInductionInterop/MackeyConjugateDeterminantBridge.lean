module

public import PaperLib.RepresentationTheory.Character.Center
public import PaperLib.RepresentationTheory.Character.Determinant
public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic
public import TauCeti.RepresentationTheory.Induction.Clifford.Equivalence

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Trace
import Mathlib.Order.SupIndep
import Mathlib.RepresentationTheory.Character
import Mathlib.RingTheory.SimpleModule.Isotypic
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic
import TauCeti.LinearAlgebra.Pi
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.CharacterTable.Kernel
import TauCeti.RepresentationTheory.Continuous.Basic
import TauCeti.RepresentationTheory.FDRep.Basic
import TauCeti.RepresentationTheory.Induction.Character
import TauCeti.RepresentationTheory.Induction.Clifford.Basic
import TauCeti.RepresentationTheory.Induction.Clifford.Multiplicity
import TauCeti.RepresentationTheory.Induction.Clifford.Orbit.Basic
import TauCeti.RepresentationTheory.Induction.Clifford.Orbit.Index
import TauCeti.RepresentationTheory.Induction.Conjugate
import TauCeti.RepresentationTheory.Induction.Inertia
import TauCeti.RepresentationTheory.Induction.Mackey.Dihedral
import TauCeti.RepresentationTheory.OfModule
import TauCeti.RepresentationTheory.Simple.Basic
import TauCeti.RingTheory.Semisimple.Multiplicity
import PaperLib.RepresentationTheory.CharacterTable.Center

/-!
# Conjugate Transport, Character Centers, Determinant Characters, and Clifford Decomposition

This module bridges conjugate induction and restriction (`TauCeti.conjRep`, `TauCeti.conjFDRep`,
`TauCeti.conjNormalRep`, `TauCeti.conjNormalFDRep`, and `FDRep.cliffordSum`) with character centers
(`Representation.charCenterSet`), scalar centers (`Representation.scalarCenter`), and determinant
characters (`Representation.detChar` and `FDRep.detChar`). All results are proved under standard
Lean axioms.

## Main declarations

### Conjugate transport of characters and kernels
* `RepresentationTheory.PeterWeylCharInterop.conjRep_character_eq_conj`
* `RepresentationTheory.PeterWeylCharInterop.conjRep_character_apply_symm`
* `RepresentationTheory.PeterWeylCharInterop.conjFDRep_character_eq_conj`
* `RepresentationTheory.PeterWeylCharInterop.conjNormalRep_character_eq`
* `RepresentationTheory.PeterWeylCharInterop.conjNormalFDRep_character_eq`
* `RepresentationTheory.PeterWeylCharInterop.conjRep_ker_eq`
* `RepresentationTheory.PeterWeylCharInterop.conjNormalRep_ker_eq`

### Conjugate transport of character centers and scalar centers
* `RepresentationTheory.PeterWeylCharInterop.conjRep_charCenterSet_eq`
* `RepresentationTheory.PeterWeylCharInterop.mem_conjRep_charCenterSet_iff`
* `RepresentationTheory.PeterWeylCharInterop.coe_conjRep_charCenterSet_eq`
* `RepresentationTheory.PeterWeylCharInterop.conjNormalRep_charCenterSet_eq`
* `RepresentationTheory.PeterWeylCharInterop.conjRep_scalarCenter_eq`
* `RepresentationTheory.PeterWeylCharInterop.conjNormalRep_scalarCenter_eq`

### Conjugate transport of determinant characters and functoriality
* `RepresentationTheory.PeterWeylCharInterop.conjRep_detChar_eq`
* `RepresentationTheory.PeterWeylCharInterop.conjRep_detChar_apply`
* `RepresentationTheory.PeterWeylCharInterop.conjFDRep_detChar_eq`
* `RepresentationTheory.PeterWeylCharInterop.conjNormalRep_detChar_eq`
* `RepresentationTheory.PeterWeylCharInterop.conjNormalFDRep_detChar_eq`
* `RepresentationTheory.PeterWeylCharInterop.detChar_conjRep_eq_of_isIso`

### Character center characterization for torsion and unitary representations
* `RepresentationTheory.PeterWeylCharInterop.charCenter_mem_iff_abs_char_eq_dim`
* `RepresentationTheory.PeterWeylCharInterop.charCenter_mem_iff_abs_char_eq_dim_of_finite`
* `RepresentationTheory.PeterWeylCharInterop.unitary_charCenter_mem_iff_norm_char_eq_dim`
* `RepresentationTheory.PeterWeylCharInterop.unitary_coe_scalarCenter_eq_charCenterSet`

### Clifford restriction into conjugate-isotypic components
* `RepresentationTheory.PeterWeylCharInterop.clifford_iSup_conjSubrepIsotypicComponent_eq_top`
* `RepresentationTheory.PeterWeylCharInterop.clifford_iSupIndep_conjSubrepIsotypicComponent`
* `RepresentationTheory.PeterWeylCharInterop.clifford_isInternal_conjSubrepIsotypicComponent`
* `RepresentationTheory.PeterWeylCharInterop.clifford_restrict_character_eq`
* `RepresentationTheory.PeterWeylCharInterop.clifford_restrict_detChar_eq`

### Non-vacuity witness
* `RepresentationTheory.PeterWeylCharInterop.exists_conjRep_dihedral_witness`

## Source correspondence

The results formalize standard theorems of graduate character theory and Clifford theory for
finite and compact/unitary group representations, corresponding to the conjugate-action,
character-center, determinant-character, and normal-subgroup restriction theorems in standard
references (Isaacs, *Character Theory of Finite Groups*, Chapters 2, 5, and 6; Serre, *Linear
Representations of Finite Groups*, Chapters 7 and 8).
-/

namespace RepresentationTheory.PeterWeylCharInterop

public section

open scoped MonoidAlgebra Pointwise InnerProductSpace

universe u v

/-! ### Section 1: Conjugate Transport of Characters and Kernels -/

/-- Conjugating a representation `A` of `H` by `s` transports its character along the
conjugation isomorphism `s H s⁻¹ ≃* H`. -/
theorem conjRep_character_eq_conj {k G : Type*} [Field k] [Group G] (s : G)
    {H : Subgroup G} (A : Rep k H) (x : (MulAut.conj s • H : Subgroup G)) :
    (TauCeti.conjRep s A).ρ.character x =
      A.ρ.character (TauCeti.conjSubgroupEquiv s H x) :=
  rfl

/-- Evaluating the character of the `s`-conjugate representation at `s h s⁻¹` recovers the
character of `A` at `h`. -/
theorem conjRep_character_apply_symm {k G : Type*} [Field k] [Group G] (s : G)
    {H : Subgroup G} (A : Rep k H) (h : H) :
    (TauCeti.conjRep s A).ρ.character ((TauCeti.conjSubgroupEquiv s H).symm h) =
      A.ρ.character h := by
  rw [conjRep_character_eq_conj, MulEquiv.apply_symm_apply]

/-- Conjugating a finite-dimensional representation `A` of `H` by `s` transports its character
along `TauCeti.conjSubgroupEquiv s H`. -/
theorem conjFDRep_character_eq_conj {k G : Type*} [Field k] [Group G] (s : G)
    {H : Subgroup G} (A : FDRep k H) (x : (MulAut.conj s • H : Subgroup G)) :
    (TauCeti.conjFDRep s A).character x =
      A.character (TauCeti.conjSubgroupEquiv s H x) :=
  TauCeti.char_conjFDRep s A x

/-- Conjugating a representation `A` of a normal subgroup `N` by `g` transforms its character by
precomposing with `MulAut.conjNormal g⁻¹`. -/
theorem conjNormalRep_character_eq {k G : Type*} [Field k] [Group G]
    {N : Subgroup G} [N.Normal] (g : G) (A : Rep k N) (x : N) :
    (TauCeti.conjNormalRep g A).ρ.character x =
      A.ρ.character (MulAut.conjNormal g⁻¹ x) :=
  rfl

/-- Conjugating a finite-dimensional representation `A` of a normal subgroup `N` by `g`
transforms its character by precomposing with `MulAut.conjNormal g⁻¹`. -/
theorem conjNormalFDRep_character_eq {k G : Type*} [Field k] [Group G]
    {N : Subgroup G} [N.Normal] (g : G) (A : FDRep k N) (x : N) :
    (TauCeti.conjNormalFDRep g A).character x =
      A.character (MulAut.conjNormal g⁻¹ x) :=
  TauCeti.char_conjNormalFDRep g A x

/-- The kernel of the `s`-conjugate representation `{}^s A` is the image of `ker A` under
conjugation by `s`. -/
theorem conjRep_ker_eq {k G : Type*} [Semiring k] [Group G] (s : G)
    {H : Subgroup G} (A : Rep k H) :
    (TauCeti.conjRep s A).ρ.ker =
      A.ρ.ker.map (TauCeti.conjSubgroupEquiv s H).symm.toMonoidHom := by
  ext x
  rw [MonoidHom.mem_ker, Subgroup.mem_map]
  constructor
  · intro hx
    refine ⟨TauCeti.conjSubgroupEquiv s H x, ?_,
      (TauCeti.conjSubgroupEquiv s H).symm_apply_apply x⟩
    rw [MonoidHom.mem_ker]
    exact hx
  · rintro ⟨y, hy, rfl⟩
    rw [MonoidHom.mem_ker] at hy
    change A.ρ (TauCeti.conjSubgroupEquiv s H ((TauCeti.conjSubgroupEquiv s H).symm y)) = 1
    rw [MulEquiv.apply_symm_apply, hy]

private theorem mulAut_conjNormal_eq_iff {G : Type*} [Group G] {N : Subgroup G} [N.Normal]
    (g : G) (y x : N) :
    MulAut.conjNormal g y = x ↔ y = MulAut.conjNormal g⁻¹ x := by
  constructor
  · rintro rfl
    ext
    simp
  · rintro rfl
    ext
    simp

/-- The kernel of the `g`-conjugate representation `{}^g A` on a normal subgroup `N` is the
image of `ker A` under `MulAut.conjNormal g`. -/
theorem conjNormalRep_ker_eq {k G : Type*} [Semiring k] [Group G]
    {N : Subgroup G} [N.Normal] (g : G) (A : Rep k N) :
    (TauCeti.conjNormalRep g A).ρ.ker =
      A.ρ.ker.map (MulAut.conjNormal g).toMonoidHom := by
  ext x
  rw [MonoidHom.mem_ker, Subgroup.mem_map]
  constructor
  · intro hx
    refine ⟨MulAut.conjNormal g⁻¹ x, ?_, (mulAut_conjNormal_eq_iff g _ x).mpr rfl⟩
    rw [MonoidHom.mem_ker]
    exact hx
  · rintro ⟨y, hy, rfl⟩
    rw [MonoidHom.mem_ker] at hy
    have hinv : MulAut.conjNormal g⁻¹ (MulAut.conjNormal g y) = y :=
      ((mulAut_conjNormal_eq_iff g y _).mp rfl).symm
    change A.ρ (MulAut.conjNormal g⁻¹ (MulAut.conjNormal g y)) = 1
    rw [hinv, hy]

/-! ### Section 2: Conjugate Transport of Character Centers and Scalar Centers -/

/-- Membership in the character center of `{}^s A` reduces via `TauCeti.conjSubgroupEquiv s H`
to membership in the character center of `A`. -/
theorem mem_conjRep_charCenterSet_iff {G : Type*} [Group G] (s : G) {H : Subgroup G}
    (A : Rep ℂ H) (x : (MulAut.conj s • H : Subgroup G)) :
    x ∈ Representation.charCenterSet (TauCeti.conjRep s A).ρ.character ↔
      TauCeti.conjSubgroupEquiv s H x ∈ Representation.charCenterSet A.ρ.character := by
  rw [Representation.mem_charCenterSet_iff, Representation.mem_charCenterSet_iff,
    conjRep_character_eq_conj, conjRep_character_eq_conj, map_one]

/-- Conjugating a representation `A` of `H` by `s` transports its character center
`Z(χ^s) = s Z(χ) s⁻¹` inside `s H s⁻¹`. -/
theorem conjRep_charCenterSet_eq {G : Type*} [Group G] (s : G) {H : Subgroup G}
    (A : Rep ℂ H) :
    Representation.charCenterSet (TauCeti.conjRep s A).ρ.character =
      (TauCeti.conjSubgroupEquiv s H).symm ''
        Representation.charCenterSet A.ρ.character := by
  ext x
  rw [mem_conjRep_charCenterSet_iff, Set.mem_image]
  simp only [MulEquiv.symm_apply_eq, exists_eq_right]

/-- As subsets of the ambient group `G`, the character center of `{}^s A` equals the `s`-conjugate
`MulAut.conj s '' Z(χ)` of the character center of `A`. -/
theorem coe_conjRep_charCenterSet_eq {G : Type*} [Group G] (s : G) {H : Subgroup G}
    (A : Rep ℂ H) :
    (Subtype.val '' Representation.charCenterSet (TauCeti.conjRep s A).ρ.character : Set G) =
      MulAut.conj s '' (Subtype.val '' Representation.charCenterSet A.ρ.character) := by
  rw [conjRep_charCenterSet_eq, ← Set.image_comp, ← Set.image_comp]
  congr 1
  funext y
  exact TauCeti.coe_conjSubgroupEquiv_symm_apply s H y

/-- On a normal subgroup `N`, conjugating `A` by `g` transports its character center via
`MulAut.conjNormal g`. -/
theorem conjNormalRep_charCenterSet_eq {G : Type*} [Group G]
    {N : Subgroup G} [N.Normal] (g : G) (A : Rep ℂ N) :
    Representation.charCenterSet (TauCeti.conjNormalRep g A).ρ.character =
      MulAut.conjNormal g '' Representation.charCenterSet A.ρ.character := by
  ext x
  rw [Representation.mem_charCenterSet_iff, conjNormalRep_character_eq,
    conjNormalRep_character_eq, map_one, ← Representation.mem_charCenterSet_iff, Set.mem_image]
  simp only [mulAut_conjNormal_eq_iff, exists_eq_right]

/-- The scalar center of `{}^s A` is the image of the scalar center of `A` under
`(TauCeti.conjSubgroupEquiv s H).symm`. -/
theorem conjRep_scalarCenter_eq {k G : Type*} [CommSemiring k] [Group G] (s : G)
    {H : Subgroup G} (A : Rep k H) :
    (TauCeti.conjRep s A).ρ.scalarCenter =
      A.ρ.scalarCenter.map (TauCeti.conjSubgroupEquiv s H).symm.toMonoidHom := by
  ext x
  rw [Subgroup.mem_map]
  simp only [Representation.mem_scalarCenter_iff]
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨TauCeti.conjSubgroupEquiv s H x, ⟨u, hu⟩,
      (TauCeti.conjSubgroupEquiv s H).symm_apply_apply x⟩
  · rintro ⟨y, ⟨u, hu⟩, rfl⟩
    refine ⟨u, ?_⟩
    change A.ρ (TauCeti.conjSubgroupEquiv s H ((TauCeti.conjSubgroupEquiv s H).symm y)) =
      (u : k) • (1 : Module.End k A.V)
    rw [MulEquiv.apply_symm_apply, hu]

/-- On a normal subgroup `N`, the scalar center of `{}^g A` is the image of the scalar center
of `A` under `MulAut.conjNormal g`. -/
theorem conjNormalRep_scalarCenter_eq {k G : Type*} [CommSemiring k] [Group G]
    {N : Subgroup G} [N.Normal] (g : G) (A : Rep k N) :
    (TauCeti.conjNormalRep g A).ρ.scalarCenter =
      A.ρ.scalarCenter.map (MulAut.conjNormal g).toMonoidHom := by
  ext x
  rw [Subgroup.mem_map]
  simp only [Representation.mem_scalarCenter_iff]
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨MulAut.conjNormal g⁻¹ x, ⟨u, hu⟩, (mulAut_conjNormal_eq_iff g _ x).mpr rfl⟩
  · rintro ⟨y, ⟨u, hu⟩, rfl⟩
    refine ⟨u, ?_⟩
    have hinv : MulAut.conjNormal g⁻¹ (MulAut.conjNormal g y) = y :=
      ((mulAut_conjNormal_eq_iff g y _).mp rfl).symm
    change A.ρ (MulAut.conjNormal g⁻¹ (MulAut.conjNormal g y)) =
      (u : k) • (1 : Module.End k A.V)
    rw [hinv, hu]

/-! ### Section 3: Conjugate Transport of Determinant Characters and Functoriality -/

/-- The determinant character of `{}^s A` is the pullback of `detChar A` along
`TauCeti.conjSubgroupEquiv s H`. -/
theorem conjRep_detChar_eq {k G : Type*} [CommRing k] [Group G] (s : G)
    {H : Subgroup G} (A : Rep k H) :
    Representation.detChar (TauCeti.conjRep s A).ρ =
      (Representation.detChar A.ρ).comp (TauCeti.conjSubgroupEquiv s H).toMonoidHom := by
  ext x
  rfl

/-- Pointwise evaluation of the determinant character of `{}^s A` on `s H s⁻¹`. -/
theorem conjRep_detChar_apply {k G : Type*} [CommRing k] [Group G] (s : G)
    {H : Subgroup G} (A : Rep k H) (x : (MulAut.conj s • H : Subgroup G)) :
    Representation.detChar (TauCeti.conjRep s A).ρ x =
      Representation.detChar A.ρ (TauCeti.conjSubgroupEquiv s H x) := by
  rw [conjRep_detChar_eq, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]

/-- For a finite-dimensional representation `A` of `H`, the determinant character of `{}^s A` is
the pullback of `detChar A` along `TauCeti.conjSubgroupEquiv s H`. -/
theorem conjFDRep_detChar_eq {k G : Type*} [CommRing k] [Group G] (s : G)
    {H : Subgroup G} (A : FDRep k H) :
    FDRep.detChar (TauCeti.conjFDRep s A) =
      (FDRep.detChar A).comp (TauCeti.conjSubgroupEquiv s H).toMonoidHom := by
  rw [← TauCeti.res_obj_eq_conjFDRep, FDRep.detChar_actionRes]
  rfl

/-- On a normal subgroup `N`, the determinant character of `{}^g A` is the pullback of
`detChar A` along `MulAut.conjNormal g⁻¹`. -/
theorem conjNormalRep_detChar_eq {k G : Type*} [CommRing k] [Group G]
    {N : Subgroup G} [N.Normal] (g : G) (A : Rep k N) :
    Representation.detChar (TauCeti.conjNormalRep g A).ρ =
      (Representation.detChar A.ρ).comp (MulAut.conjNormal g⁻¹).toMonoidHom := by
  ext x
  rfl

/-- For a finite-dimensional representation `A` of a normal subgroup `N`, the determinant
character of `{}^g A` is the pullback of `detChar A` along `MulAut.conjNormal g⁻¹`. -/
theorem conjNormalFDRep_detChar_eq {k G : Type*} [CommRing k] [Group G]
    {N : Subgroup G} [N.Normal] (g : G) (A : FDRep k N) :
    FDRep.detChar (TauCeti.conjNormalFDRep g A) =
      (FDRep.detChar A).comp (MulAut.conjNormal g⁻¹).toMonoidHom := by
  rw [← TauCeti.res_conjFDRep, FDRep.detChar_actionRes, conjFDRep_detChar_eq,
    MonoidHom.comp_assoc]
  congr 1
  ext x
  simp

/-- Isomorphic representations of `H` have identical conjugated determinant characters under
`TauCeti.conjRep`. -/
theorem detChar_conjRep_eq_of_isIso {k G : Type*} [CommRing k] [Group G] (s : G)
    {H : Subgroup G} {A B : Rep k H} (f : A ⟶ B) [CategoryTheory.IsIso f] :
    Representation.detChar (TauCeti.conjRep s A).ρ =
      Representation.detChar (TauCeti.conjRep s B).ρ :=
  Representation.detChar_eq_of_equiv
    (Representation.equivOfIso ((TauCeti.conjRepFunctor s H).mapIso (CategoryTheory.asIso f)))

/-! ### Section 4: Character Center Characterization for Torsion and Unitary Representations -/

/-- For a torsion element `g` in a finite-dimensional complex representation, `g` acts as a
scalar multiple of the identity if and only if `‖χ(g)‖ = dim V`. -/
theorem charCenter_mem_iff_abs_char_eq_dim {G V : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) {g : G} (hg : IsOfFinOrder g) :
    g ∈ ρ.scalarCenter ↔ ‖ρ.character g‖ = Module.finrank ℂ V :=
  Representation.mem_scalarCenter_iff_norm_char_eq_finrank ρ hg

/-- In any finite group `G`, an element `g` lies in the scalar center of a finite-dimensional
complex representation if and only if `‖χ(g)‖ = dim V`. -/
theorem charCenter_mem_iff_abs_char_eq_dim_of_finite {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (g : G) :
    g ∈ ρ.scalarCenter ↔ ‖ρ.character g‖ = Module.finrank ℂ V :=
  charCenter_mem_iff_abs_char_eq_dim ρ (isOfFinOrder_of_finite g)

private lemma complex_eq_one_of_re_eq_one_of_norm_le_one {z : ℂ} (hre : z.re = 1)
    (hnorm : ‖z‖ ≤ 1) : z = 1 := by
  have h1 : Complex.normSq z = z.re * z.re + z.im * z.im := Complex.normSq_apply z
  have h2 : Complex.normSq z = ‖z‖ ^ 2 := Complex.normSq_eq_norm_sq z
  have h3 : ‖z‖ ^ 2 ≤ 1 ^ 2 := by gcongr
  have him : z.im = 0 := by nlinarith [sq_nonneg z.im]
  exact Complex.ext hre him

private lemma eq_one_of_sum_fin_eq_card_of_le_one {n : ℕ} (f : Fin n → ℝ)
    (hle : ∀ i, f i ≤ 1) (hsum : ∑ i, f i = n) (i : Fin n) : f i = 1 := by
  have hle' : ∀ j ∈ (Finset.univ : Finset (Fin n)), f j ≤ (fun _ ↦ (1 : ℝ)) j :=
    fun j _ ↦ hle j
  have hsum' : ∑ j ∈ (Finset.univ : Finset (Fin n)), f j =
      ∑ j ∈ (Finset.univ : Finset (Fin n)), (fun _ ↦ (1 : ℝ)) j := by
    simpa [Finset.card_univ] using hsum
  exact (Finset.sum_eq_sum_iff_of_le hle').mp hsum' i (Finset.mem_univ i)

/-- For any continuous unitary representation `π` on a finite-dimensional inner product space
(with no finiteness or torsion assumption on `G`), `g` lies in the scalar center of `π` if and
only if `‖χ_π(g)‖ = dim V`. -/
theorem unitary_charCenter_mem_iff_norm_char_eq_dim {G V : Type*}
    [Group G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (π : ContRepresentation ℂ G V) (hunitary : π.IsUnitary) (g : G) :
    g ∈ π.toRepresentation.scalarCenter ↔
      ‖π.toRepresentation.character g‖ = Module.finrank ℂ V := by
  let ρ : Representation ℂ G V := π.toRepresentation
  set d : ℕ := Module.finrank ℂ V
  constructor
  · intro hg
    obtain ⟨u, hu⟩ := Representation.mem_scalarCenter_iff.mp hg
    by_cases hd : d = 0
    · have : Subsingleton V := Module.finrank_zero_iff.mp hd
      have hzero : ρ g = 0 := Subsingleton.elim _ _
      rw [Representation.character, hzero, map_zero, norm_zero, hd, Nat.cast_zero]
    · have : Nontrivial V := Module.finrank_pos_iff.mp (Nat.pos_of_ne_zero hd)
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      have hvnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
      have hu_norm : ‖(u : ℂ)‖ = 1 := by
        have h1 : ‖v‖ = ‖(u : ℂ)‖ * ‖v‖ := by
          calc
            ‖v‖ = ‖π g v‖ := (hunitary.norm_map g v).symm
            _ = ‖ρ g v‖ := by rw [ContRepresentation.toRepresentation_apply π g v]
            _ = ‖((u : ℂ) • (1 : Module.End ℂ V)) v‖ := by rw [hu]
            _ = ‖(u : ℂ) • v‖ := rfl
            _ = ‖(u : ℂ)‖ * ‖v‖ := norm_smul (u : ℂ) v
        exact mul_right_cancel₀ hvnorm (h1.symm.trans (one_mul ‖v‖).symm)
      have hchar : ρ.character g = (u : ℂ) * (d : ℂ) := by
        rw [Representation.character, hu, map_smul, LinearMap.trace_one, smul_eq_mul]
      rw [hchar, norm_mul, hu_norm, one_mul, Complex.norm_natCast]
  · intro hnorm
    by_cases hd : d = 0
    · have : Subsingleton V := Module.finrank_zero_iff.mp hd
      refine Representation.mem_scalarCenter_iff.mpr ⟨1, ?_⟩
      ext v
      exact Subsingleton.elim _ _
    · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
      have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd
      set ω : ℂ := ρ.character g / (d : ℂ)
      have hω_norm : ‖ω‖ = 1 := by
        rw [norm_div, hnorm, Complex.norm_natCast, div_self hd_pos.ne']
      have hω_ne : ω ≠ 0 := norm_ne_zero_iff.mp (by rw [hω_norm]; exact one_ne_zero)
      let u : ℂˣ := Units.mk0 ω hω_ne
      let b : OrthonormalBasis (Fin d) ℂ V := stdOrthonormalBasis ℂ V
      let c : Fin d → ℂ := fun i ↦ ⟪b i, π g (b i)⟫_ℂ
      have hb_norm : ∀ i, ‖b i‖ = 1 := fun i ↦ b.orthonormal.norm_eq_one i
      have hc_norm : ∀ i, ‖c i‖ ≤ 1 := fun i ↦ by
        calc
          ‖⟪b i, π g (b i)⟫_ℂ‖ ≤ ‖b i‖ * ‖π g (b i)‖ := norm_inner_le_norm _ _
          _ = 1 * 1 := by rw [hb_norm i, hunitary.norm_map g (b i), hb_norm i]
          _ = 1 := one_mul 1
      have hsum_c : ∑ i, c i = (d : ℂ) * ω := by
        have htr : ∑ i, c i = ρ.character g := by
          rw [Representation.character, LinearMap.trace_eq_sum_inner (ρ g) b]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [ContRepresentation.toRepresentation_apply π g (b i)]
        rw [htr, mul_div_cancel₀ _ hd_ne]
      have hmul_norm : ∀ i, ‖starRingEnd ℂ ω * c i‖ ≤ 1 := fun i ↦ by
        calc
          ‖starRingEnd ℂ ω * c i‖ = ‖starRingEnd ℂ ω‖ * ‖c i‖ := norm_mul _ _
          _ = 1 * ‖c i‖ := by rw [Complex.norm_conj, hω_norm]
          _ ≤ 1 := by rw [one_mul]; exact hc_norm i
      have hre_le : ∀ i, (starRingEnd ℂ ω * c i).re ≤ 1 := fun i ↦
        (Complex.re_le_norm _).trans (hmul_norm i)
      have hω_conj_mul : starRingEnd ℂ ω * ω = 1 := by
        rw [Complex.conj_mul', hω_norm, Complex.ofReal_one, one_pow]
      have hsum_re : ∑ i : Fin d, (starRingEnd ℂ ω * c i).re = d := by
        have hmul : ∑ i : Fin d, starRingEnd ℂ ω * c i = (d : ℂ) := by
          rw [← Finset.mul_sum, hsum_c, ← mul_assoc, mul_comm (starRingEnd ℂ ω) (d : ℂ),
            mul_assoc, hω_conj_mul, mul_one]
        calc
          ∑ i : Fin d, (starRingEnd ℂ ω * c i).re
              = (∑ i : Fin d, starRingEnd ℂ ω * c i).re := (Complex.re_sum _ _).symm
          _ = ((d : ℂ)).re := congrArg Complex.re hmul
          _ = d := Complex.natCast_re d
      have hc_eq : ∀ i, c i = ω := fun i ↦ by
        have hre_i : (starRingEnd ℂ ω * c i).re = 1 :=
          eq_one_of_sum_fin_eq_card_of_le_one _ hre_le hsum_re i
        have hmul_i : starRingEnd ℂ ω * c i = 1 :=
          complex_eq_one_of_re_eq_one_of_norm_le_one hre_i (hmul_norm i)
        calc
          c i = (ω * starRingEnd ℂ ω) * c i := by
            rw [Complex.mul_conj', hω_norm, Complex.ofReal_one, one_pow, one_mul]
          _ = ω * (starRingEnd ℂ ω * c i) := mul_assoc _ _ _
          _ = ω * 1 := by rw [hmul_i]
          _ = ω := mul_one ω
      have hact : ∀ i, π g (b i) = ω • b i := fun i ↦ by
        have hdiag : (if i = i then (1 : ℂ) else 0) = 1 := by simp
        have hinner_self : ⟪π g (b i) - ω • b i, π g (b i) - ω • b i⟫_ℂ = 0 := by
          have h11 : ⟪π g (b i), π g (b i)⟫_ℂ = 1 := by
            rw [hunitary.inner_map_map g (b i) (b i), orthonormal_iff_ite.mp b.orthonormal i i,
              hdiag]
          have h12 : ⟪π g (b i), ω • b i⟫_ℂ = 1 := by
            rw [inner_smul_right, ← inner_conj_symm (𝕜 := ℂ) (π g (b i)) (b i)]
            change ω * starRingEnd ℂ (c i) = 1
            rw [hc_eq i, Complex.mul_conj', hω_norm, Complex.ofReal_one, one_pow]
          have h21 : ⟪ω • b i, π g (b i)⟫_ℂ = 1 := by
            rw [inner_smul_left]
            change starRingEnd ℂ ω * c i = 1
            rw [hc_eq i, hω_conj_mul]
          have h22 : ⟪ω • b i, ω • b i⟫_ℂ = 1 := by
            rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal i i,
              hdiag, mul_one, hω_conj_mul]
          rw [inner_sub_left, inner_sub_right, inner_sub_right, h11, h12, h21, h22]
          ring
        exact sub_eq_zero.mp (inner_self_eq_zero.mp hinner_self)
      refine Representation.mem_scalarCenter_iff.mpr ⟨u, ?_⟩
      apply b.toBasis.ext
      intro i
      change π g (b i) = ω • b i
      exact hact i

/-- For any finite-dimensional continuous unitary representation `π`, the scalar center of `π`
coincides as a subset of `G` with the character center `Representation.charCenterSet`. -/
theorem unitary_coe_scalarCenter_eq_charCenterSet {G V : Type*}
    [Group G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (π : ContRepresentation ℂ G V) (hunitary : π.IsUnitary) :
    (π.toRepresentation.scalarCenter : Set G) =
      Representation.charCenterSet π.toRepresentation.character := by
  ext g
  have h1 : ‖π.toRepresentation.character 1‖ = Module.finrank ℂ V :=
    (unitary_charCenter_mem_iff_norm_char_eq_dim π hunitary 1).mp (Subgroup.one_mem _)
  rw [SetLike.mem_coe, Representation.mem_charCenterSet_iff, h1]
  exact unitary_charCenter_mem_iff_norm_char_eq_dim π hunitary g

/-! ### Section 5: Clifford Restriction into Conjugate-Isotypic Components -/

/-- The supremum of the conjugate-isotypic components `M_{{}^g σ}` over all `g : G` equals the
entire `k[N]`-module underlying the restriction `Res_N ρ`. -/
theorem clifford_iSup_conjSubrepIsotypicComponent_eq_top {k G V : Type*}
    [Field k] [Group G] [AddCommGroup V] [Module k V]
    {N : Subgroup G} [N.Normal] (ρ : Representation k G V) [ρ.IsIrreducible]
    (σ : Subrepresentation (ρ.comp N.subtype)) (hσ : IsAtom σ) :
    ⨆ g : G, (Representation.conjSubrepIsotypicComponent ρ σ hσ g :
      Submodule k[N] (Representation.asModule (ρ.comp N.subtype))) = ⊤ := by
  have : IsSemisimpleModule k[N] (Representation.asModule (ρ.comp N.subtype)) :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).mp
      (Representation.isSemisimpleRepresentation_comp_subtype_of_isAtom ρ hσ)
  rw [← sSup_range]
  have hrange :
      (Set.range fun g : G ↦ (Representation.conjSubrepIsotypicComponent ρ σ hσ g :
        Submodule k[N] (Representation.asModule (ρ.comp N.subtype)))) =
        isotypicComponents k[N] (Representation.asModule (ρ.comp N.subtype)) := by
    ext M
    simp only [Set.mem_range, Representation.coe_conjSubrepIsotypicComponent]
    rw [Representation.isotypicComponents_eq_range ρ hσ, Set.mem_range]
  rw [hrange, sSup_isotypicComponents]

private lemma iSupIndep_comp_equiv {ι ι' α : Type*} [CompleteLattice α]
    {f : ι → α} (hf : iSupIndep f) (e : ι' ≃ ι) :
    iSupIndep (fun i' ↦ f (e i')) := by
  rw [iSupIndep_def] at hf ⊢
  intro i'
  refine (hf (e i')).mono_right ?_
  refine iSup₂_le fun j' hj' ↦ ?_
  exact le_iSup₂ (f := fun j _ ↦ f j) (e j') (e.injective.ne hj')

/-- The conjugate-isotypic components indexed by coset representatives `Quotient.out q` of the
inertia quotient `G ⧸ TauCeti.inertia (FDRep.of σ.toRepresentation)` are independent. -/
theorem clifford_iSupIndep_conjSubrepIsotypicComponent {k : Type u} {G : Type v} {V : Type u}
    [Field k] [Group G] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {N : Subgroup G} [N.Normal] (ρ : Representation k G V) [ρ.IsIrreducible]
    (σ : Subrepresentation (ρ.comp N.subtype)) (hσ : IsAtom σ) :
    iSupIndep fun q : G ⧸ TauCeti.inertia (FDRep.of σ.toRepresentation) ↦
      (Representation.conjSubrepIsotypicComponent ρ σ hσ (Quotient.out q) :
        Submodule k[N] (Representation.asModule (ρ.comp N.subtype))) := by
  let e := (ρ.isotypicComponentsEquivQuotientInertia σ hσ).symm
  have he : (fun q : G ⧸ TauCeti.inertia (FDRep.of σ.toRepresentation) ↦
      (Representation.conjSubrepIsotypicComponent ρ σ hσ (Quotient.out q) :
        Submodule k[N] (Representation.asModule (ρ.comp N.subtype)))) =
      fun q ↦ (e q : Submodule k[N] (Representation.asModule (ρ.comp N.subtype))) := by
    funext q
    have hq : e q = ρ.conjSubrepIsotypicComponent σ hσ (Quotient.out q) := by
      conv_lhs => rw [← Quotient.out_eq' q]
      exact ρ.isotypicComponentsEquivQuotientInertia_symm_mk σ hσ (Quotient.out q)
    rw [hq]
  rw [he]
  exact iSupIndep_comp_equiv
    ((sSupIndep_iff _).mp (sSupIndep_isotypicComponents k[N]
      (Representation.asModule (ρ.comp N.subtype)))) e

/-- The `k[N]`-module underlying `Res_N ρ` decomposes as an internal direct sum of the
conjugate-isotypic components indexed by the inertia quotient `G ⧸ TauCeti.inertia V`. -/
theorem clifford_isInternal_conjSubrepIsotypicComponent {k : Type u} {G : Type v} {V : Type u}
    [Field k] [Group G] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {N : Subgroup G} [N.Normal] (ρ : Representation k G V) [ρ.IsIrreducible]
    (σ : Subrepresentation (ρ.comp N.subtype)) (hσ : IsAtom σ) :
    let _ : DecidableEq (G ⧸ TauCeti.inertia (FDRep.of σ.toRepresentation)) :=
      Classical.decEq _
    DirectSum.IsInternal fun q : G ⧸ TauCeti.inertia (FDRep.of σ.toRepresentation) ↦
      (Representation.conjSubrepIsotypicComponent ρ σ hσ (Quotient.out q) :
        Submodule k[N] (Representation.asModule (ρ.comp N.subtype))) := by
  intro _
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨clifford_iSupIndep_conjSubrepIsotypicComponent ρ σ hσ, ?_⟩
  apply le_antisymm le_top
  rw [← clifford_iSup_conjSubrepIsotypicComponent_eq_top ρ σ hσ]
  refine iSup_le fun g ↦ ?_
  have hcoset : (QuotientGroup.mk g : G ⧸ TauCeti.inertia (FDRep.of σ.toRepresentation)).out⁻¹ *
      g ∈ TauCeti.inertia (FDRep.of σ.toRepresentation) := by
    rw [← QuotientGroup.eq]
    exact Quotient.out_eq' (QuotientGroup.mk g)
  have hcomp : Representation.conjSubrepIsotypicComponent ρ σ hσ
      (Quotient.out (QuotientGroup.mk g)) =
      Representation.conjSubrepIsotypicComponent ρ σ hσ g :=
    (Representation.conjSubrepIsotypicComponent_eq_iff ρ σ hσ _ g).mpr hcoset
  rw [← hcomp]
  exact le_iSup
    (fun q : G ⧸ TauCeti.inertia (FDRep.of σ.toRepresentation) ↦
      (Representation.conjSubrepIsotypicComponent ρ σ hσ (Quotient.out q) :
        Submodule k[N] (Representation.asModule (ρ.comp N.subtype))))
    (QuotientGroup.mk g)

/-- Clifford's theorem, character form via `FDRep.cliffordSum`: for a simple finite-dimensional
representation `W` of `G` over an algebraically closed field `k`, `Res_N W ≅ V.cliffordSum e`
and `W.character x = e * ∑ᶠ q, ({}^{out q} V).character x` for all `x ∈ N`. -/
theorem clifford_restrict_character_eq {k G : Type*} [Field k] [Group G]
    [IsAlgClosed k] {N : Subgroup G} [N.Normal] (hG : IsUnit (Nat.card G : k))
    (W : FDRep k G) [CategoryTheory.Simple W] :
    ∃ (V : FDRep k N) (_ : CategoryTheory.Simple V)
      (hfinite : Finite (G ⧸ TauCeti.inertia V)),
      let _ := hfinite
      ∃ e : ℕ, e ≠ 0 ∧
        Nonempty (Subgroup.resFDRep N W ≅ V.cliffordSum e) ∧
        ∀ x : N, W.character (x : G) =
          (e : k) * ∑ᶠ q : G ⧸ TauCeti.inertia V,
            (TauCeti.conjNormalFDRep (Quotient.out q) V).character x := by
  have : Invertible (Nat.card G : k) := hG.invertible
  obtain ⟨V, hV, hfinite, e, he, ⟨iso⟩⟩ := FDRep.clifford_restrict_iso (N := N) W
  refine ⟨V, hV, hfinite, e, he, ⟨iso⟩, fun x ↦ ?_⟩
  change W.character (N.subtype x) = _
  rw [← FDRep.character_actionRes W N.subtype x, FDRep.char_iso iso,
    FDRep.character_cliffordSum]

private theorem finite_quotient_inertia {k : Type u} {G : Type v} [Field k] [Group G] {X : Type u}
    [AddCommGroup X] [Module k X] {N : Subgroup G} [N.Normal] (ρ : Representation k G X)
    [FiniteDimensional k X] [ρ.IsIrreducible] (σ : Subrepresentation (ρ.comp N.subtype))
    (hσ : IsAtom σ) : Finite (G ⧸ TauCeti.inertia (FDRep.of σ.toRepresentation)) :=
  have : IsNoetherian k[N] (Representation.asModule (ρ.comp N.subtype)) :=
    isNoetherian_of_tower k inferInstance
  .of_equiv _ (ρ.isotypicComponentsEquivQuotientInertia σ hσ)

private noncomputable def cliffordComponentEquiv
    {k : Type u} {G : Type v} [Field k] [IsAlgClosed k] [Group G]
    {X : Type u} [AddCommGroup X] [Module k X] {N : Subgroup G} [N.Normal]
    (ρ : Representation k G X) [FiniteDimensional k X] [ρ.IsIrreducible]
    (σ : Subrepresentation (ρ.comp N.subtype)) (hσ : IsAtom σ) (e : ℕ)
    (hcommon : ∀ τ : Subrepresentation (ρ.comp N.subtype), IsAtom τ →
      Module.finrank k
        (τ.asSubmodule →ₗ[k[N]] Representation.asModule (ρ.comp N.subtype)) = e)
    (q : G ⧸ TauCeti.inertia (FDRep.of σ.toRepresentation)) :
    ((ρ.isotypicComponentsEquivQuotientInertia σ hσ).symm q).1 ≃ₗ[k[N]]
      Fin e → Representation.asModule
        (TauCeti.conjNormalFDRep (Quotient.out q) (FDRep.of σ.toRepresentation)).ρ := by
  let g : G := Quotient.out q
  have hq : QuotientGroup.mk g = q := Quotient.out_eq' q
  have hc : (ρ.isotypicComponentsEquivQuotientInertia σ hσ).symm q =
      ρ.conjSubrepIsotypicComponent σ hσ g := by
    rw [← hq]
    exact ρ.isotypicComponentsEquivQuotientInertia_symm_mk σ hσ g
  let τ := Representation.conjSubrep ρ g σ
  have hτ : IsAtom τ := Representation.isAtom_conjSubrep_iff.mpr hσ
  have : IsSimpleModule k[N] τ.asSubmodule :=
    Subrepresentation.isSimpleModule_asSubmodule_iff.mpr hτ
  have : FiniteDimensional k τ.asSubmodule :=
    Module.Finite.of_injective (τ.asSubmodule.subtype.restrictScalars k) Subtype.val_injective
  let eComp := (TauCeti.nonempty_linearEquiv_isotypicComponent
    (k := k) (A := k[N])
    (M := Representation.asModule (ρ.comp N.subtype)) (S := τ.asSubmodule)).some
  have hmult : Module.finrank k
      (τ.asSubmodule →ₗ[k[N]] Representation.asModule (ρ.comp N.subtype)) = e :=
    hcommon τ hτ
  rw [hmult] at eComp
  let i := Representation.fdRepIsoConjSubrep ρ g σ
  let iRep := (TauCeti.nonempty_fdRepIso_iff.mp ⟨i⟩).some
  let eConj : τ.asSubmodule ≃ₗ[k[N]] Representation.asModule
      (TauCeti.conjNormalFDRep g (FDRep.of σ.toRepresentation)).ρ :=
    (Subrepresentation.asModuleEquivAsSubmodule τ).symm.trans
      (TauCeti.Representation.asModuleLinearEquivOfEquiv iRep)
  rw [hc, Representation.coe_conjSubrepIsotypicComponent]
  simpa only [τ, g] using eComp.trans (LinearEquiv.piCongrRight fun _ ↦ eConj)

private noncomputable def cliffordRestrictAsModuleEquivPi
    {k : Type u} {G : Type v} [Field k] [IsAlgClosed k] [Group G]
    {X : Type u} [AddCommGroup X] [Module k X] {N : Subgroup G} [N.Normal]
    (ρ : Representation k G X) [FiniteDimensional k X] [ρ.IsIrreducible]
    (σ : Subrepresentation (ρ.comp N.subtype)) (hσ : IsAtom σ) (e : ℕ)
    (hcommon : ∀ τ : Subrepresentation (ρ.comp N.subtype), IsAtom τ →
      Module.finrank k
        (τ.asSubmodule →ₗ[k[N]] Representation.asModule (ρ.comp N.subtype)) = e) :
    Representation.asModule (ρ.comp N.subtype) ≃ₗ[k[N]]
      ((q : G ⧸ TauCeti.inertia (FDRep.of σ.toRepresentation)) → Fin e →
        Representation.asModule
          (TauCeti.conjNormalFDRep (Quotient.out q) (FDRep.of σ.toRepresentation)).ρ) :=
  let M := Representation.asModule (ρ.comp N.subtype)
  have : IsSemisimpleModule k[N] M :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).mp
      (Representation.isSemisimpleRepresentation_comp_subtype ρ)
  have : IsNoetherian k[N] M := isNoetherian_of_tower k inferInstance
  let _ : Fintype (isotypicComponents k[N] M) := Fintype.ofFinite _
  IsSemisimpleModule.linearEquivIsotypicComponents k[N] M ≪≫ₗ
    DFinsupp.linearEquivFunOnFintype ≪≫ₗ
    .piCongrLeft' k[N] (fun c ↦ c.1) (ρ.isotypicComponentsEquivQuotientInertia σ hσ) ≪≫ₗ
    .piCongrRight (cliffordComponentEquiv ρ σ hσ e hcommon)

private theorem det_ofModule'_asModule {k G V : Type*} [CommRing k] [Monoid G]
    [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (x : G) :
    LinearMap.det (Representation.ofModule' (k := k) (G := G) ρ.asModule x) =
      LinearMap.det (ρ x) := by
  have h : Representation.ofModule' (k := k) (G := G) ρ.asModule x =
      (ρ.asModuleEquiv.symm : V →ₗ[k] ρ.asModule) ∘ₗ (ρ x) ∘ₗ
        (ρ.asModuleEquiv : ρ.asModule →ₗ[k] V) := by
    ext v
    change MonoidAlgebra.single x (1 : k) • v =
      ρ.asModuleEquiv.symm (ρ x (ρ.asModuleEquiv v))
    rw [← MonoidAlgebra.of_apply, Representation.asModuleEquiv_symm_map_rho,
      ρ.asModuleEquiv.symm_apply_apply]
  rw [h]
  exact LinearMap.det_conj (ρ x) ρ.asModuleEquiv.symm

/-- The determinant character of the restriction of a simple finite-dimensional representation `W`
along a normal subgroup `N` equals the product over inertia cosets of the `e`-th powers of the
determinant characters of the conjugate constituents. -/
theorem clifford_restrict_detChar_eq {k G : Type*} [Field k] [Group G]
    [IsAlgClosed k] {N : Subgroup G} [N.Normal] (hG : IsUnit (Nat.card G : k))
    (W : FDRep k G) [CategoryTheory.Simple W] :
    ∃ (V : FDRep k N) (_ : CategoryTheory.Simple V)
      (hfinite : Finite (G ⧸ TauCeti.inertia V)),
      let _ := hfinite
      let _ : Fintype (G ⧸ TauCeti.inertia V) := Fintype.ofFinite _
      ∃ e : ℕ, e ≠ 0 ∧
        (FDRep.detChar W).comp N.subtype =
          ∏ q : G ⧸ TauCeti.inertia V,
            (FDRep.detChar (TauCeti.conjNormalFDRep (Quotient.out q) V)) ^ e := by
  have : Invertible (Nat.card G : k) := hG.invertible
  have : Representation.IsIrreducible W.ρ := FDRep.isIrreducible_of_simple W
  obtain ⟨σ, hσ, -⟩ :=
    Representation.exists_isAtom_forall_nonempty_linearEquiv_conjSubrep (N := N) W.ρ
  let V : FDRep k N := FDRep.of σ.toRepresentation
  have : Representation.IsIrreducible V.ρ :=
    Representation.isIrreducible_toRepresentation_of_isAtom hσ
  have : CategoryTheory.Simple V := FDRep.simple_of_isIrreducible V
  obtain ⟨e, he, hcommon⟩ := Representation.exists_forall_finrank_linearMap_eq (N := N) W.ρ
  have hfinite : Finite (G ⧸ TauCeti.inertia V) := finite_quotient_inertia W.ρ σ hσ
  let ePi := cliffordRestrictAsModuleEquivPi W.ρ σ hσ e hcommon
  let _ : Fintype (G ⧸ TauCeti.inertia V) := Fintype.ofFinite _
  refine ⟨V, inferInstance, hfinite, e, he.ne', ?_⟩
  let M : (G ⧸ TauCeti.inertia V) → Type _ := fun q ↦
    Representation.asModule (TauCeti.conjNormalFDRep (Quotient.out q) V).ρ
  let ρPi : Representation k N ((q : G ⧸ TauCeti.inertia V) → Fin e → M q) :=
    Representation.ofModule' ((q : G ⧸ TauCeti.inertia V) → Fin e → M q)
  have hequiv : Representation.Equiv (W.ρ.comp N.subtype) ρPi :=
    TauCeti.Representation.equivOfAsModuleLinearEquiv
      (ePi.trans (TauCeti.Representation.ofModule'AsModuleEquiv _).symm)
  have hdet_res : (FDRep.detChar W).comp N.subtype = Representation.detChar ρPi := by
    rw [← FDRep.detChar_actionRes N.subtype W, FDRep.detChar_def]
    exact Representation.detChar_eq_of_equiv hequiv
  rw [hdet_res]
  ext x
  have : ∀ q, FiniteDimensional k (M q) := fun q ↦
    LinearEquiv.finiteDimensional
      (Representation.asModuleEquiv (TauCeti.conjNormalFDRep (Quotient.out q) V).ρ)
  have : ∀ q, FiniteDimensional k (Fin e → M q) := fun _ ↦ inferInstance
  have hpi : ρPi x = LinearMap.piMap (fun q : G ⧸ TauCeti.inertia V ↦
      LinearMap.piMap (fun _ : Fin e ↦
        Representation.ofModule' (k := k) (G := N) (M q) x)) := by
    ext f q i
    rfl
  have hrhs : ((∏ q : G ⧸ TauCeti.inertia V,
      (FDRep.detChar (TauCeti.conjNormalFDRep (Quotient.out q) V)) ^ e) x : k) =
      ∏ q : G ⧸ TauCeti.inertia V,
        (LinearMap.det ((TauCeti.conjNormalFDRep (Quotient.out q) V).ρ x)) ^ e := by
    simp
  rw [Representation.coe_detChar_apply, hpi, LinearMap.det_piMap, hrhs]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  rw [LinearMap.det_piMap, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact congrArg (· ^ e)
    (det_ofModule'_asModule (TauCeti.conjNormalFDRep (Quotient.out q) V).ρ x)

/-! ### Section 6: Non-Vacuity Witness -/

/-- Concrete non-vacuity witness on `DihedralGroup 4`: the two-dimensional irreducible
representation induced from a faithful linear character of the rotation subgroup has nontrivial
character center (`r 2 ∈ Z(χ)` with `r 2 ≠ 1`, while `sr 0 ∉ Z(χ)`), nontrivial determinant
character (`detChar W ≠ 1`), and nontrivial conjugate transport on `TauCeti.dihedralRotations 4`.
-/
theorem exists_conjRep_dihedral_witness :
    ∃ (W : FDRep ℂ (DihedralGroup 4)),
      CategoryTheory.Simple W ∧
      Module.finrank ℂ W = 2 ∧
      (∃ g : DihedralGroup 4, g ≠ 1 ∧ g ∈ Representation.charCenterSet W.character) ∧
      (∃ g : DihedralGroup 4, g ∉ Representation.charCenterSet W.character) ∧
      FDRep.detChar W ≠ 1 ∧
      ∃ (A : FDRep ℂ (TauCeti.dihedralRotations 4)) (s : DihedralGroup 4),
        (TauCeti.conjNormalFDRep s A).character ≠ A.character ∧
        FDRep.detChar (TauCeti.conjNormalFDRep s A) ≠ FDRep.detChar A := by
  let A : FDRep ℂ (TauCeti.dihedralRotations 4) :=
    FDRep.ofLinearCharacter TauCeti.dihedralGroupFourRotationChar
  let W : FDRep ℂ (DihedralGroup 4) := TauCeti.indFDRep A
  have hA_char : ∀ y : TauCeti.dihedralRotations 4,
      A.character y = (TauCeti.dihedralGroupFourRotationChar y : ℂ) := fun y ↦ by
    simp [A]
  have hsimple : CategoryTheory.Simple W :=
    TauCeti.simple_indFDRep_ofLinearCharacter_dihedralGroupFourRotationChar
  have hdim : Module.finrank ℂ W = 2 :=
    TauCeti.finrank_indFDRep_ofLinearCharacter_dihedralGroupFourRotationChar
  have hchar_one : W.character 1 = 2 := by
    rw [← FDRep.character_ρ, Representation.char_one, hdim]
    norm_num
  have hchar_sr : W.character (DihedralGroup.sr 0) = 0 :=
    TauCeti.character_indFDRep_eq_zero_of_notMem A (TauCeti.sr_notMem_dihedralRotations 0)
  have hnot_mem : DihedralGroup.sr 0 ∉ Representation.charCenterSet W.character := by
    rw [Representation.mem_charCenterSet_iff, hchar_sr, hchar_one, norm_zero]
    norm_num
  have hchar_r2 : W.character (DihedralGroup.r 2) = -2 := by
    classical
    rw [TauCeti.character_indFDRep_sum_quotient]
    have hconj : ∀ t : DihedralGroup 4 ⧸ TauCeti.dihedralRotations 4,
        (Quotient.out t)⁻¹ * DihedralGroup.r 2 * Quotient.out t = DihedralGroup.r 2 := by
      intro t
      have hall : ∀ g : DihedralGroup 4,
          g⁻¹ * DihedralGroup.r 2 * g = DihedralGroup.r 2 := by decide
      exact hall (Quotient.out t)
    have hterm : ∀ t : DihedralGroup 4 ⧸ TauCeti.dihedralRotations 4,
        (if h : (Quotient.out t)⁻¹ * DihedralGroup.r 2 * Quotient.out t ∈
            TauCeti.dihedralRotations 4
          then A.character ⟨(Quotient.out t)⁻¹ * DihedralGroup.r 2 * Quotient.out t, h⟩
          else 0) = (-1 : ℂ) := by
      intro t
      have hmem : (Quotient.out t)⁻¹ * DihedralGroup.r 2 * Quotient.out t ∈
          TauCeti.dihedralRotations 4 := by
        rw [hconj t]
        exact TauCeti.r_mem_dihedralRotations 2
      rw [dite_eq_left hmem]
      have hsub : (⟨(Quotient.out t)⁻¹ * DihedralGroup.r 2 * Quotient.out t, hmem⟩ :
          TauCeti.dihedralRotations 4) =
          ⟨DihedralGroup.r 2, TauCeti.r_mem_dihedralRotations 2⟩ :=
        Subtype.ext (hconj t)
      rw [hsub, hA_char, TauCeti.coe_dihedralGroupFourRotationChar_r (2 : ZMod 4)]
      have hval2 : (2 : ZMod 4).val = 2 := by decide
      rw [hval2, Complex.I_sq]
    simp_rw [hterm]
    let _ : Fintype (DihedralGroup 4 ⧸ TauCeti.dihedralRotations 4) := Fintype.ofFinite _
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : Fintype.card (DihedralGroup 4 ⧸ TauCeti.dihedralRotations 4) = 2 := by
      rw [← Nat.card_eq_fintype_card]
      exact TauCeti.index_dihedralRotations 4
    rw [hcard]
    norm_num
  have hmem_r2 : DihedralGroup.r 2 ∈ Representation.charCenterSet W.character := by
    rw [Representation.mem_charCenterSet_iff, hchar_r2, hchar_one]
    norm_num
  have hr2_ne : (DihedralGroup.r 2 : DihedralGroup 4) ≠ 1 := by decide
  have hdet_ne : FDRep.detChar W ≠ 1 := by
    intro hdet1
    have hcoe : ((FDRep.detChar W (DihedralGroup.sr 0) : ℂˣ) : ℂ) = 1 := by
      rw [hdet1, MonoidHom.one_apply, Units.val_one]
    have hformula : ((FDRep.detChar W (DihedralGroup.sr 0) : ℂˣ) : ℂ) =
        (W.character (DihedralGroup.sr 0) ^ 2 -
          W.character ((DihedralGroup.sr 0) ^ 2)) / 2 :=
      Representation.coe_detChar_eq_of_finrank_eq_two W.ρ hdim (by norm_num)
        (DihedralGroup.sr 0)
    have hsr_sq : (DihedralGroup.sr 0 : DihedralGroup 4) ^ 2 = 1 := by decide
    rw [hformula, hchar_sr, hsr_sq, hchar_one] at hcoe
    norm_num at hcoe
  refine ⟨W, hsimple, hdim, ⟨DihedralGroup.r 2, hr2_ne, hmem_r2⟩,
    ⟨DihedralGroup.sr 0, hnot_mem⟩, hdet_ne, A, DihedralGroup.sr 0, ?_, ?_⟩
  · intro hchar_eq
    let r1 : TauCeti.dihedralRotations 4 :=
      ⟨DihedralGroup.r 1, TauCeti.r_mem_dihedralRotations 1⟩
    have hval := congrFun hchar_eq r1
    rw [conjNormalFDRep_character_eq] at hval
    have hinv_not : (DihedralGroup.sr 0 : DihedralGroup 4)⁻¹ ∉ TauCeti.dihedralRotations 4 :=
      fun h ↦ TauCeti.sr_notMem_dihedralRotations 0
        ((TauCeti.dihedralRotations 4).inv_mem_iff.mp h)
    rw [TauCeti.conjNormal_eq_inv_of_notMem_dihedralRotations hinv_not] at hval
    have hr1_inv : r1⁻¹ = ⟨DihedralGroup.r 3, TauCeti.r_mem_dihedralRotations 3⟩ := by
      ext
      decide
    rw [hr1_inv, hA_char, hA_char, TauCeti.coe_dihedralGroupFourRotationChar_r (3 : ZMod 4),
      TauCeti.coe_dihedralGroupFourRotationChar_r (1 : ZMod 4)] at hval
    have hi3 : Complex.I ^ (3 : ZMod 4).val = -Complex.I := by
      have hval3 : (3 : ZMod 4).val = 3 := by decide
      rw [hval3]
      calc
        Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
        _ = (-1) * Complex.I := by rw [Complex.I_sq]
        _ = -Complex.I := by ring
    have hi1 : Complex.I ^ (1 : ZMod 4).val = Complex.I := by
      have hval1 : (1 : ZMod 4).val = 1 := by decide
      rw [hval1, pow_one]
    rw [hi3, hi1] at hval
    have him := congrArg Complex.im hval
    simp only [Complex.neg_im, Complex.I_im] at him
    norm_num at him
  · intro hdet_eq
    let r1 : TauCeti.dihedralRotations 4 :=
      ⟨DihedralGroup.r 1, TauCeti.r_mem_dihedralRotations 1⟩
    have hval := congrArg (fun χ : TauCeti.dihedralRotations 4 →* ℂˣ ↦ (χ r1 : ℂ)) hdet_eq
    rw [conjNormalFDRep_detChar_eq, FDRep.detChar_ofLinearCharacter,
      MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] at hval
    have hinv_not : (DihedralGroup.sr 0 : DihedralGroup 4)⁻¹ ∉ TauCeti.dihedralRotations 4 :=
      fun h ↦ TauCeti.sr_notMem_dihedralRotations 0
        ((TauCeti.dihedralRotations 4).inv_mem_iff.mp h)
    rw [TauCeti.conjNormal_eq_inv_of_notMem_dihedralRotations hinv_not] at hval
    have hr1_inv : r1⁻¹ = ⟨DihedralGroup.r 3, TauCeti.r_mem_dihedralRotations 3⟩ := by
      ext
      decide
    rw [hr1_inv, TauCeti.coe_dihedralGroupFourRotationChar_r (3 : ZMod 4),
      TauCeti.coe_dihedralGroupFourRotationChar_r (1 : ZMod 4)] at hval
    have hi3 : Complex.I ^ (3 : ZMod 4).val = -Complex.I := by
      have hval3 : (3 : ZMod 4).val = 3 := by decide
      rw [hval3]
      calc
        Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
        _ = (-1) * Complex.I := by rw [Complex.I_sq]
        _ = -Complex.I := by ring
    have hi1 : Complex.I ^ (1 : ZMod 4).val = Complex.I := by
      have hval1 : (1 : ZMod 4).val = 1 := by decide
      rw [hval1, pow_one]
    rw [hi3, hi1] at hval
    have him := congrArg Complex.im hval
    simp only [Complex.neg_im, Complex.I_im] at him
    norm_num at him

end

end RepresentationTheory.PeterWeylCharInterop
