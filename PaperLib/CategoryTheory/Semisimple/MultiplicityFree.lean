module

public import PaperLib.CategoryTheory.Linear.Prod
public import PaperLib.CategoryTheory.Semisimple.Permanence.Prod
public import TauCeti.Algebra.Category.FGModuleCat.Semisimple

import PaperLib.CategoryTheory.Semisimple.Functor
import PaperLib.CategoryTheory.Semisimple.Homological
import PaperLib.CategoryTheory.Semisimple.Isotypic
import TauCeti.Algebra.Category.FGModuleCat.Basic

/-!
# Bilinear Hom-Dimension Formula and Multiplicity-Free Objects in Semisimple Categories

This module develops multiplicity-free objects (`TauCeti.IsMultiplicityFree`) and bilinear
Hom-space dimension formulas in finite semisimple abelian categories:

1. **General multiplicity-free permanence and endomorphism commutativity**: an object `X` in a
   finite semisimple abelian category `C` is multiplicity-free (`simpleMultiplicities X S ≤ 1` for
   all `S : SimpleClasses C`) if and only if the sum of its simple multiplicities over its support
   equals the cardinality of its support; zero objects, simple objects, subobjects, and quotients of
   multiplicity-free objects are multiplicity-free, and commutativity of `End X` forces `X` to be
   multiplicity-free without any ground-field hypothesis.
2. **Bilinear Hom-dimension formula and split characterizations**: over an algebraically closed
   field `k` with finite-dimensional morphism spaces, `Module.finrank k (X ⟶ Y)` equals the
   symmetric inner product `∑ S ∈ (simpleMultiplicities X).support, m_S(X) * m_S(Y)` (yielding
   `finrank_hom_symm` and `finrank_end_eq_sum_sq_simpleMultiplicities`), `finrank k (X ⟶ X) = 0`
   characterizes zero objects, `finrank k (X ⟶ X) = 1` characterizes simple objects, and
   `IsMultiplicityFree X`, commutativity of `End X`, and
   `finrank k (X ⟶ X) = ∑ S ∈ (simpleMultiplicities X).support, m_S(X)` are equivalent.
3. **Concrete separating witnesses in `FGModuleCat.{0} ℚ × FGModuleCat.{0} ℚ`**: `(ℚ, ℚ)` is
   nonzero, non-simple, and multiplicity-free with commutative `2`-dimensional endomorphism
   `ℚ`-algebra isomorphic to `ℚ × ℚ`, whereas `(ℚ², 0)` is not multiplicity-free and has
   noncommutative `4`-dimensional endomorphism `ℚ`-algebra isomorphic to
   `Matrix (Fin 2) (Fin 2) ℚ`.

## Main declarations

* `TauCeti.IsMultiplicityFree`, `TauCeti.isMultiplicityFree_def`,
  `TauCeti.isMultiplicityFree_iff`, `TauCeti.IsMultiplicityFree.of_iso`,
  `TauCeti.isMultiplicityFree_iff_of_iso`, `TauCeti.isMultiplicityFree_iff_sum_support_eq_card`,
  `TauCeti.isMultiplicityFree_of_isZero`, `TauCeti.isMultiplicityFree_zero`,
  `TauCeti.isMultiplicityFree_of_simple`, `TauCeti.isMultiplicityFree_of_mono`,
  `TauCeti.isMultiplicityFree_of_epi`, `TauCeti.isMultiplicityFree_of_comm_end`.
* `TauCeti.finrank_hom_eq_sum_simpleMultiplicities`, `TauCeti.finrank_hom_symm`,
  `TauCeti.finrank_end_eq_sum_sq_simpleMultiplicities`, `TauCeti.finrank_end_eq_zero_iff`,
  `TauCeti.finrank_end_eq_one_iff`, `TauCeti.comm_end_of_isMultiplicityFree`,
  `TauCeti.isMultiplicityFree_iff_comm_end`, `TauCeti.isMultiplicityFree_iff_finrank_end_eq_sum`,
  `TauCeti.isMultiplicityFree_tfae`.
* `TauCeti.isMultiplicityFree_fgModuleCat_rat`,
  `TauCeti.not_isMultiplicityFree_fgModuleCat_rat_prod`,
  `TauCeti.fgModuleCat_rat_prod_diag_multiplicityFree_witness`,
  `TauCeti.fgModuleCat_rat_prod_rankTwo_not_multiplicityFree_witness`.
-/

@[expose] public section

noncomputable section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

universe v u w

section MultiplicityFree

open scoped ZeroObject

section General

variable {C : Type u} [Category.{v} C] [Abelian C] [IsFiniteSemisimpleCategory C]

attribute [local instance] Abelian.hasFiniteBiproducts

/-- An object `X` in a finite semisimple abelian category is multiplicity-free if every simple
isomorphism class `S : SimpleClasses C` occurs in `X` with multiplicity at most `1`. -/
def IsMultiplicityFree (X : C) : Prop :=
  ∀ S : SimpleClasses C, simpleMultiplicities X S ≤ 1

/-- Definitional unfolding of `IsMultiplicityFree X`. -/
theorem isMultiplicityFree_def (X : C) :
    IsMultiplicityFree X = (∀ S : SimpleClasses C, simpleMultiplicities X S ≤ 1) := rfl

/-- Multiplicities characterization of `IsMultiplicityFree X`. -/
@[grind =]
theorem isMultiplicityFree_iff (X : C) :
    IsMultiplicityFree X ↔ ∀ S : SimpleClasses C, simpleMultiplicities X S ≤ 1 := Iff.rfl

/-- `IsMultiplicityFree` is preserved across isomorphisms. -/
theorem IsMultiplicityFree.of_iso {X Y : C} (e : X ≅ Y) (hX : IsMultiplicityFree X) :
    IsMultiplicityFree Y := fun S ↦ by rw [← simpleMultiplicities_eq_of_iso e]; exact hX S

/-- Isomorphic objects are multiplicity-free simultaneously. -/
theorem isMultiplicityFree_iff_of_iso {X Y : C} (e : X ≅ Y) :
    IsMultiplicityFree X ↔ IsMultiplicityFree Y :=
  ⟨IsMultiplicityFree.of_iso e, IsMultiplicityFree.of_iso e.symm⟩

/-- An object `X` is multiplicity-free if and only if the sum of its simple multiplicities over its
support equals the cardinality of its support. -/
theorem isMultiplicityFree_iff_sum_support_eq_card (X : C) :
    IsMultiplicityFree X ↔
      ∑ S ∈ (simpleMultiplicities X).support, simpleMultiplicities X S =
        (simpleMultiplicities X).support.card := by
  have hge : ∀ S ∈ (simpleMultiplicities X).support, 1 ≤ simpleMultiplicities X S :=
    fun S hS ↦ Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hS)
  have hcard : (simpleMultiplicities X).support.card =
      ∑ _ ∈ (simpleMultiplicities X).support, 1 := by simp
  rw [hcard, eq_comm, Finset.sum_eq_sum_iff_of_le hge, isMultiplicityFree_iff]
  refine ⟨fun h S hS ↦ ?_, fun h S ↦ ?_⟩
  · have := hge S hS; have := h S; omega
  · by_cases hS : S ∈ (simpleMultiplicities X).support
    · exact le_of_eq (h S hS).symm
    · rw [Finsupp.notMem_support_iff.mp hS]; exact Nat.zero_le 1

/-- Every zero object in a finite semisimple abelian category is multiplicity-free. -/
theorem isMultiplicityFree_of_isZero {X : C} (hX : IsZero X) : IsMultiplicityFree X := fun S ↦ by
  rw [(simpleMultiplicities_eq_zero_iff X).mpr hX, Finsupp.zero_apply]; exact Nat.zero_le 1

/-- The canonical zero object `0 : C` is multiplicity-free. -/
theorem isMultiplicityFree_zero : IsMultiplicityFree (0 : C) :=
  isMultiplicityFree_of_isZero (isZero_zero C)

/-- Every simple object in a finite semisimple abelian category is multiplicity-free. -/
theorem isMultiplicityFree_of_simple (X : C) [Simple X] : IsMultiplicityFree X := fun S ↦ by
  classical rw [simpleMultiplicities_simple, Finsupp.single_apply]; split_ifs <;> omega

/-- Every subobject (source of a monomorphism) of a multiplicity-free object is
multiplicity-free. -/
theorem isMultiplicityFree_of_mono {Y X : C} (m : Y ⟶ X) [Mono m] (hX : IsMultiplicityFree X) :
    IsMultiplicityFree Y := by
  let _ : HasBinaryBiproducts C := hasBinaryBiproducts_of_finite_biproducts C
  have := isSplitMono_of_mono m
  let e : X ≅ Y ⊞ cokernel m :=
    biprod.uniqueUpToIso _ _
      (isBilimitBinaryBiconeOfIsSplitMonoOfCokernel (cokernelIsCokernel m))
  intro S
  have hsum : simpleMultiplicities X S =
      simpleMultiplicities Y S + simpleMultiplicities (cokernel m) S := by
    rw [simpleMultiplicities_eq_of_iso e, simpleMultiplicities_biprod, Finsupp.add_apply]
  have := hX S; omega

/-- Every quotient (target of an epimorphism) of a multiplicity-free object is
multiplicity-free. -/
theorem isMultiplicityFree_of_epi {X Y : C} (p : X ⟶ Y) [Epi p] (hX : IsMultiplicityFree X) :
    IsMultiplicityFree Y := by
  have := IsFiniteSemisimpleCategory.isSplitEpi_of_epi p
  exact isMultiplicityFree_of_mono (section_ p) hX

/-- If the endomorphism ring `End X` of `X` is commutative (`f ≫ g = g ≫ f` for all
`f, g : X ⟶ X`), then `X` is multiplicity-free. -/
theorem isMultiplicityFree_of_comm_end {X : C}
    (hcomm : ∀ f g : X ⟶ X, f ≫ g = g ≫ f) : IsMultiplicityFree X := by
  by_contra hnot
  rw [isMultiplicityFree_iff] at hnot; push Not at hnot
  obtain ⟨S, hS⟩ := hnot
  let n : ℕ := simpleMultiplicities X S
  have hn : 2 ≤ n := hS
  let eIso := isotypicObjIsoBiproduct S X
  let fFam : Fin n → C := fun _ ↦ S.repr
  let i0 : Fin n := ⟨0, by omega⟩; let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := fun h ↦ Nat.zero_ne_one (congrArg Fin.val h)
  let u0 : S.repr ⟶ X := biproduct.ι fFam i0 ≫ eIso.inv ≫ isotypicι S X
  let u1 : S.repr ⟶ X := biproduct.ι fFam i1 ≫ eIso.inv ≫ isotypicι S X
  let p0 : X ⟶ S.repr := isotypicπ S X ≫ eIso.hom ≫ biproduct.π fFam i0
  let p1 : X ⟶ S.repr := isotypicπ S X ≫ eIso.hom ≫ biproduct.π fFam i1
  have hu0p0 : u0 ≫ p0 = 𝟙 S.repr := by
    simp [u0, p0, fFam, Category.assoc, isotypicι_comp_isotypicπ_assoc]
  have hu1p1 : u1 ≫ p1 = 𝟙 S.repr := by
    simp [u1, p1, fFam, Category.assoc, isotypicι_comp_isotypicπ_assoc]
  have hu0p1 : u0 ≫ p1 = 0 := by
    calc
      u0 ≫ p1 = biproduct.ι fFam i0 ≫
          (eIso.inv ≫ (isotypicι S X ≫ isotypicπ S X) ≫ eIso.hom) ≫
            biproduct.π fFam i1 := by simp only [u0, p1, Category.assoc]
      _ = 0 := by
          rw [isotypicι_comp_isotypicπ, Category.id_comp, eIso.inv_hom_id, Category.id_comp]
          exact biproduct.ι_π_ne fFam h01
  have hprobe := congrArg (fun h : X ⟶ X ↦ u0 ≫ h ≫ p0) (hcomm (p0 ≫ u1) (p1 ≫ u0))
  have hlhs : u0 ≫ ((p0 ≫ u1) ≫ (p1 ≫ u0)) ≫ p0 = 𝟙 S.repr := by
    calc
      u0 ≫ ((p0 ≫ u1) ≫ (p1 ≫ u0)) ≫ p0
        = (u0 ≫ p0) ≫ (u1 ≫ p1) ≫ (u0 ≫ p0) := by simp only [Category.assoc]
      _ = 𝟙 S.repr := by rw [hu0p0, hu1p1, Category.id_comp, Category.id_comp]
  have hrhs : u0 ≫ ((p1 ≫ u0) ≫ (p0 ≫ u1)) ≫ p0 = 0 := by
    calc
      u0 ≫ ((p1 ≫ u0) ≫ (p0 ≫ u1)) ≫ p0
        = (u0 ≫ p1) ≫ u0 ≫ p0 ≫ u1 ≫ p0 := by simp only [Category.assoc]
      _ = 0 := by rw [hu0p1, zero_comp]
  rw [hlhs, hrhs] at hprobe; exact CategoryTheory.id_ne_zero S.repr hprobe

end General

section AlgClosedHomDim

variable (k : Type w) [Field k] [IsAlgClosed k]
variable {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [IsFiniteSemisimpleCategory C]
  [∀ A B : C, FiniteDimensional k (A ⟶ B)]

attribute [local instance] Abelian.hasFiniteBiproducts

/-- **Bilinear Hom-dimension formula.** Over an algebraically closed field `k` with
finite-dimensional Hom spaces, `Module.finrank k (X ⟶ Y)` equals
`∑ S ∈ (simpleMultiplicities X).support, simpleMultiplicities X S * simpleMultiplicities Y S`. -/
theorem finrank_hom_eq_sum_simpleMultiplicities (X Y : C) :
    Module.finrank k (X ⟶ Y) =
      ∑ S ∈ (simpleMultiplicities X).support,
        simpleMultiplicities X S * simpleMultiplicities Y S := by
  let eX := (isotypicSupportBiproductIso X).symm
  rw [(Linear.homCongr k eX (Iso.refl Y)).finrank_eq, finrank_hom_biproduct]
  have hterm (S : (simpleMultiplicities X).support) :
      Module.finrank k (isotypicObj S.1 X ⟶ Y) =
        simpleMultiplicities X S.1 * simpleMultiplicities Y S.1 := by
    let eS := isotypicObjIsoBiproduct S.1 X
    rw [(Linear.homCongr k eS (Iso.refl Y)).finrank_eq, finrank_hom_biproduct]
    simp [finrank_hom_simple_eq_simpleMultiplicities, SimpleClasses.classOf_repr]
  simp_rw [hterm]
  exact Finset.sum_coe_sort (simpleMultiplicities X).support
    (fun S ↦ simpleMultiplicities X S * simpleMultiplicities Y S)

/-- **Symmetry of Hom dimensions** in a `k`-linear finite semisimple abelian category over an
algebraically closed field `k` with finite-dimensional Hom spaces. -/
theorem finrank_hom_symm (X Y : C) :
    Module.finrank k (X ⟶ Y) = Module.finrank k (Y ⟶ X) := by
  classical
  rw [finrank_hom_eq_sum_simpleMultiplicities k X Y,
    finrank_hom_eq_sum_simpleMultiplicities k Y X]
  let U := (simpleMultiplicities X).support ∪ (simpleMultiplicities Y).support
  have hX : ∑ S ∈ (simpleMultiplicities X).support,
      simpleMultiplicities X S * simpleMultiplicities Y S =
      ∑ S ∈ U, simpleMultiplicities X S * simpleMultiplicities Y S :=
    Finset.sum_subset Finset.subset_union_left fun S _ hS ↦ by
      rw [Finsupp.notMem_support_iff.mp hS, zero_mul]
  have hY : ∑ S ∈ (simpleMultiplicities Y).support,
      simpleMultiplicities Y S * simpleMultiplicities X S =
      ∑ S ∈ U, simpleMultiplicities Y S * simpleMultiplicities X S :=
    Finset.sum_subset Finset.subset_union_right fun S _ hS ↦ by
      rw [Finsupp.notMem_support_iff.mp hS, zero_mul]
  rw [hX, hY]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- **Endomorphism dimension formula.** `Module.finrank k (X ⟶ X)` equals
`∑ S ∈ (simpleMultiplicities X).support, simpleMultiplicities X S ^ 2`. -/
theorem finrank_end_eq_sum_sq_simpleMultiplicities (X : C) :
    Module.finrank k (X ⟶ X) =
      ∑ S ∈ (simpleMultiplicities X).support, simpleMultiplicities X S ^ 2 := by
  rw [finrank_hom_eq_sum_simpleMultiplicities k X X]
  exact Finset.sum_congr rfl fun S _ ↦ (sq _).symm

/-- `Module.finrank k (X ⟶ X) = 0` if and only if `X` is a zero object. -/
@[simp]
theorem finrank_end_eq_zero_iff (X : C) :
    Module.finrank k (X ⟶ X) = 0 ↔ IsZero X := by
  rw [finrank_end_eq_sum_sq_simpleMultiplicities k X, Finset.sum_eq_zero_iff]
  simp only [Finsupp.mem_support_iff, sq_eq_zero_iff]
  rw [← simpleMultiplicities_eq_zero_iff, Finsupp.ext_iff]
  exact ⟨fun h S ↦ Classical.byContradiction fun hS ↦ hS (h S hS), fun h S _ ↦ h S⟩

/-- `Module.finrank k (X ⟶ X) = 1` if and only if `X` is simple. -/
theorem finrank_end_eq_one_iff (X : C) :
    Module.finrank k (X ⟶ X) = 1 ↔ Simple X := by
  refine ⟨fun h1 ↦ ?_, fun _ ↦ finrank_endomorphism_simple_eq_one k X⟩
  classical
  rw [finrank_end_eq_sum_sq_simpleMultiplicities k X] at h1
  have hne_empty : (simpleMultiplicities X).support ≠ ∅ := fun hempty ↦ by
    rw [hempty, Finset.sum_empty] at h1; omega
  obtain ⟨S, hS⟩ := Finset.nonempty_iff_ne_empty.mpr hne_empty
  have hSplit := Finset.add_sum_erase (simpleMultiplicities X).support
    (fun T ↦ simpleMultiplicities X T ^ 2) hS
  rw [h1] at hSplit
  have hSpos := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hS)
  have hS1 : simpleMultiplicities X S = 1 := by
    by_contra hgt
    have : 2 ≤ simpleMultiplicities X S := by omega
    have : 4 ≤ simpleMultiplicities X S ^ 2 := by nlinarith
    omega
  have herase0 : ∑ T ∈ (simpleMultiplicities X).support.erase S,
      simpleMultiplicities X T ^ 2 = 0 := by rw [hS1, one_pow] at hSplit; omega
  rw [Finset.sum_eq_zero_iff] at herase0
  have hmulEq : simpleMultiplicities X = Finsupp.single S 1 := by
    ext T; by_cases hTS : T = S
    · subst hTS; simp [hS1]
    · rw [Finsupp.single_eq_of_ne hTS]; by_contra hTne
      exact hTne (sq_eq_zero_iff.mp
        (herase0 T (Finset.mem_erase.mpr ⟨hTS, Finsupp.mem_support_iff.mpr hTne⟩)))
  have hIso : Nonempty (X ≅ S.repr) := by
    rw [nonempty_iso_iff_simpleMultiplicities_eq, hmulEq, simpleMultiplicities_simple,
      SimpleClasses.classOf_repr]
  exact Simple.of_iso hIso.some

include k in
/-- In a `k`-linear finite semisimple abelian category over an algebraically closed field `k` with
finite-dimensional Hom spaces, every multiplicity-free object has commutative endomorphism ring. -/
theorem comm_end_of_isMultiplicityFree {X : C}
    (hX : IsMultiplicityFree X) (f g : X ⟶ X) : f ≫ g = g ≫ f := by
  classical
  let e := isotypicSupportBiproductIso X
  have hcomp_iso (u : X ⟶ X) :
      e.hom ≫ u ≫ e.inv =
        biproduct.map (fun S : (simpleMultiplicities X).support ↦
          isotypicι S.1 X ≫ u ≫ isotypicπ S.1 X) := by
    refine biproduct.hom_ext' _ _ fun S ↦ biproduct.hom_ext _ _ fun T ↦ ?_
    rw [isotypicSupportBiproductIso_hom, isotypicSupportBiproductIso_inv,
      biproduct.ι_desc_assoc, Category.assoc, Category.assoc, biproduct.lift_π]
    by_cases hST : S = T
    · subst hST; rw [biproduct.ι_map, Category.assoc, biproduct.ι_π_self, Category.comp_id]
    · rw [biproduct.ι_map, Category.assoc, biproduct.ι_π_ne _ hST, comp_zero]
      exact hom_isotypicObj_eq_zero_of_ne (Subtype.coe_ne_coe.mpr hST) _
  have hcomm_iso (S : (simpleMultiplicities X).support)
      (a b : isotypicObj S.1 X ⟶ isotypicObj S.1 X) : a ≫ b = b ≫ a := by
    have hm1 : simpleMultiplicities X S.1 = 1 :=
      le_antisymm (hX S.1) (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp S.2))
    let T : SimpleClasses C := S.1
    have : Simple (isotypicObj T X) := by
      have hIso : Nonempty (isotypicObj T X ≅ T.repr) := by
        rw [nonempty_iso_iff_simpleMultiplicities_eq, simpleMultiplicities_isotypicObj, hm1,
          simpleMultiplicities_simple, SimpleClasses.classOf_repr]
      exact Simple.of_iso hIso.some
    obtain ⟨ca, rfl⟩ := endomorphism_simple_eq_smul_id k a
    obtain ⟨cb, rfl⟩ := endomorphism_simple_eq_smul_id k b
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp,
      Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, smul_smul, mul_comm]
  apply (cancel_epi e.hom).mp; apply (cancel_mono e.inv).mp
  calc
    (e.hom ≫ f ≫ g) ≫ e.inv
      = (e.hom ≫ f ≫ e.inv) ≫ (e.hom ≫ g ≫ e.inv) := by
          simp only [Category.assoc, Iso.inv_hom_id_assoc]
    _ = (biproduct.map fun S : (simpleMultiplicities X).support ↦
          isotypicι S.1 X ≫ f ≫ isotypicπ S.1 X) ≫
          biproduct.map fun S : (simpleMultiplicities X).support ↦
            isotypicι S.1 X ≫ g ≫ isotypicπ S.1 X := by rw [hcomp_iso f, hcomp_iso g]
    _ = (biproduct.map fun S : (simpleMultiplicities X).support ↦
          isotypicι S.1 X ≫ g ≫ isotypicπ S.1 X) ≫
          biproduct.map fun S : (simpleMultiplicities X).support ↦
            isotypicι S.1 X ≫ f ≫ isotypicπ S.1 X := by
          refine biproduct.hom_ext' _ _ fun S ↦ biproduct.hom_ext _ _ fun T ↦ ?_
          simp only [biproduct.ι_map_assoc, Category.assoc, biproduct.map_π]
          by_cases hST : S = T
          · subst hST; rw [biproduct.ι_π_self_assoc, biproduct.ι_π_self_assoc]
            simpa only [Category.assoc] using
              hcomm_iso S (isotypicι S.1 X ≫ f ≫ isotypicπ S.1 X)
                (isotypicι S.1 X ≫ g ≫ isotypicπ S.1 X)
          · simp [biproduct.ι_π_ne_assoc _ hST]
    _ = (e.hom ≫ g ≫ e.inv) ≫ (e.hom ≫ f ≫ e.inv) := by rw [hcomp_iso f, hcomp_iso g]
    _ = (e.hom ≫ g ≫ f) ≫ e.inv := by simp only [Category.assoc, Iso.inv_hom_id_assoc]

include k in
/-- Over an algebraically closed field `k` with finite-dimensional Hom spaces, `X` is
multiplicity-free if and only if its endomorphism ring is commutative. -/
theorem isMultiplicityFree_iff_comm_end (X : C) :
    IsMultiplicityFree X ↔ ∀ f g : X ⟶ X, f ≫ g = g ≫ f :=
  ⟨comm_end_of_isMultiplicityFree k, isMultiplicityFree_of_comm_end⟩

/-- Over an algebraically closed field `k` with finite-dimensional Hom spaces, `X` is
multiplicity-free if and only if `Module.finrank k (X ⟶ X)` equals the sum of its simple
multiplicities. -/
theorem isMultiplicityFree_iff_finrank_end_eq_sum (X : C) :
    IsMultiplicityFree X ↔
      Module.finrank k (X ⟶ X) =
        ∑ S ∈ (simpleMultiplicities X).support, simpleMultiplicities X S := by
  rw [finrank_end_eq_sum_sq_simpleMultiplicities k X]
  have hle : ∀ S ∈ (simpleMultiplicities X).support,
      simpleMultiplicities X S ≤ simpleMultiplicities X S ^ 2 :=
    fun S _ ↦ Nat.le_self_pow two_ne_zero _
  rw [eq_comm, Finset.sum_eq_sum_iff_of_le hle, isMultiplicityFree_iff]
  refine ⟨fun h S hS ↦ ?_, fun h S ↦ ?_⟩
  · rw [le_antisymm (h S) (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hS)), one_pow]
  · by_cases hS : S ∈ (simpleMultiplicities X).support
    · have hge := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hS)
      have heq := h S hS
      by_contra hgt
      have : 2 ≤ simpleMultiplicities X S := by omega
      have : simpleMultiplicities X S < simpleMultiplicities X S ^ 2 := by nlinarith
      omega
    · rw [Finsupp.notMem_support_iff.mp hS]; exact Nat.zero_le 1

/-- Three-way characterization of multiplicity-free objects over an algebraically closed field `k`
with finite-dimensional Hom spaces:
1. `IsMultiplicityFree X`;
2. `∀ f g : X ⟶ X, f ≫ g = g ≫ f` (`End X` is commutative);
3. `Module.finrank k (X ⟶ X) = ∑ S ∈ (simpleMultiplicities X).support, simpleMultiplicities X S`.
-/
theorem isMultiplicityFree_tfae (X : C) :
    List.TFAE
      [IsMultiplicityFree X,
        ∀ f g : X ⟶ X, f ≫ g = g ≫ f,
        Module.finrank k (X ⟶ X) =
          ∑ S ∈ (simpleMultiplicities X).support, simpleMultiplicities X S] := by
  tfae_have 1 ↔ 2 := isMultiplicityFree_iff_comm_end k X
  tfae_have 1 ↔ 3 := isMultiplicityFree_iff_finrank_end_eq_sum k X
  tfae_finish

end AlgClosedHomDim

section Witnesses

/-- Positive nontrivial witness on `FGModuleCat.{0} ℚ`: the rank-one space `FGModuleCat.of ℚ ℚ`
is nonzero and multiplicity-free. -/
theorem isMultiplicityFree_fgModuleCat_rat :
    ¬ IsZero (FGModuleCat.of ℚ ℚ) ∧ IsMultiplicityFree (FGModuleCat.of ℚ ℚ) :=
  ⟨Simple.not_isZero (FGModuleCat.of ℚ ℚ),
    isMultiplicityFree_of_simple (FGModuleCat.of ℚ ℚ)⟩

/-- Negative nontrivial witness on `FGModuleCat.{0} ℚ`: the rank-two space
`FGModuleCat.of ℚ (ℚ × ℚ)` is not multiplicity-free and has noncommutative endomorphism ring. -/
theorem not_isMultiplicityFree_fgModuleCat_rat_prod :
    ¬ IsMultiplicityFree (FGModuleCat.of ℚ (ℚ × ℚ)) ∧
      ¬ (∀ f g : FGModuleCat.of ℚ (ℚ × ℚ) ⟶ FGModuleCat.of ℚ (ℚ × ℚ),
          f ≫ g = g ≫ f) := by
  have hmul2 : simpleMultiplicities (FGModuleCat.of ℚ (ℚ × ℚ))
      (SimpleClasses.classOf (FGModuleCat.of ℚ ℚ)) = 2 := by
    let e := (FGModuleCat.biprodIsoProd (FGModuleCat.of ℚ ℚ) (FGModuleCat.of ℚ ℚ)).symm
    rw [simpleMultiplicities_eq_of_iso e, simpleMultiplicities_biprod,
      simpleMultiplicities_simple, Finsupp.add_apply, Finsupp.single_eq_same]
  have hnot : ¬ IsMultiplicityFree (FGModuleCat.of ℚ (ℚ × ℚ)) := fun hall ↦ by
    have := hall (SimpleClasses.classOf (FGModuleCat.of ℚ ℚ)); omega
  exact ⟨hnot, fun hcomm ↦ hnot (isMultiplicityFree_of_comm_end hcomm)⟩

private def fgModuleCatEndAlgEquivLinearMap (R : Type) [CommRing R] (M : FGModuleCat.{0} R) :
    End M ≃ₐ[R] (M →ₗ[R] M) where
  toFun u := u.asHom.hom.hom
  invFun f := End.of (FGModuleCat.ofHom f)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := by rw [End.algebraMap_asHom, Algebra.algebraMap_eq_smul_one]; rfl

/-- Concrete product-category positive witness:
in the nontrivial finite semisimple `ℚ`-linear category `FGModuleCat.{0} ℚ × FGModuleCat.{0} ℚ`,
the diagonal object `(ℚ, ℚ)` is nonzero, non-simple, and multiplicity-free, with commutative
`2`-dimensional endomorphism `ℚ`-algebra isomorphic to `ℚ × ℚ`. -/
theorem fgModuleCat_rat_prod_diag_multiplicityFree_witness :
    let P : FGModuleCat.{0} ℚ × FGModuleCat.{0} ℚ :=
      (FGModuleCat.of ℚ ℚ, FGModuleCat.of ℚ ℚ)
    ¬ IsZero P ∧ ¬ Simple P ∧ IsMultiplicityFree P ∧
      (∀ f g : P ⟶ P, f ≫ g = g ≫ f) ∧
      Module.finrank ℚ (P ⟶ P) = 2 ∧
      Nonempty (End P ≃ₐ[ℚ] ℚ × ℚ) := by
  dsimp only
  let P : FGModuleCat.{0} ℚ × FGModuleCat.{0} ℚ :=
    (FGModuleCat.of ℚ ℚ, FGModuleCat.of ℚ ℚ)
  have hQ0 : ¬ IsZero (FGModuleCat.of ℚ ℚ) := Simple.not_isZero (FGModuleCat.of ℚ ℚ)
  have hP0 : ¬ IsZero P := fun h ↦ hQ0 ((isZero_prod_iff P).mp h).1
  have hPns : ¬ Simple P := fun h ↦ by
    rcases (simple_prod_iff P).mp h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hQ0 h2
    · exact hQ0 h1
  have hPmf : IsMultiplicityFree P := fun U ↦ by
    obtain ⟨S | T, rfl⟩ := (SimpleClasses.prodEquiv _ _).surjective U
    · rw [simpleMultiplicities_prod_inl]
      exact isMultiplicityFree_of_simple (FGModuleCat.of ℚ ℚ) S
    · rw [simpleMultiplicities_prod_inr]
      exact isMultiplicityFree_of_simple (FGModuleCat.of ℚ ℚ) T
  let e1Alg : End (FGModuleCat.of ℚ ℚ) ≃ₐ[ℚ] ℚ :=
    (fgModuleCatEndAlgEquivLinearMap ℚ (FGModuleCat.of ℚ ℚ)).trans
      { (LinearMap.ringLmapEquivSelf ℚ ℚ ℚ) with
        map_mul' := fun f g ↦ by
          change f (g 1) = f 1 * g 1
          calc f (g 1) = f ((g 1) • (1 : ℚ)) := by rw [smul_eq_mul, mul_one]
            _ = f 1 * g 1 := by rw [f.map_smul, smul_eq_mul, mul_comm]
        commutes' := fun c ↦ by
          change (algebraMap ℚ (Module.End ℚ ℚ) c) 1 = c
          rw [Module.algebraMap_end_apply, smul_eq_mul, mul_one] }
  let eAlg : End P ≃ₐ[ℚ] ℚ × ℚ :=
    (CategoryTheory.prodEndAlgEquiv ℚ P).trans (AlgEquiv.prodCongr e1Alg e1Alg)
  have hcomm : ∀ f g : P ⟶ P, f ≫ g = g ≫ f := fun f g ↦
    congrArg End.asHom <| eAlg.injective <| by
      rw [End.of_comp, End.of_comp, map_mul, map_mul, mul_comm]
  let e1Lin : (FGModuleCat.of ℚ ℚ ⟶ FGModuleCat.of ℚ ℚ) ≃ₗ[ℚ] ℚ :=
    (FGModuleCat.homLinearEquivOfIsScalarTower ℚ (FGModuleCat.of ℚ ℚ)).trans
      (LinearMap.ringLmapEquivSelf ℚ ℚ ℚ)
  have : FiniteDimensional ℚ (FGModuleCat.of ℚ ℚ ⟶ FGModuleCat.of ℚ ℚ) :=
    Module.Finite.equiv e1Lin.symm
  have hfinP : Module.finrank ℚ (P ⟶ P) = 2 := by
    rw [CategoryTheory.finrank_prod_hom, e1Lin.finrank_eq, Module.finrank_self]
  exact ⟨hP0, hPns, hPmf, hcomm, hfinP, ⟨eAlg⟩⟩

/-- Concrete product-category negative witness:
in `FGModuleCat.{0} ℚ × FGModuleCat.{0} ℚ`, the object `(ℚ², 0)` (`(Fin 2 → ℚ, 0)`) is not
multiplicity-free and has noncommutative `4`-dimensional endomorphism `ℚ`-algebra isomorphic to
`Matrix (Fin 2) (Fin 2) ℚ`. -/
theorem fgModuleCat_rat_prod_rankTwo_not_multiplicityFree_witness :
    let Q : FGModuleCat.{0} ℚ × FGModuleCat.{0} ℚ :=
      (FGModuleCat.of ℚ (Fin 2 → ℚ), (0 : FGModuleCat.{0} ℚ))
    ¬ IsMultiplicityFree Q ∧
      ¬ (∀ f g : Q ⟶ Q, f ≫ g = g ≫ f) ∧
      Module.finrank ℚ (Q ⟶ Q) = 4 ∧
      Nonempty (End Q ≃ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ) := by
  dsimp only
  let V2 : FGModuleCat.{0} ℚ := FGModuleCat.of ℚ (Fin 2 → ℚ)
  let Q : FGModuleCat.{0} ℚ × FGModuleCat.{0} ℚ := (V2, (0 : FGModuleCat.{0} ℚ))
  have hmulV2 : simpleMultiplicities V2 (SimpleClasses.classOf (FGModuleCat.of ℚ ℚ)) = 2 := by
    let eIso : V2 ≅ FGModuleCat.of ℚ ℚ ⊞ FGModuleCat.of ℚ ℚ :=
      (LinearEquiv.finTwoArrow ℚ ℚ).toFGModuleCatIso ≪≫
        (FGModuleCat.biprodIsoProd (FGModuleCat.of ℚ ℚ) (FGModuleCat.of ℚ ℚ)).symm
    rw [simpleMultiplicities_eq_of_iso eIso, simpleMultiplicities_biprod,
      simpleMultiplicities_simple, Finsupp.add_apply, Finsupp.single_eq_same]
  have hnotQ : ¬ IsMultiplicityFree Q := fun hall ↦ by
    have h2 := hall (SimpleClasses.prodEquiv _ _
      (Sum.inl (SimpleClasses.classOf (FGModuleCat.of ℚ ℚ))))
    rw [simpleMultiplicities_prod_inl, hmulV2] at h2
    omega
  have : Subsingleton (End (0 : FGModuleCat.{0} ℚ)) :=
    ⟨fun a b ↦ End.ext ((isZero_zero _).eq_of_src a.asHom b.asHom)⟩
  have : Unique (End (0 : FGModuleCat.{0} ℚ)) := uniqueOfSubsingleton 0
  have : Subsingleton ((0 : FGModuleCat.{0} ℚ) ⟶ (0 : FGModuleCat.{0} ℚ)) :=
    ⟨fun a b ↦ (isZero_zero _).eq_of_src a b⟩
  let eMat : End Q ≃ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ :=
    ((CategoryTheory.prodEndAlgEquiv ℚ Q).trans AlgEquiv.prodUnique).trans
      ((fgModuleCatEndAlgEquivLinearMap ℚ V2).trans LinearMap.toMatrixAlgEquiv')
  let eHom : (V2 ⟶ V2) ≃ₗ[ℚ] Matrix (Fin 2) (Fin 2) ℚ :=
    (FGModuleCat.homLinearEquivOfIsScalarTower ℚ V2).trans
      LinearMap.toMatrixAlgEquiv'.toLinearEquiv
  have : FiniteDimensional ℚ (V2 ⟶ V2) := Module.Finite.equiv eHom.symm
  have hfin0 : Module.finrank ℚ ((0 : FGModuleCat.{0} ℚ) ⟶ (0 : FGModuleCat.{0} ℚ)) = 0 :=
    Module.finrank_zero_of_subsingleton
  have hfinQ : Module.finrank ℚ (Q ⟶ Q) = 4 := by
    rw [CategoryTheory.finrank_prod_hom, eHom.finrank_eq, hfin0, add_zero,
      Module.finrank_matrix, Module.finrank_self, Fintype.card_fin]
  exact ⟨hnotQ, fun hcomm ↦ hnotQ (isMultiplicityFree_of_comm_end hcomm), hfinQ, ⟨eMat⟩⟩

end Witnesses

end MultiplicityFree

end TauCeti
