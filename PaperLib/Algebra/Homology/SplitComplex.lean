module

public import PaperLib.Algebra.Homology.ElementaryDisk
public import TauCeti.Algebra.Homology.Semisimple

/-!
# Split Homological Complexes

This module develops the theory of split homological complexes in categories with zero morphisms,
preadditive categories, and abelian categories: generalized-inverse splittings of differentials,
permanence properties, the fundamental three-way equivalence in abelian categories, and semisimple,
projective, and integer separation criteria.

## Main definitions

- `PaperLib.HomologicalComplex.IsSplitComplex`: predicate asserting that every differential of `K`
  admits a generalized inverse `K.d i j ≫ s j i ≫ K.d i j = K.d i j`.
- `PaperLib.HomologicalComplex.IsSplitComplex.splittingMap`: chosen family of generalized inverses
  `K.X j ⟶ K.X i` for the differentials of a split homological complex.

## Main results

- `PaperLib.HomologicalComplex.IsSplitComplex.d_splittingMap_d`,
  `PaperLib.HomologicalComplex.IsSplitComplex.of_d_eq_zero`,
  `PaperLib.HomologicalComplex.isSplitComplex_graded`,
  `PaperLib.HomologicalComplex.isSplitComplex_single`,
  `PaperLib.HomologicalComplex.IsSplitComplex.of_iso`,
  `PaperLib.CategoryTheory.Iso.isSplitComplex_iff`,
  `PaperLib.HomologicalComplex.isSplitComplex_double_iff`,
  `PaperLib.HomologicalComplex.isSplitComplex_biprod_iff`,
  `PaperLib.HomologicalComplex.IsSplitComplex.of_homotopyEquiv_d_eq_zero`,
  `PaperLib.HomologicalComplex.IsSplitComplex.of_homotopy_id_zero`: defining identity and closure
  properties of split complexes under zero differentials, isomorphisms, two-term `double`
  complexes, binary biproducts, homotopy equivalences to zero-differential complexes, and
  contractibility.
- `PaperLib.HomologicalComplex.IsSplitComplex.isSplitMono_iCycles`,
  `PaperLib.HomologicalComplex.IsSplitComplex.isSplitEpi_homologyπ`,
  `PaperLib.HomologicalComplex.isSplitComplex_iff_isSplitMono_and_isSplitEpi`,
  `PaperLib.HomologicalComplex.isSplitComplex_iff_exists_homotopyEquiv_d_eq_zero`,
  `PaperLib.HomologicalComplex.isSplitComplex_tfae`,
  `PaperLib.HomotopyEquiv.isSplitComplex_iff`: fundamental three-way equivalence for split
  complexes in abelian categories and homotopy-equivalence invariance.
- `PaperLib.HomologicalComplex.isSplitComplex_of_isSemisimpleModule`,
  `PaperLib.ChainComplex.isSplitComplex_of_projective_homology`: automatic splitting criteria for
  complexes of semisimple modules and `ℕ`-indexed chain complexes of projective objects with
  projective homology.
- `PaperLib.HomologicalComplex.isSplitComplex_double_id_int`,
  `PaperLib.HomologicalComplex.double_id_int_d_ne_zero`,
  `PaperLib.HomologicalComplex.not_isSplitComplex_double_two_smul_int`,
  `PaperLib.HomologicalComplex.exists_nontrivial_isSplitComplex_and_d_ne_zero`,
  `PaperLib.HomologicalComplex.exists_nontrivial_not_isSplitComplex`: nontrivial positive and
  negative separation witnesses on `ChainComplex (ModuleCat ℤ) ℕ`.

## References

- Charles A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994.
  DOI: `10.1017/cbo9781139644136`.
- Saunders Mac Lane, *Homology*, Springer-Verlag, Berlin, 1963.
  DOI: `10.1007/978-3-642-62029-4`.
- Henri Cartan and Samuel Eilenberg, *Homological Algebra*, Princeton University Press, Princeton,
  NJ, 1956. DOI: `10.1515/9781400883844`.
- Sergei I. Gelfand and Yuri I. Manin, *Methods of Homological Algebra*, Springer-Verlag, Berlin,
  2003. DOI: `10.1007/978-3-662-12492-5`.
-/

public section

open CategoryTheory Limits

universe v u

namespace PaperLib

namespace HomologicalComplex

open _root_.HomologicalComplex
open scoped PaperLib.HomologicalComplex

section HasZeroMorphisms

variable {C : Type*} [Category* C] [HasZeroMorphisms C] {ι : Type*} {c : ComplexShape ι}

/-- A homological complex `K` in a category with zero morphisms is *split* if every differential
admits a generalized inverse, i.e., there exists a family of morphisms `s j i : K.X j ⟶ K.X i`
satisfying `K.d i j ≫ s j i ≫ K.d i j = K.d i j` for all degrees `i` and `j`. -/
@[expose]
def IsSplitComplex (K : HomologicalComplex C c) : Prop :=
  ∃ s : ∀ j i : ι, K.X j ⟶ K.X i, ∀ i j : ι, K.d i j ≫ s j i ≫ K.d i j = K.d i j

/-- Definitional equality for `PaperLib.HomologicalComplex.IsSplitComplex`. -/
lemma isSplitComplex_def (K : HomologicalComplex C c) :
    IsSplitComplex K =
      ∃ s : ∀ j i : ι, K.X j ⟶ K.X i, ∀ i j : ι, K.d i j ≫ s j i ≫ K.d i j = K.d i j :=
  rfl

/-- Unfolding equivalence for `PaperLib.HomologicalComplex.IsSplitComplex`. -/
@[grind =]
lemma isSplitComplex_iff {K : HomologicalComplex C c} :
    IsSplitComplex K ↔
      ∃ s : ∀ j i : ι, K.X j ⟶ K.X i, ∀ i j : ι, K.d i j ≫ s j i ≫ K.d i j = K.d i j :=
  Iff.rfl

/-- Chosen family of generalized inverses `K.X j ⟶ K.X i` for the differentials of a split
homological complex `K`. -/
noncomputable def IsSplitComplex.splittingMap {K : HomologicalComplex C c}
    (hK : IsSplitComplex K) (j i : ι) : K.X j ⟶ K.X i :=
  Exists.choose hK j i

/-- Definitional equality for `PaperLib.HomologicalComplex.IsSplitComplex.splittingMap`. -/
lemma IsSplitComplex.splittingMap_def {K : HomologicalComplex C c}
    (hK : IsSplitComplex K) (j i : ι) :
    hK.splittingMap j i = Exists.choose hK j i := by
  rfl

/-- The chosen splitting maps `hK.splittingMap j i` are generalized inverses to the differentials
`K.d i j`. -/
@[reassoc]
theorem IsSplitComplex.d_splittingMap_d {K : HomologicalComplex C c}
    (hK : IsSplitComplex K) (i j : ι) :
    K.d i j ≫ hK.splittingMap j i ≫ K.d i j = K.d i j :=
  Exists.choose_spec hK i j

/-- Every homological complex whose differentials all vanish is split. -/
theorem IsSplitComplex.of_d_eq_zero {K : HomologicalComplex C c}
    (h : ∀ i j : ι, K.d i j = 0) : IsSplitComplex K :=
  ⟨fun _ _ ↦ 0, fun i j ↦ by simp [h i j]⟩

/-- A graded complex with zero differentials is split. -/
@[simp]
theorem isSplitComplex_graded (c : ComplexShape ι) (E : ι → C) :
    IsSplitComplex (graded c E) :=
  IsSplitComplex.of_d_eq_zero fun i j ↦ graded_d c E i j

/-- A complex concentrated in a single degree is split. -/
@[simp]
theorem isSplitComplex_single [HasZeroObject C] [DecidableEq ι]
    (c : ComplexShape ι) (i : ι) (X : C) :
    IsSplitComplex ((single C c i).obj X) :=
  IsSplitComplex.of_d_eq_zero fun k l ↦ single_obj_d c i X k l

private lemma isSplitComplex_of_retract {K M : HomologicalComplex C c}
    (hM : IsSplitComplex M) (ιK : K ⟶ M) (πK : M ⟶ K) (hιπ : ιK ≫ πK = 𝟙 K) :
    IsSplitComplex K := by
  refine ⟨fun j i ↦ ιK.f j ≫ hM.splittingMap j i ≫ πK.f i, fun i j ↦ ?_⟩
  have hfg : ιK.f j ≫ πK.f j = 𝟙 (K.X j) := by
    rw [← comp_f, hιπ, id_f]
  calc
    K.d i j ≫ (ιK.f j ≫ hM.splittingMap j i ≫ πK.f i) ≫ K.d i j
        = (K.d i j ≫ ιK.f j) ≫ hM.splittingMap j i ≫ (πK.f i ≫ K.d i j) := by
          simp only [Category.assoc]
    _ = ιK.f i ≫ (M.d i j ≫ hM.splittingMap j i ≫ M.d i j) ≫ πK.f j := by
          rw [← ιK.comm i j, πK.comm i j]
          simp only [Category.assoc]
    _ = ιK.f i ≫ M.d i j ≫ πK.f j := by
          rw [hM.d_splittingMap_d i j]
    _ = K.d i j ≫ ιK.f j ≫ πK.f j := by
          rw [ιK.comm_assoc i j]
    _ = K.d i j := by
          rw [hfg, Category.comp_id]

/-- Being a split complex is preserved under isomorphism of homological complexes. -/
theorem IsSplitComplex.of_iso {K L : HomologicalComplex C c}
    (hK : IsSplitComplex K) (e : K ≅ L) : IsSplitComplex L :=
  isSplitComplex_of_retract hK e.inv e.hom e.inv_hom_id

end HasZeroMorphisms

end HomologicalComplex

namespace CategoryTheory.Iso

variable {C : Type*} [Category* C] [HasZeroMorphisms C] {ι : Type*} {c : ComplexShape ι}

/-- Isomorphic homological complexes are simultaneously split or non-split. -/
theorem isSplitComplex_iff {K L : _root_.HomologicalComplex C c}
    (e : K ≅ L) :
    HomologicalComplex.IsSplitComplex K ↔ HomologicalComplex.IsSplitComplex L :=
  ⟨fun hK ↦ hK.of_iso e, fun hL ↦ hL.of_iso e.symm⟩

end CategoryTheory.Iso

namespace HomologicalComplex

open _root_.HomologicalComplex
open scoped PaperLib.HomologicalComplex

section HasZeroMorphisms

variable {C : Type*} [Category* C] [HasZeroMorphisms C] {ι : Type*} {c : ComplexShape ι}

/-- A two-term homological complex `double f hi₀₁` on distinct related indices `i₀ ≠ i₁` is split
if and only if the morphism `f` admits a generalized inverse `g` with `f ≫ g ≫ f = f`. -/
theorem isSplitComplex_double_iff [HasZeroObject C] {X₀ X₁ : C} (f : X₀ ⟶ X₁)
    {i₀ i₁ : ι} (hi₀₁ : c.Rel i₀ i₁) (h : i₀ ≠ i₁) :
    IsSplitComplex (double f hi₀₁) ↔ ∃ g : X₁ ⟶ X₀, f ≫ g ≫ f = f := by
  constructor
  · intro hsplit
    refine ⟨(doubleXIso₁ f hi₀₁ h).inv ≫ hsplit.splittingMap i₁ i₀ ≫
        (doubleXIso₀ f hi₀₁).hom, ?_⟩
    have hd := hsplit.d_splittingMap_d i₀ i₁
    rw [double_d f hi₀₁ h] at hd
    rw [← cancel_epi (doubleXIso₀ f hi₀₁).hom, ← cancel_mono (doubleXIso₁ f hi₀₁ h).inv]
    simpa only [Category.assoc] using hd
  · rintro ⟨g, hg⟩
    classical
    refine ⟨fun j i ↦
      if hj : j = i₁ then
        if hi : i = i₀ then
          eqToHom (by rw [hj]) ≫ (doubleXIso₁ f hi₀₁ h).hom ≫ g ≫
            (doubleXIso₀ f hi₀₁).inv ≫ eqToHom (by rw [hi])
        else 0
      else 0, fun i j ↦ ?_⟩
    rcases eq_or_ne i i₀ with rfl | hi
    · rcases eq_or_ne j i₁ with rfl | hj
      · dsimp only
        rw [dite_eq_left rfl, dite_eq_left rfl, eqToHom_refl, eqToHom_refl,
          Category.id_comp, Category.comp_id, double_d f hi₀₁ h]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        rw [reassoc_of% hg]
      · simp [double_d_eq_zero₁ f hi₀₁ i j hj]
    · simp [double_d_eq_zero₀ f hi₀₁ i j hi]

/-- A binary biproduct `K ⊞ L` of homological complexes in a category with zero morphisms is split
if and only if both summands `K` and `L` are split. -/
theorem isSplitComplex_biprod_iff (K L : HomologicalComplex C c)
    [∀ i, HasBinaryBiproduct (K.X i) (L.X i)] :
    IsSplitComplex (K ⊞ L) ↔ IsSplitComplex K ∧ IsSplitComplex L := by
  refine ⟨fun hKL ↦ ⟨isSplitComplex_of_retract hKL biprod.inl biprod.fst biprod.inl_fst,
      isSplitComplex_of_retract hKL biprod.inr biprod.snd biprod.inr_snd⟩, ?_⟩
  rintro ⟨hK, hL⟩
  refine ⟨fun j i ↦
    ((eval C c j).mapBiprod K L).hom ≫
      biprod.map (hK.splittingMap j i) (hL.splittingMap j i) ≫
      ((eval C c i).mapBiprod K L).inv, fun i j ↦ ?_⟩
  dsimp only
  rw [← biprodXIso'_def K L j, ← biprodXIso'_def K L i, biprod_d_eq K L i j,
    ← cancel_epi (biprodXIso' K L i).inv, ← cancel_mono (biprodXIso' K L j).hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  ext <;> simp [hK.d_splittingMap_d i j, hL.d_splittingMap_d i j]

end HasZeroMorphisms

section Preadditive

variable {C : Type*} [Category* C] [Preadditive C] {ι : Type*} {c : ComplexShape ι}

private lemma isSplitComplex_of_homotopy_id {K : HomologicalComplex C c} {φ : K ⟶ K}
    (hφ : ∀ i j : ι, φ.f i ≫ K.d i j = 0) (H : Homotopy (𝟙 K) φ) :
    IsSplitComplex K := by
  refine ⟨H.hom, fun i j ↦ ?_⟩
  by_cases hij : c.Rel i j
  · have hcomm := H.comm i =≫ K.d i j
    have hprev : prevD i H.hom ≫ K.d i j = 0 := by
      simp only [prevD, AddMonoidHom.mk'_apply, Category.assoc, d_comp_d, comp_zero]
    rw [id_f, Category.id_comp, Preadditive.add_comp, Preadditive.add_comp,
      dNext_eq H.hom hij, Category.assoc, hprev, hφ i j, add_zero, add_zero] at hcomm
    exact hcomm.symm
  · simp [K.shape i j hij]

/-- A homological complex in a preadditive category that is chain homotopy equivalent to a complex
with zero differentials is split. -/
theorem IsSplitComplex.of_homotopyEquiv_d_eq_zero {K L : HomologicalComplex C c}
    (hL : ∀ i j : ι, L.d i j = 0) (e : HomotopyEquiv K L) : IsSplitComplex K := by
  refine isSplitComplex_of_homotopy_id (fun i j ↦ ?_) e.homotopyHomInvId.symm
  rw [comp_f, Category.assoc, e.inv.comm i j, hL i j, zero_comp, comp_zero]

/-- Any contractible homological complex in a preadditive category (one admitting a homotopy from
`𝟙 K` to `0`) is split. -/
theorem IsSplitComplex.of_homotopy_id_zero {K : HomologicalComplex C c}
    (H : Homotopy (𝟙 K) 0) : IsSplitComplex K :=
  isSplitComplex_of_homotopy_id (fun _ _ ↦ by simp) H

end Preadditive

section Abelian

variable {C : Type*} [Category* C] [Abelian C] {ι : Type*} {c : ComplexShape ι}

/-- In an abelian category, every cycle inclusion `K.iCycles i` of a split complex `K` is a split
monomorphism. -/
theorem IsSplitComplex.isSplitMono_iCycles {K : HomologicalComplex C c}
    (hK : IsSplitComplex K) (i : ι) : IsSplitMono (K.iCycles i) := by
  let j := c.next i
  let p : K.X i ⟶ K.X i := 𝟙 (K.X i) - K.d i j ≫ hK.splittingMap j i
  have hp : p ≫ K.d i j = 0 := by
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, hK.d_splittingMap_d, sub_self]
  refine .mk' ⟨K.liftCycles p j rfl hp, ?_⟩
  rw [← cancel_mono (K.iCycles i), Category.assoc, K.liftCycles_i, Category.id_comp,
    Preadditive.comp_sub, Category.comp_id, K.iCycles_d_assoc, zero_comp, sub_zero]

/-- In an abelian category, every homology projection `K.homologyπ j` of a split complex `K` is a
split epimorphism. -/
theorem IsSplitComplex.isSplitEpi_homologyπ {K : HomologicalComplex C c}
    (hK : IsSplitComplex K) (j : ι) : IsSplitEpi (K.homologyπ j) := by
  by_cases hj : c.Rel (c.prev j) j
  · let i := c.prev j
    let ρ : K.cycles j ⟶ kernel (K.homologyπ j) :=
      K.iCycles j ≫ hK.splittingMap j i ≫ K.toBoundaries i j
    have : Epi (K.toBoundaries i j) := K.epi_toBoundaries hj
    have hρ : kernel.ι (K.homologyπ j) ≫ ρ = 𝟙 (kernel (K.homologyπ j)) := by
      rw [← cancel_epi (K.toBoundaries i j), ← cancel_mono (kernel.ι (K.homologyπ j)),
        ← cancel_mono (K.iCycles j)]
      simp only [ρ, Category.assoc, Category.id_comp, K.toBoundaries_ι_assoc, K.toBoundaries_ι,
        K.toCycles_i_assoc, K.toCycles_i, hK.d_splittingMap_d]
    let hcok := Abelian.epiIsCokernelOfKernel _ (kernelIsKernel (K.homologyπ j))
    let q : K.cycles j ⟶ K.cycles j := 𝟙 (K.cycles j) - ρ ≫ kernel.ι (K.homologyπ j)
    have hq : kernel.ι (K.homologyπ j) ≫ q = 0 := by
      rw [Preadditive.comp_sub, Category.comp_id, reassoc_of% hρ, sub_self]
    obtain ⟨σ, hσ⟩ := CokernelCofork.IsColimit.desc' hcok q hq
    have hσ' : K.homologyπ j ≫ σ = q := hσ
    refine .mk' ⟨σ, ?_⟩
    rw [← cancel_epi (K.homologyπ j), reassoc_of% hσ', Category.comp_id,
      Preadditive.sub_comp, Category.id_comp, Category.assoc, kernel.condition, comp_zero,
      sub_zero]
  · have : IsIso (K.homologyπ j) := K.isIso_homologyπ (c.prev j) j rfl (K.shape _ _ hj)
    exact IsSplitEpi.of_iso (K.homologyπ j)

/-- A homological complex in an abelian category is split if and only if every cycle inclusion
`K.iCycles i` is a split monomorphism and every homology projection `K.homologyπ i` is a split
epimorphism. -/
theorem isSplitComplex_iff_isSplitMono_and_isSplitEpi {K : HomologicalComplex C c} :
    IsSplitComplex K ↔
      (∀ i : ι, IsSplitMono (K.iCycles i)) ∧ (∀ i : ι, IsSplitEpi (K.homologyπ i)) := by
  refine ⟨fun hK ↦ ⟨hK.isSplitMono_iCycles, hK.isSplitEpi_homologyπ⟩, ?_⟩
  rintro ⟨hmono, hepi⟩
  have : ∀ i : ι, IsSplitMono (K.iCycles i) := hmono
  have : ∀ i : ι, IsSplitEpi (K.homologyπ i) := hepi
  obtain ⟨L, hL, ⟨e⟩⟩ := K.exists_homotopyEquiv_d_eq_zero
  exact IsSplitComplex.of_homotopyEquiv_d_eq_zero hL e

/-- A homological complex in an abelian category is split if and only if it is chain homotopy
equivalent to a complex with zero differentials. -/
theorem isSplitComplex_iff_exists_homotopyEquiv_d_eq_zero {K : HomologicalComplex C c} :
    IsSplitComplex K ↔
      ∃ L : HomologicalComplex C c, (∀ i j : ι, L.d i j = 0) ∧ Nonempty (HomotopyEquiv K L) := by
  refine ⟨fun hK ↦ ?_, fun ⟨L, hL, ⟨e⟩⟩ ↦ IsSplitComplex.of_homotopyEquiv_d_eq_zero hL e⟩
  have : ∀ i : ι, IsSplitMono (K.iCycles i) := hK.isSplitMono_iCycles
  have : ∀ i : ι, IsSplitEpi (K.homologyπ i) := hK.isSplitEpi_homologyπ
  exact K.exists_homotopyEquiv_d_eq_zero

/-- Fundamental three-way equivalence characterizing split homological complexes in an abelian
category:
1. Every differential of `K` admits a generalized inverse
   (`PaperLib.HomologicalComplex.IsSplitComplex K`).
2. Every cycle inclusion `K.iCycles i` is a split monomorphism and every homology projection
   `K.homologyπ i` is a split epimorphism.
3. `K` is chain homotopy equivalent to a homological complex with zero differentials. -/
theorem isSplitComplex_tfae (K : HomologicalComplex C c) :
    [IsSplitComplex K,
      (∀ i : ι, IsSplitMono (K.iCycles i)) ∧ (∀ i : ι, IsSplitEpi (K.homologyπ i)),
      ∃ L : HomologicalComplex C c,
        (∀ i j : ι, L.d i j = 0) ∧ Nonempty (HomotopyEquiv K L)].TFAE := by
  tfae_have 1 ↔ 2 := isSplitComplex_iff_isSplitMono_and_isSplitEpi
  tfae_have 1 ↔ 3 := isSplitComplex_iff_exists_homotopyEquiv_d_eq_zero
  tfae_finish

end Abelian

end HomologicalComplex

namespace HomotopyEquiv

variable {C : Type*} [Category* C] [Abelian C] {ι : Type*} {c : ComplexShape ι}

/-- In an abelian category, being a split complex is invariant under chain homotopy equivalence. -/
theorem isSplitComplex_iff {K L : _root_.HomologicalComplex C c}
    (e : _root_.HomotopyEquiv K L) :
    HomologicalComplex.IsSplitComplex K ↔ HomologicalComplex.IsSplitComplex L := by
  rw [HomologicalComplex.isSplitComplex_iff_exists_homotopyEquiv_d_eq_zero,
    HomologicalComplex.isSplitComplex_iff_exists_homotopyEquiv_d_eq_zero]
  exact ⟨fun ⟨M, hM, ⟨eKM⟩⟩ ↦ ⟨M, hM, ⟨e.symm.trans eKM⟩⟩,
    fun ⟨M, hM, ⟨eLM⟩⟩ ↦ ⟨M, hM, ⟨e.trans eLM⟩⟩⟩

end HomotopyEquiv

namespace ChainComplex

variable {C : Type*} [Category* C] [Abelian C]

/-- Every `ℕ`-indexed chain complex in an abelian category whose terms and homology objects are
all projective is split. -/
theorem isSplitComplex_of_projective_homology
    (K : _root_.ChainComplex C ℕ) [∀ n, Projective (K.X n)] [∀ n, Projective (K.homology n)] :
    HomologicalComplex.IsSplitComplex K :=
  HomologicalComplex.isSplitComplex_iff_isSplitMono_and_isSplitEpi.mpr
    ⟨K.isSplitMono_iCycles_of_projective_homology, fun _ ↦ inferInstance⟩

end ChainComplex

namespace HomologicalComplex

open _root_.HomologicalComplex

section Semisimple

variable {R : Type u} [Ring R] {ι : Type*} {c : ComplexShape ι}

/-- Every homological complex of semisimple `R`-modules (of arbitrary shape) is split. -/
theorem isSplitComplex_of_isSemisimpleModule
    (K : HomologicalComplex (ModuleCat.{v} R) c) [∀ i, IsSemisimpleModule R (K.X i)] :
    IsSplitComplex K :=
  isSplitComplex_iff_isSplitMono_and_isSplitEpi.mpr ⟨fun _ ↦ inferInstance, fun _ ↦ inferInstance⟩

end Semisimple

section SeparationWitnesses

/-- The two-term chain complex on `ModuleCat ℤ` concentrated in degrees `1` and `0` with identity
differential on `ℤ` is split. -/
theorem isSplitComplex_double_id_int :
    IsSplitComplex (double (𝟙 (ModuleCat.of ℤ ℤ)) (by simp : (ComplexShape.down ℕ).Rel 1 0)) :=
  (isSplitComplex_double_iff (𝟙 (ModuleCat.of ℤ ℤ))
    (by simp : (ComplexShape.down ℕ).Rel 1 0) (by decide)).mpr ⟨𝟙 _, by simp⟩

/-- The split two-term chain complex `double (𝟙 (ModuleCat.of ℤ ℤ)) _` has nonzero differential
`d 1 0 ≠ 0`. -/
theorem double_id_int_d_ne_zero :
    (double (𝟙 (ModuleCat.of ℤ ℤ)) (by simp : (ComplexShape.down ℕ).Rel 1 0)).d 1 0 ≠ 0 := by
  intro h0
  have hd := double_d (𝟙 (ModuleCat.of ℤ ℤ)) (by simp : (ComplexShape.down ℕ).Rel 1 0) (by decide)
  rw [h0, Category.id_comp] at hd
  have hid : (𝟙 (ModuleCat.of ℤ ℤ) : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ) = 0 := by
    have h1 := (doubleXIso₀ (𝟙 (ModuleCat.of ℤ ℤ))
      (by simp : (ComplexShape.down ℕ).Rel 1 0)).inv ≫= hd =≫
      (doubleXIso₁ (𝟙 (ModuleCat.of ℤ ℤ)) (by simp : (ComplexShape.down ℕ).Rel 1 0)
        (by decide)).hom
    simpa using h1.symm
  have hval : (1 : ℤ) = 0 := by
    simpa using LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hid) (1 : ℤ)
  omega

/-- The two-term chain complex on `ModuleCat ℤ` concentrated in degrees `1` and `0` with
multiplication-by-`2` differential on `ℤ` is not split. -/
theorem not_isSplitComplex_double_two_smul_int :
    ¬ IsSplitComplex (double ((2 : ℤ) • 𝟙 (ModuleCat.of ℤ ℤ))
      (by simp : (ComplexShape.down ℕ).Rel 1 0)) := by
  rw [isSplitComplex_double_iff _ _ (by decide)]
  rintro ⟨g, hg⟩
  have hval := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hg) (1 : ℤ)
  have hg2 : g.hom ((2 : ℤ) • (1 : ℤ)) = (2 : ℤ) • g.hom 1 := map_smul g.hom 2 1
  simp only [ModuleCat.hom_comp, ModuleCat.hom_smul, ModuleCat.hom_id, LinearMap.comp_apply,
    LinearMap.smul_apply, LinearMap.id_coe, id_eq] at hval
  rw [hg2] at hval
  simp only [smul_eq_mul] at hval
  omega

/-- Positive separation witness: there exists a nontrivial `ℕ`-indexed chain complex of `ℤ`-modules
that is split and has a nonzero differential. -/
theorem exists_nontrivial_isSplitComplex_and_d_ne_zero :
    ∃ K : ChainComplex (ModuleCat.{0} ℤ) ℕ,
      Nontrivial (K.X 1) ∧ IsSplitComplex K ∧ K.d 1 0 ≠ 0 := by
  refine ⟨double (𝟙 (ModuleCat.of ℤ ℤ)) (by simp : (ComplexShape.down ℕ).Rel 1 0), ?_,
    isSplitComplex_double_id_int, double_id_int_d_ne_zero⟩
  exact (doubleXIso₀ (𝟙 (ModuleCat.of ℤ ℤ))
    (by simp : (ComplexShape.down ℕ).Rel 1 0)).toLinearEquiv.toEquiv.nontrivial

/-- Negative separation witness: there exists a nontrivial `ℕ`-indexed chain complex of `ℤ`-modules
that is not split. -/
theorem exists_nontrivial_not_isSplitComplex :
    ∃ K : ChainComplex (ModuleCat.{0} ℤ) ℕ,
      Nontrivial (K.X 1) ∧ ¬ IsSplitComplex K := by
  refine ⟨double ((2 : ℤ) • 𝟙 (ModuleCat.of ℤ ℤ)) (by simp : (ComplexShape.down ℕ).Rel 1 0), ?_,
    not_isSplitComplex_double_two_smul_int⟩
  exact (doubleXIso₀ ((2 : ℤ) • 𝟙 (ModuleCat.of ℤ ℤ))
    (by simp : (ComplexShape.down ℕ).Rel 1 0)).toLinearEquiv.toEquiv.nontrivial

end SeparationWitnesses

end HomologicalComplex

end PaperLib
