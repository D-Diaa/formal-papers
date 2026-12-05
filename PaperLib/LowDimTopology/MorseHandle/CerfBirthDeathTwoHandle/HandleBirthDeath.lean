module

public import PaperLib.GroupTheory.Presentation.Basic
public import Mathlib.Algebra.Homology.Homotopy
public import TauCeti.Algebra.Homology.ReidemeisterTorsion.Basic
public import TauCeti.Algebra.MonoidAlgebra.Units
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable

import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Homology.ConcreteCategory
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologicalComplexBiprod
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import TauCeti.Algebra.Category.ModuleCat.Biproducts
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.Algebra.Homology.ModuleCat.Biprod
import TauCeti.GroupTheory.FreeGroup.Nielsen
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.DeterminantK1
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection

/-!
# Handle Chain Complexes, Cerf Birth-Death Moves, Handleslides, and Andrews-Curtis Presentations

Algebraic topology of handle chain complexes under Cerf `(k, k + 1)` birth-death moves,
handleslide transvections (`K_1`, `Wh(G)`, Reidemeister torsion), and `(1, 2)`-handle
Andrews-Curtis and Nielsen presentation moves (`handleBirthDeath_chainHomotopyEquiv`,
`twoHandleSlide_elementaryMatrix_invariance`, `andrewsCurtisMove_preserves_presentedGroup`),
using standard Lean axioms.
-/

public section

namespace PaperLib.LowDimTopology.WuCerfSeifertPlumb

open CategoryTheory CategoryTheory.Limits ZeroObject

universe u v

/-! ## Section 1: Cerf `(k, k + 1)` Birth-Death Pairs and Coupled Algebraic Cancellation -/

section BirthDeath

variable {R : Type u} [Ring R]

/-- The graded module underlying an elementary `(k, k + 1)` birth-death pair with fiber `M`. -/
noncomputable def elementaryBirthDeathObj (k : ℕ) (M : ModuleCat.{v} R) (i : ℕ) :
    ModuleCat.{v} R := if i = k ∨ i = k + 1 then M else 0

@[simp, grind =] theorem elementaryBirthDeathObj_self (k : ℕ) (M : ModuleCat.{v} R) :
    elementaryBirthDeathObj k M k = M := by simp [elementaryBirthDeathObj]

@[simp, grind =] theorem elementaryBirthDeathObj_succ (k : ℕ) (M : ModuleCat.{v} R) :
    elementaryBirthDeathObj k M (k + 1) = M := by simp [elementaryBirthDeathObj]

@[simp] theorem elementaryBirthDeathObj_of_ne (k : ℕ) (M : ModuleCat.{v} R) {i : ℕ}
    (hk : i ≠ k) (hks : i ≠ k + 1) :
    elementaryBirthDeathObj k M i = 0 := by simp [elementaryBirthDeathObj, hk, hks]

private noncomputable def elementaryBirthDeathDiff (k : ℕ) {M : ModuleCat.{v} R} (u : M ≅ M)
    (n : ℕ) : elementaryBirthDeathObj k M (n + 1) ⟶ elementaryBirthDeathObj k M n :=
  if h : n = k then
    eqToHom (by rw [h, elementaryBirthDeathObj_succ]) ≫ u.hom ≫
      eqToHom (by rw [h, elementaryBirthDeathObj_self])
  else 0

private lemma elementaryBirthDeathDiff_comp_eq_zero (k : ℕ) {M : ModuleCat.{v} R} (u : M ≅ M)
    (n : ℕ) : elementaryBirthDeathDiff k u (n + 1) ≫ elementaryBirthDeathDiff k u n = 0 := by
  by_cases h : n = k
  · subst h; simp [elementaryBirthDeathDiff]
  · simp [elementaryBirthDeathDiff, h]

/-- The elementary `(k, k + 1)` Cerf birth-death chain complex supported in degrees `k + 1` and `k`
with differential `u.hom : M ⟶ M`. -/
noncomputable def elementaryBirthDeathComplex (k : ℕ) {M : ModuleCat.{v} R} (u : M ≅ M) :
    ChainComplex (ModuleCat.{v} R) ℕ :=
  ChainComplex.of (elementaryBirthDeathObj k M)
    (elementaryBirthDeathDiff k u) (elementaryBirthDeathDiff_comp_eq_zero k u)

@[simp, grind =] theorem elementaryBirthDeathComplex_X (k : ℕ) {M : ModuleCat.{v} R} (u : M ≅ M)
    (i : ℕ) : (elementaryBirthDeathComplex k u).X i = elementaryBirthDeathObj k M i := by
  rw [elementaryBirthDeathComplex]

@[simp]
theorem elementaryBirthDeathComplex_d_self (k : ℕ) {M : ModuleCat.{v} R} (u : M ≅ M) :
    (elementaryBirthDeathComplex k u).d (k + 1) k =
      eqToHom (by rw [elementaryBirthDeathComplex_X, elementaryBirthDeathObj_succ]) ≫ u.hom ≫
        eqToHom (by rw [elementaryBirthDeathComplex_X, elementaryBirthDeathObj_self]) := by
  change ChainComplex.of.d _ _ (k + 1) k = _
  simp only [ChainComplex.of.d, ↓reduceDIte, eqToHom_refl, elementaryBirthDeathDiff]; rfl

@[simp]
theorem elementaryBirthDeathComplex_d_of_ne (k : ℕ) {M : ModuleCat.{v} R} (u : M ≅ M)
    {n : ℕ} (hn : n ≠ k) : (elementaryBirthDeathComplex k u).d (n + 1) n = 0 := by
  change ChainComplex.of.d _ _ (n + 1) n = 0
  simp only [ChainComplex.of.d, ↓reduceDIte, eqToHom_refl, elementaryBirthDeathDiff, hn]; rfl

/-- The elementary `(k, k + 1)` birth-death complex is contractible via `u.inv`. -/
noncomputable def elementaryBirthDeathComplexContractible (k : ℕ) {M : ModuleCat.{v} R}
    (u : M ≅ M) : Homotopy (𝟙 (elementaryBirthDeathComplex k u)) 0 where
  hom i j := if h : i = k ∧ j = k + 1 then
      eqToHom (by rw [elementaryBirthDeathComplex_X, h.1, elementaryBirthDeathObj_self]) ≫
        u.inv ≫ eqToHom (by rw [elementaryBirthDeathComplex_X, h.2, elementaryBirthDeathObj_succ])
    else 0
  zero i j hrel := by split_ifs with h <;> [exact absurd (show i + 1 = j by omega) hrel; rfl]
  comm i := by
    rw [Homotopy.prevD_chainComplex, HomologicalComplex.id_f,
      HomologicalComplex.zero_f_apply, add_zero]
    by_cases hik : i = k
    · subst hik; cases i with
      | zero => rw [Homotopy.dNext_zero_chainComplex, zero_add]; simp only [and_self, ↓reduceDIte,
          elementaryBirthDeathComplex_d_self, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
          Category.id_comp, Iso.inv_hom_id_assoc, eqToHom_trans]
      | succ m =>
        have hne : ¬ (m = m + 1 ∧ m + 1 = m + 1 + 1) := by omega
        rw [Homotopy.dNext_succ_chainComplex]; simp only [hne, ↓reduceDIte, comp_zero, zero_add,
          and_self, elementaryBirthDeathComplex_d_self, Category.assoc, eqToHom_trans_assoc,
          eqToHom_refl, Category.id_comp, Iso.inv_hom_id_assoc, eqToHom_trans]
    · by_cases hiks : i = k + 1
      · subst hiks; have hne : ¬ (k + 1 = k ∧ k + 1 + 1 = k + 1) := by omega
        rw [Homotopy.dNext_succ_chainComplex]; simp only [hne, ↓reduceDIte, zero_comp, add_zero,
          and_self, elementaryBirthDeathComplex_d_self, Category.assoc, eqToHom_trans_assoc,
          eqToHom_refl, Category.id_comp, Iso.hom_inv_id_assoc, eqToHom_trans]
      · have hX : (elementaryBirthDeathComplex k u).X i = 0 := by
          rw [elementaryBirthDeathComplex_X, elementaryBirthDeathObj_of_ne k M hik hiks]
        exact Limits.IsZero.eq_of_src (hX ▸ Limits.isZero_zero _) _ _

/-- Explicit chain homotopy equivalence contracting `D ⊞ elementaryBirthDeathComplex k u` to `D`. -/
noncomputable def uncoupledBirthDeathHomotopyEquiv (D : ChainComplex (ModuleCat.{v} R) ℕ) (k : ℕ)
    {M : ModuleCat.{v} R} (u : M ≅ M) :
    HomotopyEquiv (D ⊞ elementaryBirthDeathComplex k u) D where
  hom := biprod.fst
  inv := biprod.inl
  homotopyHomInvId := by
    let E := elementaryBirthDeathComplex k u
    have h2 : Homotopy ((biprod.snd : D ⊞ E ⟶ E) ≫ (biprod.inr : E ⟶ D ⊞ E)) 0 := by
      simpa using ((elementaryBirthDeathComplexContractible k u).compRight
        (biprod.inr : E ⟶ D ⊞ E)).compLeft (biprod.snd : D ⊞ E ⟶ E)
    have h3 := (Homotopy.refl ((biprod.fst : D ⊞ E ⟶ D) ≫ biprod.inl)).add h2.symm
    exact (Homotopy.ofEq (add_zero _).symm).trans (h3.trans (Homotopy.ofEq biprod.total))
  homotopyInvHomId := Homotopy.ofEq biprod.inl_fst

/-- The graded module underlying a coupled Cerf `(k, k + 1)` birth-death stabilization of `D`. -/
noncomputable def coupledBirthDeathObj (D : ChainComplex (ModuleCat.{v} R) ℕ) (k : ℕ)
    (M : ModuleCat.{v} R) (i : ℕ) : ModuleCat.{v} R :=
  if i = k ∨ i = k + 1 then (D.X i ⊞ M) else D.X i

@[simp, grind =] theorem coupledBirthDeathObj_self (D : ChainComplex (ModuleCat.{v} R) ℕ) (k : ℕ)
    (M : ModuleCat.{v} R) : coupledBirthDeathObj D k M k = (D.X k ⊞ M) := by
  simp [coupledBirthDeathObj]

@[simp, grind =] theorem coupledBirthDeathObj_succ (D : ChainComplex (ModuleCat.{v} R) ℕ) (k : ℕ)
    (M : ModuleCat.{v} R) : coupledBirthDeathObj D k M (k + 1) = (D.X (k + 1) ⊞ M) := by
  simp [coupledBirthDeathObj]

@[simp] theorem coupledBirthDeathObj_of_ne (D : ChainComplex (ModuleCat.{v} R) ℕ) (k : ℕ)
    (M : ModuleCat.{v} R) {i : ℕ} (hk : i ≠ k) (hks : i ≠ k + 1) :
    coupledBirthDeathObj D k M i = D.X i := by simp [coupledBirthDeathObj, hk, hks]

section CoupledHelpers

variable (D : ChainComplex (ModuleCat.{v} R) ℕ) (k : ℕ) {M : ModuleCat.{v} R} (u : M ≅ M)
  (γ : D.X (k + 1) ⟶ M) (δ : M ⟶ D.X k)

private noncomputable def coupledBirthDeathDiff (n : ℕ) :
    coupledBirthDeathObj D k M (n + 1) ⟶ coupledBirthDeathObj D k M n :=
  if h1 : n = k then
    eqToHom (by rw [h1, coupledBirthDeathObj_succ]) ≫
      biprod.desc (biprod.lift (D.d (k + 1) k + γ ≫ u.inv ≫ δ) γ) (biprod.lift δ u.hom) ≫
      eqToHom (by rw [h1, coupledBirthDeathObj_self])
  else if h2 : n = k + 1 then
    eqToHom (by rw [h2, coupledBirthDeathObj_of_ne D k M (by omega) (by omega)]) ≫
      biprod.lift (D.d (k + 2) (k + 1)) (-(D.d (k + 2) (k + 1) ≫ γ ≫ u.inv)) ≫
      eqToHom (by rw [h2, coupledBirthDeathObj_succ])
  else if h3 : n + 1 = k then
    eqToHom (by rw [h3, coupledBirthDeathObj_self]) ≫
      biprod.desc (D.d k n) (-(u.inv ≫ δ ≫ D.d k n)) ≫
      eqToHom (by rw [coupledBirthDeathObj_of_ne D k M (by omega) (by omega)])
  else
    eqToHom (coupledBirthDeathObj_of_ne D k M (by omega) (by omega)) ≫ D.d (n + 1) n ≫
      eqToHom (coupledBirthDeathObj_of_ne D k M (by omega) (by omega)).symm

private lemma coupledBirthDeathDiff_self :
    coupledBirthDeathDiff D k u γ δ k = eqToHom (coupledBirthDeathObj_succ D k M) ≫
      biprod.desc (biprod.lift (D.d (k + 1) k + γ ≫ u.inv ≫ δ) γ) (biprod.lift δ u.hom) ≫
      eqToHom (coupledBirthDeathObj_self D k M).symm := by simp [coupledBirthDeathDiff]

private lemma coupledBirthDeathDiff_succ :
    coupledBirthDeathDiff D k u γ δ (k + 1) =
      eqToHom (coupledBirthDeathObj_of_ne D k M (by omega) (by omega)) ≫
      biprod.lift (D.d (k + 2) (k + 1)) (-(D.d (k + 2) (k + 1) ≫ γ ≫ u.inv)) ≫
      eqToHom (coupledBirthDeathObj_succ D k M).symm := by simp [coupledBirthDeathDiff]

private lemma coupledBirthDeathDiff_pred (m : ℕ) (γ' : D.X (m + 1 + 1) ⟶ M)
    (δ' : M ⟶ D.X (m + 1)) :
    coupledBirthDeathDiff D (m + 1) u γ' δ' m = eqToHom (coupledBirthDeathObj_self D (m + 1) M) ≫
      biprod.desc (D.d (m + 1) m) (-(u.inv ≫ δ' ≫ D.d (m + 1) m)) ≫
      eqToHom (coupledBirthDeathObj_of_ne D (m + 1) M (by omega) (by omega)).symm := by
  simp [coupledBirthDeathDiff, show ¬ (m = m + 1 + 1) from by omega]

private lemma coupledBirthDeathDiff_other {n : ℕ} (h1 : n ≠ k) (h2 : n ≠ k + 1) (h3 : n + 1 ≠ k) :
    coupledBirthDeathDiff D k u γ δ n = eqToHom (coupledBirthDeathObj_of_ne D k M h3 (by omega)) ≫
      D.d (n + 1) n ≫ eqToHom (coupledBirthDeathObj_of_ne D k M h1 h2).symm := by
  simp [coupledBirthDeathDiff, h1, h2, h3]

private lemma coupledBirthDeathDiff_comp_eq_zero (n : ℕ) :
    coupledBirthDeathDiff D k u γ δ (n + 1) ≫ coupledBirthDeathDiff D k u γ δ n = 0 := by
  by_cases h1 : n = k
  · subst h1; rw [coupledBirthDeathDiff_succ, coupledBirthDeathDiff_self]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [reassoc_of% (show biprod.lift (D.d (n + 2) (n + 1)) (-(D.d (n + 2) (n + 1) ≫ γ ≫ u.inv))
      ≫ biprod.desc (biprod.lift (D.d (n + 1) n + γ ≫ u.inv ≫ δ) γ) (biprod.lift δ u.hom) = 0
      from by apply biprod.hom_ext <;> simp [Category.assoc, Preadditive.comp_add,
        Preadditive.add_comp, Iso.inv_hom_id]), zero_comp, comp_zero]
  · by_cases h2 : n = k + 1
    · subst h2; rw [coupledBirthDeathDiff_other D k u γ δ (by omega) (by omega) (by omega),
        coupledBirthDeathDiff_succ]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [reassoc_of% (show D.d (k + 3) (k + 2) ≫ biprod.lift (D.d (k + 2) (k + 1))
        (-(D.d (k + 2) (k + 1) ≫ γ ≫ u.inv)) = 0 from by
          apply biprod.hom_ext <;> simp [HomologicalComplex.d_comp_d_assoc]), zero_comp, comp_zero]
    · by_cases h3 : n + 1 = k
      · subst h3; rw [coupledBirthDeathDiff_self, coupledBirthDeathDiff_pred]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        rw [reassoc_of% (show biprod.desc (biprod.lift (D.d (n + 1 + 1) (n + 1) + γ ≫ u.inv ≫ δ)
          γ) (biprod.lift δ u.hom) ≫ biprod.desc (D.d (n + 1) n)
          (-(u.inv ≫ δ ≫ D.d (n + 1) n)) = 0 from by apply biprod.hom_ext' <;>
            simp [Category.assoc, Preadditive.add_comp, HomologicalComplex.d_comp_d,
              Iso.hom_inv_id_assoc]), zero_comp, comp_zero]
      · by_cases h4 : n + 2 = k
        · subst h4; rw [coupledBirthDeathDiff_pred,
            coupledBirthDeathDiff_other D (n + 2) u γ δ (by omega) (by omega) (by omega)]
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          rw [reassoc_of% (show biprod.desc (D.d (n + 1 + 1) (n + 1))
            (-(u.inv ≫ δ ≫ D.d (n + 1 + 1) (n + 1))) ≫ D.d (n + 1) n = 0 from by
              apply biprod.hom_ext' <;> simp [Category.assoc, HomologicalComplex.d_comp_d]),
            zero_comp, comp_zero]
        · rw [coupledBirthDeathDiff_other D k u γ δ (by omega) (by omega) (by omega),
            coupledBirthDeathDiff_other D k u γ δ h1 h2 h3]
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
            HomologicalComplex.d_comp_d_assoc, zero_comp, comp_zero]

/-- The coupled Cerf `(k, k + 1)` birth-death chain complex obtained by attaching a canceling pair
`(M, u)` to `D` with nonzero cross-terms `γ : D.X (k + 1) ⟶ M` and `δ : M ⟶ D.X k`. -/
noncomputable def coupledBirthDeathComplex : ChainComplex (ModuleCat.{v} R) ℕ :=
  ChainComplex.of (coupledBirthDeathObj D k M)
    (coupledBirthDeathDiff D k u γ δ) (coupledBirthDeathDiff_comp_eq_zero D k u γ δ)

@[simp, grind =] theorem coupledBirthDeathComplex_X (i : ℕ) :
    (coupledBirthDeathComplex D k u γ δ).X i = coupledBirthDeathObj D k M i := by
  rw [coupledBirthDeathComplex]

private lemma coupledBirthDeathComplex_d (n : ℕ) :
    (coupledBirthDeathComplex D k u γ δ).d (n + 1) n =
      eqToHom (coupledBirthDeathComplex_X D k u γ δ (n + 1)) ≫
        coupledBirthDeathDiff D k u γ δ n ≫
        eqToHom (coupledBirthDeathComplex_X D k u γ δ n).symm := by
  change ChainComplex.of.d _ _ (n + 1) n = _
  simp only [ChainComplex.of.d, ↓reduceDIte, eqToHom_refl, Category.id_comp]; rfl

@[simp]
theorem coupledBirthDeathComplex_d_self :
    (coupledBirthDeathComplex D k u γ δ).d (k + 1) k =
      eqToHom (by rw [coupledBirthDeathComplex_X, coupledBirthDeathObj_succ]) ≫
        biprod.desc (biprod.lift (D.d (k + 1) k + γ ≫ u.inv ≫ δ) γ) (biprod.lift δ u.hom) ≫
        eqToHom (by rw [coupledBirthDeathComplex_X, coupledBirthDeathObj_self]) := by
  change ChainComplex.of.d _ _ (k + 1) k = _
  simp only [ChainComplex.of.d, ↓reduceDIte, eqToHom_refl, coupledBirthDeathDiff_self]; rfl

private noncomputable def coupledBirthDeathShearIso (i : ℕ) :
    (coupledBirthDeathComplex D k u γ δ).X i ≅ (D ⊞ elementaryBirthDeathComplex k u).X i :=
  if h1 : i = k then
    eqToIso (by rw [coupledBirthDeathComplex_X, h1, coupledBirthDeathObj_self]) ≪≫
      { hom := biprod.desc (biprod.lift (𝟙 (D.X k)) 0) (biprod.lift (-(u.inv ≫ δ)) (𝟙 M))
        inv := biprod.desc (biprod.lift (𝟙 (D.X k)) 0) (biprod.lift (u.inv ≫ δ) (𝟙 M))
        hom_inv_id := by apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp
        inv_hom_id := by apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp } ≪≫
      biprod.mapIso (eqToIso (by rw [h1])) (eqToIso (by
        rw [elementaryBirthDeathComplex_X, h1, elementaryBirthDeathObj_self])).symm ≪≫
      (HomologicalComplex.biprodXIso D (elementaryBirthDeathComplex k u) i).symm
  else if h2 : i = k + 1 then
    eqToIso (by rw [coupledBirthDeathComplex_X, h2, coupledBirthDeathObj_succ]) ≪≫
      { hom := biprod.desc (biprod.lift (𝟙 (D.X (k + 1))) (γ ≫ u.inv)) (biprod.lift 0 (𝟙 M))
        inv := biprod.desc (biprod.lift (𝟙 (D.X (k + 1))) (-(γ ≫ u.inv))) (biprod.lift 0 (𝟙 M))
        hom_inv_id := by apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp
        inv_hom_id := by apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp } ≪≫
      biprod.mapIso (eqToIso (by rw [h2])) (eqToIso (by
        rw [elementaryBirthDeathComplex_X, h2, elementaryBirthDeathObj_succ])).symm ≪≫
      (HomologicalComplex.biprodXIso D (elementaryBirthDeathComplex k u) i).symm
  else
    eqToIso (by rw [coupledBirthDeathComplex_X, coupledBirthDeathObj_of_ne D k M h1 h2]) ≪≫
      { hom := biprod.inl, inv := biprod.fst, hom_inv_id := biprod.inl_fst
        inv_hom_id := by
          have h0 : (elementaryBirthDeathComplex k u).X i = 0 := by
            rw [elementaryBirthDeathComplex_X, elementaryBirthDeathObj_of_ne k M h1 h2]
          simpa [Limits.IsZero.eq_of_tgt (h0 ▸ Limits.isZero_zero _)
            (biprod.snd : D.X i ⊞ _ ⟶ _) 0] using (biprod.total (X := D.X i)
            (Y := (elementaryBirthDeathComplex k u).X i)) } ≪≫
      (HomologicalComplex.biprodXIso D (elementaryBirthDeathComplex k u) i).symm

/-- Explicit chain complex isomorphism (Gaussian elimination) untwisting the coupled Cerf
`(k, k + 1)` birth-death complex into `D ⊞ elementaryBirthDeathComplex k u`. -/
noncomputable def coupledBirthDeathIso :
    coupledBirthDeathComplex D k u γ δ ≅ D ⊞ elementaryBirthDeathComplex k u :=
  HomologicalComplex.Hom.isoOfComponents (coupledBirthDeathShearIso D k u γ δ) <| by
    intro i j hij; change j + 1 = i at hij; subst hij
    have hd_biprod : (D ⊞ elementaryBirthDeathComplex k u).d (j + 1) j =
        (HomologicalComplex.biprodXIso D (elementaryBirthDeathComplex k u) (j + 1)).hom ≫
          biprod.map (D.d (j + 1) j) ((elementaryBirthDeathComplex k u).d (j + 1) j) ≫
          (HomologicalComplex.biprodXIso D (elementaryBirthDeathComplex k u) j).inv := by
      apply HomologicalComplex.biprodX_ext_from <;> apply HomologicalComplex.biprodX_ext_to <;>
        first
        | (rw [(biprod.inl : D ⟶ _).comm (j + 1) j]; simp only [Category.assoc, Category.comp_id,
            comp_zero, ← HomologicalComplex.inl_biprodXIso_inv,
            ← HomologicalComplex.biprodXIso_hom_fst, ← HomologicalComplex.biprodXIso_hom_snd,
            Iso.inv_hom_id_assoc, biprod.inl_map_assoc, biprod.inl_fst, biprod.inl_snd])
        | (rw [(biprod.inr : elementaryBirthDeathComplex k u ⟶ _).comm (j + 1) j]
           simp only [Category.assoc, Category.comp_id, comp_zero,
             ← HomologicalComplex.inr_biprodXIso_inv, ← HomologicalComplex.biprodXIso_hom_fst,
             ← HomologicalComplex.biprodXIso_hom_snd, Iso.inv_hom_id_assoc,
             biprod.inr_map_assoc, biprod.inr_fst, biprod.inr_snd])
    rw [hd_biprod]
    by_cases h1 : j = k
    · subst h1; rw [coupledBirthDeathComplex_d_self]
      simp only [coupledBirthDeathShearIso, ↓reduceDIte, Nat.add_eq_left, one_ne_zero,
        Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv, biprod.mapIso_hom, Category.assoc,
        Iso.inv_hom_id_assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]; congr 1
      have hcancel : biprod.desc (biprod.lift (𝟙 (D.X (j + 1))) (γ ≫ u.inv)) (biprod.lift 0 (𝟙 M))
          ≫ biprod.map (D.d (j + 1) j) u.hom =
          biprod.desc (biprod.lift (D.d (j + 1) j + γ ≫ u.inv ≫ δ) γ) (biprod.lift δ u.hom) ≫
            biprod.desc (biprod.lift (𝟙 (D.X j)) 0) (biprod.lift (-(u.inv ≫ δ)) (𝟙 M)) := by
        apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
          simp [Category.assoc, Preadditive.add_comp, Iso.inv_hom_id, Iso.hom_inv_id_assoc]
      have hmap : biprod.map (𝟙 (D.X (j + 1))) (eqToHom (by rw [elementaryBirthDeathComplex_X,
              elementaryBirthDeathObj_succ] : M = (elementaryBirthDeathComplex j u).X (j + 1))) ≫
            biprod.map (D.d (j + 1) j) ((elementaryBirthDeathComplex j u).d (j + 1) j) =
          biprod.map (D.d (j + 1) j) u.hom ≫ biprod.map (𝟙 (D.X j)) (eqToHom (by
            rw [elementaryBirthDeathComplex_X, elementaryBirthDeathObj_self] :
            M = (elementaryBirthDeathComplex j u).X j)) := by
        apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
          simp [elementaryBirthDeathComplex_d_self, Category.assoc]
      rw [reassoc_of% hmap, ← Category.assoc, hcancel, Category.assoc]
    · by_cases h2 : j = k + 1
      · subst h2
        have ha : ¬ (k + 1 + 1 = k) := by omega
        have hb : ¬ (k + 1 + 1 = k + 1) := by omega
        rw [coupledBirthDeathComplex_d, coupledBirthDeathDiff_succ,
          elementaryBirthDeathComplex_d_of_ne k u (n := k + 1) (by omega)]
        simp only [coupledBirthDeathShearIso, ↓reduceDIte, h1, ha, hb, Iso.trans_hom,
          Iso.symm_hom, eqToIso.hom, eqToIso.inv, biprod.mapIso_hom, Category.assoc,
          Iso.inv_hom_id_assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]; congr 1
        rw [reassoc_of% (show (biprod.inl : D.X (k + 2) ⟶ D.X (k + 2) ⊞
              (elementaryBirthDeathComplex k u).X (k + 2)) ≫
              biprod.map (D.d (k + 1 + 1) (k + 1)) 0 =
            biprod.lift (D.d (k + 2) (k + 1)) (-(D.d (k + 2) (k + 1) ≫ γ ≫ u.inv)) ≫
              biprod.desc (biprod.lift (𝟙 (D.X (k + 1))) (γ ≫ u.inv)) (biprod.lift 0 (𝟙 M)) ≫
              biprod.map (𝟙 (D.X (k + 1))) (eqToHom (by
                rw [elementaryBirthDeathComplex_X, elementaryBirthDeathObj_succ] :
                M = (elementaryBirthDeathComplex k u).X (k + 1))) from by
          apply biprod.hom_ext <;> simp [Category.assoc])]
      · by_cases h3 : j + 1 = k
        · subst h3; rw [coupledBirthDeathComplex_d, coupledBirthDeathDiff_pred,
            elementaryBirthDeathComplex_d_of_ne (j + 1) u (n := j) (by omega)]
          simp only [coupledBirthDeathShearIso, ↓reduceDIte, h1, h2, Iso.trans_hom, Iso.symm_hom,
            eqToIso.hom, eqToIso.inv, biprod.mapIso_hom, Category.assoc, Iso.inv_hom_id_assoc,
            eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]; congr 1
          rw [reassoc_of% (show biprod.desc (biprod.lift (𝟙 (D.X (j + 1))) 0)
                (biprod.lift (-(u.inv ≫ δ)) (𝟙 M)) ≫ biprod.map (𝟙 (D.X (j + 1)))
                  (eqToHom (by rw [elementaryBirthDeathComplex_X, elementaryBirthDeathObj_self] :
                    M = (elementaryBirthDeathComplex (j + 1) u).X (j + 1))) ≫
                biprod.map (D.d (j + 1) j) 0 =
              biprod.desc (D.d (j + 1) j) (-(u.inv ≫ δ ≫ D.d (j + 1) j)) ≫ (biprod.inl :
                D.X j ⟶ D.X j ⊞ (elementaryBirthDeathComplex (j + 1) u).X j) from by
            apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [Category.assoc])]
        · have hb : ¬ (j + 1 = k + 1) := by omega
          rw [coupledBirthDeathComplex_d, coupledBirthDeathDiff_other D k u γ δ h1 h2 h3,
            elementaryBirthDeathComplex_d_of_ne k u h1]
          simp only [coupledBirthDeathShearIso, ↓reduceDIte, h1, h2, h3, hb, Iso.trans_hom,
            Iso.symm_hom, eqToIso.hom, Category.assoc, Iso.inv_hom_id_assoc, eqToHom_trans_assoc,
            eqToHom_refl, Category.id_comp]; congr 1
          rw [reassoc_of% (show (biprod.inl : D.X (j + 1) ⟶
                D.X (j + 1) ⊞ (elementaryBirthDeathComplex k u).X (j + 1)) ≫
              biprod.map (D.d (j + 1) j) 0 = D.d (j + 1) j ≫
              (biprod.inl : D.X j ⟶ D.X j ⊞ (elementaryBirthDeathComplex k u).X j) from by
            apply biprod.hom_ext <;> simp)]

/-- Explicit chain homotopy equivalence canceling a coupled Cerf `(k, k + 1)` birth-death pair. -/
noncomputable def coupledBirthDeathHomotopyEquiv :
    HomotopyEquiv (coupledBirthDeathComplex D k u γ δ) D :=
  (HomotopyEquiv.ofIso (coupledBirthDeathIso D k u γ δ)).trans
    (uncoupledBirthDeathHomotopyEquiv D k u)

/-- Cerf `(k, k + 1)` handle birth-death cancellation: both uncoupled and coupled birth-death
stabilizations admit explicit chain homotopy equivalences to the base complex `D`, and hence
induce homology isomorphisms in every degree `i : ℕ`. -/
theorem handleBirthDeath_chainHomotopyEquiv :
    Nonempty (HomotopyEquiv (D ⊞ elementaryBirthDeathComplex k u) D) ∧
    Nonempty (HomotopyEquiv (coupledBirthDeathComplex D k u γ δ) D) ∧
    (∀ i : ℕ, Nonempty ((D ⊞ elementaryBirthDeathComplex k u).homology i ≅ D.homology i)) ∧
    (∀ i : ℕ, Nonempty ((coupledBirthDeathComplex D k u γ δ).homology i ≅ D.homology i)) :=
  ⟨⟨uncoupledBirthDeathHomotopyEquiv D k u⟩, ⟨coupledBirthDeathHomotopyEquiv D k u γ δ⟩,
   fun i ↦ ⟨(uncoupledBirthDeathHomotopyEquiv D k u).toHomologyIso i⟩,
   fun i ↦ ⟨(coupledBirthDeathHomotopyEquiv D k u γ δ).toHomologyIso i⟩⟩

end CoupledHelpers
end BirthDeath

section BirthDeathTorsion

/-- Dimension profile of a rank-`m` elementary `(k, k + 1)` birth-death complex over `ℤ`. -/
def birthDeathRankInt (k : ℤ) (m : ℕ) (i : ℤ) : ℕ := if i = k ∨ i = k + 1 then m else 0

@[simp, grind =] theorem birthDeathRankInt_self (k : ℤ) (m : ℕ) :
    birthDeathRankInt k m k = m := by simp [birthDeathRankInt]

@[simp, grind =] theorem birthDeathRankInt_succ (k : ℤ) (m : ℕ) :
    birthDeathRankInt k m (k + 1) = m := by simp [birthDeathRankInt]

@[simp] theorem birthDeathRankInt_of_ne (k : ℤ) (m : ℕ) {i : ℤ} (hk : i ≠ k) (hks : i ≠ k + 1) :
    birthDeathRankInt k m i = 0 := by simp [birthDeathRankInt, hk, hks]

private def birthDeathDiffInt (F : Type u) [Field F] (k : ℤ) (m : ℕ) (a : Fˣ) (n : ℤ) :
    ModuleCat.of F (Fin (birthDeathRankInt k m (n + 1)) → F) ⟶
      ModuleCat.of F (Fin (birthDeathRankInt k m n) → F) :=
  if h : n = k then ModuleCat.ofHom
    { toFun := fun v r ↦ (a : F) * v (Fin.cast (by rw [h]; simp) r)
      map_add' := fun _ _ ↦ by ext; simp [mul_add]
      map_smul' := fun _ _ ↦ by ext; simp [mul_left_comm] }
  else 0

private lemma birthDeathDiffInt_comp_zero (F : Type u) [Field F] (k : ℤ) (m : ℕ) (a : Fˣ) (n : ℤ) :
    birthDeathDiffInt F k m a (n + 1) ≫ birthDeathDiffInt F k m a n = 0 := by
  unfold birthDeathDiffInt; split_ifs <;> first | omega | simp

/-- `ℤ`-indexed rank-`m` elementary `(k, k + 1)` birth-death chain complex over a field `F`. -/
def elementaryBirthDeathComplexInt (F : Type u) [Field F] (k : ℤ) (m : ℕ) (a : Fˣ) :
    ChainComplex (ModuleCat F) ℤ :=
  ChainComplex.of (fun i ↦ ModuleCat.of F (Fin (birthDeathRankInt k m i) → F))
    (birthDeathDiffInt F k m a) (birthDeathDiffInt_comp_zero F k m a)

/-- Standard basis of `elementaryBirthDeathComplexInt F k m a` in every degree `i : ℤ`. -/
noncomputable def elementaryBirthDeathBasisInt (F : Type u) [Field F] (k : ℤ) (m : ℕ) (a : Fˣ)
    (i : ℤ) : Module.Basis (Fin (birthDeathRankInt k m i)) F
      ((elementaryBirthDeathComplexInt F k m a).X i) :=
  (Pi.basisFun F (Fin (birthDeathRankInt k m i)) :
    Module.Basis (Fin (birthDeathRankInt k m i)) F
      ((elementaryBirthDeathComplexInt F k m a).X i))

private lemma elementaryBirthDeathComplexInt_d_ne (F : Type u) [Field F] (k : ℤ) (m : ℕ)
    (a : Fˣ) {i j : ℤ} (h : j ≠ k) : (elementaryBirthDeathComplexInt F k m a).d i j = 0 := by
  change ChainComplex.of.d (fun r ↦ ModuleCat.of F (Fin (birthDeathRankInt k m r) → F))
    (birthDeathDiffInt F k m a) i j = 0
  unfold ChainComplex.of.d; split_ifs <;> simp [birthDeathDiffInt, h]

private lemma elementaryBirthDeathComplexInt_d_self_repr (F : Type u) [Field F] (k : ℤ)
    (m : ℕ) (a : Fˣ) (v : (elementaryBirthDeathComplexInt F k m a).X (k + 1))
    (r : Fin (birthDeathRankInt k m k)) :
    (elementaryBirthDeathBasisInt F k m a k).repr
        (((elementaryBirthDeathComplexInt F k m a).d (k + 1) k).hom v) r =
      (a : F) * (elementaryBirthDeathBasisInt F k m a (k + 1)).repr v (Fin.cast (by simp) r) := by
  change (ChainComplex.of.d (fun r ↦ ModuleCat.of F (Fin (birthDeathRankInt k m r) → F))
    (birthDeathDiffInt F k m a) (k + 1) k).hom v r = _
  simp [ChainComplex.of.d, birthDeathDiffInt, elementaryBirthDeathBasisInt]; rfl

/-- The `ℤ`-indexed elementary `(k, k + 1)` birth-death complex over a field is acyclic. -/
theorem elementaryBirthDeathComplexInt_acyclic (F : Type u) [Field F] (k : ℤ) (m : ℕ) (a : Fˣ) :
    (elementaryBirthDeathComplexInt F k m a).Acyclic := by
  intro i
  rw [(elementaryBirthDeathComplexInt F k m a).exactAt_iff_range_eq_ker
    (ChainComplex.prev ℤ i) (ChainComplex.next ℤ i)]
  ext v; simp only [LinearMap.mem_range, LinearMap.mem_ker]
  by_cases h1 : i = k
  · subst h1; rw [elementaryBirthDeathComplexInt_d_ne F i m a (i := i) (j := i - 1) (by omega)]
    refine ⟨fun _ ↦ by simp, fun _ ↦ ⟨(elementaryBirthDeathBasisInt F i m a (i + 1)).equivFun.symm
      (fun r ↦ (a⁻¹ : Fˣ) * (elementaryBirthDeathBasisInt F i m a i).repr v
        (Fin.cast (by simp) r)), ?_⟩⟩
    apply (elementaryBirthDeathBasisInt F i m a i).repr.injective; ext r
    rw [elementaryBirthDeathComplexInt_d_self_repr, ← Module.Basis.equivFun_apply,
      LinearEquiv.apply_symm_apply]; simp
  · by_cases h2 : i = k + 1
    · subst h2
      rw [elementaryBirthDeathComplexInt_d_ne F k m a (i := k + 1 + 1) (j := k + 1) (by omega)]
      have hinj : ∀ (j : ℤ), j = k →
          ((elementaryBirthDeathComplexInt F k m a).d (k + 1) j).hom v = 0 → v = 0 := by
        intro j hj hz; subst hj
        apply (elementaryBirthDeathBasisInt F j m a (j + 1)).repr.injective; ext r
        have hvr := congrArg (fun x ↦ (elementaryBirthDeathBasisInt F j m a j).repr x
          (Fin.cast (by simp) r)) hz
        rw [elementaryBirthDeathComplexInt_d_self_repr, map_zero, Finsupp.coe_zero,
          Pi.zero_apply] at hvr
        simp [(mul_eq_zero.mp (by simpa using hvr)).resolve_left a.ne_zero]
      exact ⟨by rintro ⟨w, rfl⟩; simp,
        fun hv ↦ ⟨0, (hinj (k + 1 - 1) (add_sub_cancel_right k 1) hv).symm⟩⟩
    · have hv0 : v = 0 := (elementaryBirthDeathBasisInt F k m a i).repr.injective
        (Finsupp.ext fun r ↦ Fin.elim0 ((birthDeathRankInt_of_ne k m h1 h2) ▸ r))
      subst hv0; exact ⟨fun _ ↦ by simp, fun _ ↦ ⟨0, by simp⟩⟩

/-- Reidemeister torsion of `elementaryBirthDeathComplexInt F k m a` equals
`((a : F) ^ m) ^ ((k - 1).negOnePow : ℤ)`. -/
theorem reidemeisterTorsion_elementaryBirthDeathComplexInt (F : Type u) [Field F] (k : ℤ)
    (m : ℕ) (a : Fˣ) :
    (elementaryBirthDeathComplexInt F k m a).reidemeisterTorsion
        (elementaryBirthDeathBasisInt F k m a) = ((a : F) ^ m) ^ ((k - 1).negOnePow : ℤ) := by
  have hacyc := elementaryBirthDeathComplexInt_acyclic F k m a
  have hconc : ∀ i : ℤ, i ≠ (k - 1) + 1 → i ≠ (k - 1) + 1 + 1 → birthDeathRankInt k m i = 0 :=
    fun i _ _ ↦ birthDeathRankInt_of_ne k m (by omega) (by omega)
  rw [HomologicalComplex.reidemeisterTorsion_eq_det_zpow (j := k - 1) hacyc hconc]
  congr 1; have hk1 : k - 1 + 1 = k := by omega
  have hcard := HomologicalComplex.card_eq_card_of_concentrated
    (elementaryBirthDeathBasisInt F k m a) hacyc hconc
  have hmat : (elementaryBirthDeathBasisInt F k m a (k - 1 + 1)).toMatrix
        (fun r ↦ ((elementaryBirthDeathComplexInt F k m a).d (k - 1 + 1 + 1) (k - 1 + 1)).hom
          (elementaryBirthDeathBasisInt F k m a (k - 1 + 1 + 1) (Fin.cast hcard r))) =
      Matrix.diagonal (fun _ ↦ (a : F)) := by
    ext r s; rw [Module.Basis.toMatrix_apply, Matrix.diagonal_apply]
    have hcast : ∀ (n : ℤ) (hn : n = k) (v : (elementaryBirthDeathComplexInt F k m a).X (n + 1))
        (t : Fin (birthDeathRankInt k m n)), ((elementaryBirthDeathBasisInt F k m a n).repr
          (((elementaryBirthDeathComplexInt F k m a).d (n + 1) n).hom v)) t = (a : F) *
        ((elementaryBirthDeathBasisInt F k m a (n + 1)).repr v) (Fin.cast (by subst hn; simp) t) :=
      fun n hn v t ↦ by subst hn; exact elementaryBirthDeathComplexInt_d_self_repr F n m a v t
    rw [hcast (k - 1 + 1) hk1 _ r]
    simp only [Module.Basis.repr_self, Finsupp.single_apply, Fin.ext_iff, Fin.val_cast]
    by_cases hrs : r = s; · subst hrs; simp
    · have hne : (s : ℕ) ≠ (r : ℕ) := fun h ↦ hrs (Fin.ext h.symm); simp [hne, hne.symm]
  rw [Module.Basis.det_apply, hmat, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, hk1, birthDeathRankInt_self]

section
variable {F : Type u} [Field F]

/-- Pure `(k, k + 1)` birth-death stabilization with unit differential multiplies Reidemeister
torsion by `(-1) ^ (m * finrank (range (C.d k (k - 1))))`. -/
theorem reidemeisterTorsion_birthDeath_eq {C : ChainComplex (ModuleCat F) ℤ} {n : ℤ → ℕ}
    (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i)) (k : ℤ) (m : ℕ) :
    (C ⊞ elementaryBirthDeathComplexInt F k m 1).reidemeisterTorsion
        (fun i ↦ (HomologicalComplex.biprodXBasis (c i)
          (elementaryBirthDeathBasisInt F k m 1 i)).reindex finSumFinEquiv) =
      (-1 : F) ^ (m * Module.finrank F (LinearMap.range (C.d k (k - 1)).hom)) *
        C.reidemeisterTorsion c := by
  rw [HomologicalComplex.reidemeisterTorsion_biprod,
    reidemeisterTorsion_elementaryBirthDeathComplexInt]
  simp only [Units.val_one, one_pow, one_zpow, mul_one]; congr 1
  have hsingle : (∏ᶠ j : ℤ, (-1 : F) ^ (Module.finrank F (LinearMap.range
          ((elementaryBirthDeathComplexInt F k m 1).d (j + 1 + 1) (j + 1)).hom) *
          Module.finrank F (LinearMap.range (C.d (j + 1) j).hom))) =
      (-1 : F) ^ (Module.finrank F (LinearMap.range
          ((elementaryBirthDeathComplexInt F k m 1).d ((k - 1) + 1 + 1) ((k - 1) + 1)).hom) *
          Module.finrank F (LinearMap.range (C.d ((k - 1) + 1) (k - 1)).hom)) := by
    apply finprod_eq_single _ (k - 1); intro j hj
    rw [elementaryBirthDeathComplexInt_d_ne F k m 1 (by omega), ModuleCat.hom_zero,
      LinearMap.range_zero, finrank_bot, zero_mul, pow_zero]
  rw [hsingle]; have hk1 : k - 1 + 1 = k := by omega
  have hrank : Module.finrank F (LinearMap.range
      ((elementaryBirthDeathComplexInt F k m 1).d (k - 1 + 1 + 1) (k - 1 + 1)).hom) = m := by
    have hsurj : ∀ (t : ℤ), t = k → Function.Surjective
        ((elementaryBirthDeathComplexInt F k m 1).d (t + 1) t).hom := by
      intro t ht; subst ht; intro v
      refine ⟨(elementaryBirthDeathBasisInt F t m 1 (t + 1)).equivFun.symm
        (fun r ↦ (elementaryBirthDeathBasisInt F t m 1 t).repr v (Fin.cast (by simp) r)), ?_⟩
      apply (elementaryBirthDeathBasisInt F t m 1 t).repr.injective; ext r
      rw [elementaryBirthDeathComplexInt_d_self_repr, ← Module.Basis.equivFun_apply,
        LinearEquiv.apply_symm_apply]; simp
    rw [LinearMap.range_eq_top.mpr (hsurj (k - 1 + 1) hk1), finrank_top]
    change Module.finrank F (Fin (birthDeathRankInt k m (k - 1 + 1)) → F) = m; simp [hk1]
  rw [hrank, hk1]

/-- Pure `(k, k + 1)` birth-death stabilization preserves squared Reidemeister torsion `τ^2`. -/
theorem reidemeisterTorsion_birthDeath_sq_eq {C : ChainComplex (ModuleCat F) ℤ} {n : ℤ → ℕ}
    (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i)) (k : ℤ) (m : ℕ) :
    ((C ⊞ elementaryBirthDeathComplexInt F k m 1).reidemeisterTorsion
        (fun i ↦ (HomologicalComplex.biprodXBasis (c i)
          (elementaryBirthDeathBasisInt F k m 1 i)).reindex finSumFinEquiv)) ^ 2 =
      (C.reidemeisterTorsion c) ^ 2 := by
  rw [reidemeisterTorsion_birthDeath_eq, mul_pow, ← pow_mul, mul_comm _ 2, pow_mul]; simp

end
end BirthDeathTorsion

/-! ## Section 2: Handleslide Transvections, `K_1`, Whitehead Group, and Reidemeister Torsion -/

section Handleslides
open scoped Matrix
variable {R : Type u} [Ring R]

private def rebasisDiffAt (C : ChainComplex (ModuleCat.{v} R) ℕ) (k : ℕ)
    (e : C.X k ≃ₗ[R] C.X k) (n : ℕ) : C.X (n + 1) ⟶ C.X n :=
  if h1 : n = k then C.d (n + 1) n ≫ eqToHom (by rw [h1]) ≫ e.toModuleIso.hom ≫ eqToHom (by rw [h1])
  else if h2 : n + 1 = k then
    eqToHom (by rw [h2]) ≫ e.toModuleIso.inv ≫ eqToHom (by rw [h2]) ≫ C.d (n + 1) n
  else C.d (n + 1) n

private lemma rebasisDiffAt_comp_zero (C : ChainComplex (ModuleCat.{v} R) ℕ) (k : ℕ)
    (e : C.X k ≃ₗ[R] C.X k) (n : ℕ) : rebasisDiffAt C k e (n + 1) ≫ rebasisDiffAt C k e n = 0 := by
  by_cases h1 : n = k
  · subst h1; have hb : ¬ (n + 1 + 1 = n) := by omega
    simp [rebasisDiffAt, hb]
  · by_cases h2 : n + 1 = k
    · subst h2; simp only [rebasisDiffAt, ↓reduceDIte, h1, eqToHom_refl, Category.id_comp,
        Category.comp_id, Category.assoc, Iso.hom_inv_id_assoc, HomologicalComplex.d_comp_d]
    · by_cases h3 : n + 2 = k <;> simp [rebasisDiffAt, h1, h2, h3, Category.assoc]

/-- Chain complex obtained by conjugating degree `k` by `e : C.X k ≃ₗ[R] C.X k`. -/
def rebasisComplexAt (C : ChainComplex (ModuleCat.{v} R) ℕ) (k : ℕ) (e : C.X k ≃ₗ[R] C.X k) :
    ChainComplex (ModuleCat.{v} R) ℕ :=
  ChainComplex.of C.X (rebasisDiffAt C k e) (rebasisDiffAt_comp_zero C k e)

@[simp, grind =] theorem rebasisComplexAt_X (C : ChainComplex (ModuleCat.{v} R) ℕ) (k : ℕ)
    (e : C.X k ≃ₗ[R] C.X k) (i : ℕ) : (rebasisComplexAt C k e).X i = C.X i :=
  by rw [rebasisComplexAt]

/-- Explicit chain isomorphism between `C` and `rebasisComplexAt C k e`. -/
def rebasisComplexAtIso (C : ChainComplex (ModuleCat.{v} R) ℕ) (k : ℕ) (e : C.X k ≃ₗ[R] C.X k) :
    C ≅ rebasisComplexAt C k e :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i ↦ if h : i = k then by subst h; exact e.toModuleIso else Iso.refl (C.X i)) <| by
    intro i j hij; change j + 1 = i at hij; subst hij
    change _ ≫ ChainComplex.of.d C.X (rebasisDiffAt C k e) (j + 1) j = _
    simp only [ChainComplex.of.d, ↓reduceDIte, eqToHom_refl, rebasisDiffAt]
    by_cases h1 : j = k
    · subst h1; simp only [↓reduceDIte, Nat.add_eq_left, one_ne_zero, Iso.refl_hom,
        Category.id_comp, eqToHom_refl, Category.comp_id]; rfl
    · by_cases h2 : j + 1 = k
      · subst h2; simp only [↓reduceDIte, h1, Iso.refl_hom, eqToHom_refl, Category.id_comp,
          Iso.hom_inv_id_assoc]; exact (Category.comp_id _).symm
      · simp only [↓reduceDIte, h1, h2, Iso.refl_hom, Category.id_comp]
        exact (Category.comp_id _).symm

/-- Explicit chain homotopy equivalence induced by conjugating degree `k` by `e`. -/
def rebasisComplexAtHomotopyEquiv (C : ChainComplex (ModuleCat.{v} R) ℕ) (k : ℕ)
    (e : C.X k ≃ₗ[R] C.X k) :
    HomotopyEquiv C (rebasisComplexAt C k e) := HomotopyEquiv.ofIso (rebasisComplexAtIso C k e)

/-- Left `R`-linear automorphism of `Fin n → R` induced by `TauCeti.transvectionUnit hij c`. -/
def transvectionLinearEquiv {n : ℕ} {i j : Fin n} (hij : i ≠ j) (c : R) :
    (Fin n → R) ≃ₗ[R] (Fin n → R) :=
  LinearEquiv.ofLinearMap
    (Matrix.vecMulLinear (TauCeti.transvectionUnit hij c : Matrix (Fin n) (Fin n) R))
    (Matrix.vecMulLinear (((TauCeti.transvectionUnit hij c)⁻¹ : GL (Fin n) R) : _))
    (LinearMap.ext fun v ↦ by simp only [LinearMap.comp_apply, Matrix.vecMulLinear_apply,
      LinearMap.id_apply, Matrix.vecMul_vecMul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.vecMul_one])
    (LinearMap.ext fun v ↦ by simp only [LinearMap.comp_apply, Matrix.vecMulLinear_apply,
      LinearMap.id_apply, Matrix.vecMul_vecMul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.vecMul_one])

@[simp, grind =] theorem transvectionLinearEquiv_apply {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (c : R) (v : Fin n → R) : transvectionLinearEquiv hij c v =
      Matrix.vecMul v (TauCeti.transvectionUnit hij c : Matrix (Fin n) (Fin n) R) :=
  by rw [transvectionLinearEquiv]; rfl

@[simp, grind =] theorem transvectionLinearEquiv_symm_apply {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (c : R) (v : Fin n → R) : (transvectionLinearEquiv hij c).symm v = Matrix.vecMul v
      (((TauCeti.transvectionUnit hij c)⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) :=
  by rw [transvectionLinearEquiv]; rfl

/-- Transport of `transvectionLinearEquiv hij c` along `e : M ≃ₗ[R] (Fin n → R)`. -/
def transvectionLinearEquivOn {M : Type v} [AddCommGroup M] [Module R M] {n : ℕ}
    (e : M ≃ₗ[R] (Fin n → R)) {i j : Fin n} (hij : i ≠ j) (c : R) : M ≃ₗ[R] M :=
  e.trans ((transvectionLinearEquiv hij c).trans e.symm)

/-- Every elementary handleslide transvection vanishes in algebraic `K_1(R)`. -/
theorem twoHandleSlide_algebraicK1_eq_one {n : ℕ} {i j : Fin n} (hij : i ≠ j) (c : R) :
    TauCeti.AlgebraicK1.mk R n (TauCeti.transvectionUnit hij c) = 1 := by
  rw [TauCeti.AlgebraicK1.mk_eq_one_iff]
  exact ⟨n, le_rfl, by simpa using TauCeti.transvectionUnit_mem_elementarySubgroup (A := R) hij c⟩

/-- The canonical trivial-units homomorphism `ℤˣ × Abelianization G →* K_1(ℤ[G])`. -/
noncomputable def trivialGroupRingUnitsHom (G : Type u) [Group G] :
    ℤˣ × Group.Abelianization G →* TauCeti.AlgebraicK1 (MonoidAlgebra ℤ G) :=
  ((TauCeti.AlgebraicK1.ofUnits (MonoidAlgebra ℤ G)).comp
      (MonoidAlgebra.unitsSingle.comp (MonoidHom.inl ℤˣ Gˣ))).coprod
    (Group.Abelianization.lift ((TauCeti.AlgebraicK1.ofUnits (MonoidAlgebra ℤ G)).comp
      (MonoidAlgebra.unitsSingle.comp
        ((MonoidHom.inr ℤˣ Gˣ).comp (toUnits : G ≃* Gˣ).toMonoidHom))))

/-- Every handleslide transvection over `ℤ[G]` vanishes in `Wh(G) = K_1(ℤ[G]) / ⟨±G⟩`. -/
theorem twoHandleSlide_whiteheadGroup_eq_one (G : Type u) [Group G] {n : ℕ} {i j : Fin n}
    (hij : i ≠ j) (c : MonoidAlgebra ℤ G) :
    QuotientGroup.mk' (trivialGroupRingUnitsHom G).range
      (TauCeti.AlgebraicK1.mk (MonoidAlgebra ℤ G) n (TauCeti.transvectionUnit hij c)) = 1 := by
  rw [twoHandleSlide_algebraicK1_eq_one, map_one]

/-- Every handleslide transvection over a commutative ring has determinant `1`. -/
theorem twoHandleSlide_det_eq_one {S : Type u} [CommRing S] {n : ℕ} {i j : Fin n}
    (hij : i ≠ j) (c : S) : Matrix.GeneralLinearGroup.det (TauCeti.transvectionUnit hij c) = 1 :=
  TauCeti.det_transvectionUnit hij c

/-- Basis-change linear equivalence induced by `TauCeti.transvectionUnit hij c`. -/
noncomputable def basisTransvectionEquiv {F : Type u} [Field F] {V : Type v} [AddCommGroup V]
    [Module F V] {n : ℕ} (b : Module.Basis (Fin n) F V) {i j : Fin n} (hij : i ≠ j) (c : F) :
    V ≃ₗ[F] V := transvectionLinearEquivOn b.equivFun hij c

/-- Basis family obtained from `b` by replacing degree `k` via a handleslide transvection. -/
noncomputable def transvectionBasisFamily {F : Type u} [Field F] {C : ChainComplex (ModuleCat F) ℤ}
    {m : ℤ → ℕ} (b : ∀ r, Module.Basis (Fin (m r)) F (C.X r)) (k : ℤ) {i j : Fin (m k)}
    (hij : i ≠ j) (c : F) (r : ℤ) : Module.Basis (Fin (m r)) F (C.X r) :=
  if h : r = k then h ▸ ((b k).map (basisTransvectionEquiv (b k) hij c)) else b r

/-- Changing the degree-`k` basis by a handleslide transvection preserves Reidemeister torsion. -/
theorem twoHandleSlide_reidemeisterTorsion_eq {F : Type u} [Field F]
    (C : ChainComplex (ModuleCat F) ℤ) {m : ℤ → ℕ} (b : ∀ r, Module.Basis (Fin (m r)) F (C.X r))
    (k : ℤ) {i j : Fin (m k)} (hij : i ≠ j) (c : F) :
    C.reidemeisterTorsion (transvectionBasisFamily b k hij c) = C.reidemeisterTorsion b := by
  rw [HomologicalComplex.reidemeisterTorsion_eq_mul_finprod_det C b,
    finprod_eq_one_of_forall_eq_one fun r ↦ ?_, mul_one]
  by_cases hr : r = k
  · subst hr; simp only [transvectionBasisFamily, ↓reduceDIte]
    have hmat : (b r).toMatrix (⇑((b r).map (basisTransvectionEquiv (b r) hij c))) =
        (TauCeti.transvectionUnit hij c : Matrix (Fin (m r)) (Fin (m r)) F)ᵀ := by
      ext p q; simp [Module.Basis.toMatrix_apply, basisTransvectionEquiv,
        transvectionLinearEquivOn, Matrix.vecMul, dotProduct, Module.Basis.repr_self,
        Finsupp.single_apply]
    rw [Module.Basis.det_apply, hmat, Matrix.det_transpose, TauCeti.coe_transvectionUnit,
      Matrix.det_transvection_of_ne _ _ hij, one_zpow]
  · simp [transvectionBasisFamily, hr, Module.Basis.det_self]

/-- Handleslide elementary matrix invariance: conjugating degree `k` of a chain complex by an
elementary transvection yields an explicit chain homotopy equivalence and homology isomorphisms
in every degree, while the transvection lies in `TauCeti.elementarySubgroup` and vanishes in
`TauCeti.AlgebraicK1`. -/
theorem twoHandleSlide_elementaryMatrix_invariance (C : ChainComplex (ModuleCat.{v} R) ℕ)
    (k : ℕ) {n : ℕ} (e : C.X k ≃ₗ[R] (Fin n → R)) {i j : Fin n} (hij : i ≠ j) (c : R) :
    Nonempty (HomotopyEquiv C (rebasisComplexAt C k (transvectionLinearEquivOn e hij c))) ∧
    (∀ m : ℕ, Nonempty (C.homology m ≅
      (rebasisComplexAt C k (transvectionLinearEquivOn e hij c)).homology m)) ∧
    TauCeti.transvectionUnit hij c ∈ TauCeti.elementarySubgroup (Fin n) R ∧
    TauCeti.AlgebraicK1.mk R n (TauCeti.transvectionUnit hij c) = 1 :=
  ⟨⟨rebasisComplexAtHomotopyEquiv C k (transvectionLinearEquivOn e hij c)⟩, fun m ↦
    ⟨(rebasisComplexAtHomotopyEquiv C k (transvectionLinearEquivOn e hij c)).toHomologyIso m⟩,
   TauCeti.transvectionUnit_mem_elementarySubgroup hij c, twoHandleSlide_algebraicK1_eq_one hij c⟩

end Handleslides

/-! ## Section 3: `(1, 2)`-Handle Presentations, Andrews-Curtis Moves, and Abelianization Complex -/

section AndrewsCurtis

open scoped Matrix

/-- Canonical `Group.Presentation` attached to a balanced relator tuple
`P : Fin n → FreeGroup (Fin n)`. -/
@[expose] def balancedGroupPresentation {n : ℕ} (P : Fin n → FreeGroup (Fin n)) :
    Group.Presentation (PresentedGroup (Set.range P)) (Fin n) :=
  Group.Presentation.presentedGroup (Set.range P)

@[simp, grind =] theorem balancedGroupPresentation_val {n : ℕ} (P : Fin n → FreeGroup (Fin n)) :
    (balancedGroupPresentation P).val = PresentedGroup.of := rfl

@[simp, grind =] theorem balancedGroupPresentation_rel {n : ℕ} (P : Fin n → FreeGroup (Fin n)) :
    (balancedGroupPresentation P).rel = Set.range P := rfl

@[simp] theorem balancedGroupPresentation_presentedGroupEquiv {n : ℕ}
    (P : Fin n → FreeGroup (Fin n)) :
    (balancedGroupPresentation P).presentedGroupEquiv =
      MulEquiv.refl (PresentedGroup (Set.range P)) :=
  Group.Presentation.presentedGroup_presentedGroupEquiv (Set.range P)

/-- Standard trivial balanced relator tuple `i ↦ x_i` of rank `n`. -/
def trivialRelators (n : ℕ) : Fin n → FreeGroup (Fin n) := fun i : Fin n ↦ FreeGroup.of i

@[simp, grind =] theorem trivialRelators_apply (n : ℕ) (i : Fin n) :
    trivialRelators n i = FreeGroup.of i := by rw [trivialRelators]

/-- The trivial balanced relator tuple of rank `n` presents the trivial group. -/
theorem subsingleton_presentedGroup_trivialRelators (n : ℕ) :
    Subsingleton (PresentedGroup (Set.range (trivialRelators n))) :=
  subsingleton_of_forall_eq 1 fun x ↦ by
    obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective x
    change PresentedGroup.mk (Set.range (trivialRelators n)) w = 1
    induction w using FreeGroup.induction_on with
    | one => exact map_one _
    | of i =>
      exact PresentedGroup.mk_eq_one_iff.mpr
        (Subgroup.subset_normalClosure (s := Set.range (trivialRelators n))
          ⟨i, trivialRelators_apply n i⟩)
    | inv_of _ ih => simp [ih]
    | mul _ _ ihu ihv => simp [ihu, ihv]

/-- Elementary `(1, 2)`-handle stabilization adding one new generator and relator `x_n`. -/
def stabilizeRelators {n : ℕ} (P : Fin n → FreeGroup (Fin n)) :
    Fin (n + 1) → FreeGroup (Fin (n + 1)) :=
  Fin.lastCases (FreeGroup.of (Fin.last n)) (fun i ↦ FreeGroup.map Fin.castSucc (P i))

@[simp, grind =] theorem stabilizeRelators_castSucc {n : ℕ} (P : Fin n → FreeGroup (Fin n))
    (i : Fin n) : stabilizeRelators P (Fin.castSucc i) = FreeGroup.map Fin.castSucc (P i) := by
  rw [stabilizeRelators, Fin.lastCases_castSucc]

@[simp, grind =] theorem stabilizeRelators_last {n : ℕ} (P : Fin n → FreeGroup (Fin n)) :
    stabilizeRelators P (Fin.last n) = FreeGroup.of (Fin.last n) := by
  rw [stabilizeRelators, Fin.lastCases_last]

private lemma lift_of_eq_mk {n : ℕ} (R : Set (FreeGroup (Fin n))) (w : FreeGroup (Fin n)) :
    FreeGroup.lift (PresentedGroup.of (rels := R)) w = PresentedGroup.mk R w := by
  induction w using FreeGroup.induction_on with
  | one => simp | of _ => rfl | inv_of _ ih => simp [ih] | mul _ _ ihu ihv => simp [ihu, ihv]

private lemma freeGroup_lift_map {α β G : Type*} [Group G] (g : α → β) (f : β → G)
    (w : FreeGroup α) : FreeGroup.lift f (FreeGroup.map g w) = FreeGroup.lift (f ∘ g) w := by
  induction w using FreeGroup.induction_on with
  | one => simp | of _ => simp | inv_of _ _ => simp [map_inv]
  | mul _ _ i1 i2 => simp [map_mul, i1, i2]

/-- Stabilization induces a canonical isomorphism
`PresentedGroup (Set.range (stabilizeRelators P)) ≃* PresentedGroup (Set.range P)`. -/
def stabilizeRelatorsMulEquiv {n : ℕ} (P : Fin n → FreeGroup (Fin n)) :
    PresentedGroup (Set.range (stabilizeRelators P)) ≃* PresentedGroup (Set.range P) := by
  let fwd : PresentedGroup (Set.range (stabilizeRelators P)) →* PresentedGroup (Set.range P) :=
    PresentedGroup.toGroup (f := Fin.lastCases (1 : PresentedGroup (Set.range P))
      PresentedGroup.of) <| by
      rintro _ ⟨j, rfl⟩; refine Fin.lastCases (by simp) (fun i ↦ ?_) j
      rw [stabilizeRelators_castSucc, freeGroup_lift_map,
        show Fin.lastCases (1 : PresentedGroup (Set.range P)) PresentedGroup.of ∘
            Fin.castSucc = PresentedGroup.of from funext fun _ ↦ by simp, lift_of_eq_mk]
      exact PresentedGroup.mk_eq_one_iff.mpr (Subgroup.subset_normalClosure ⟨i, rfl⟩)
  let bwd : PresentedGroup (Set.range P) →* PresentedGroup (Set.range (stabilizeRelators P)) :=
    PresentedGroup.toGroup (f := fun i ↦ PresentedGroup.of (Fin.castSucc i)) <| by
      rintro _ ⟨i, rfl⟩
      rw [show FreeGroup.lift (fun k ↦ PresentedGroup.of
            (rels := Set.range (stabilizeRelators P)) (Fin.castSucc k)) (P i) =
          PresentedGroup.mk (Set.range (stabilizeRelators P))
            (stabilizeRelators P (Fin.castSucc i)) by
          rw [stabilizeRelators_castSucc, ← lift_of_eq_mk, freeGroup_lift_map]; rfl]
      exact PresentedGroup.mk_eq_one_iff.mpr (Subgroup.subset_normalClosure ⟨_, rfl⟩)
  have hbf : bwd.comp fwd = MonoidHom.id _ := PresentedGroup.ext fun j ↦ Fin.lastCases (by
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, fwd, PresentedGroup.toGroup.of,
      Fin.lastCases_last, map_one]
    exact (PresentedGroup.mk_eq_one_iff.mpr (Subgroup.subset_normalClosure
      (s := Set.range (stabilizeRelators P)) ⟨Fin.last n, stabilizeRelators_last P⟩)).symm)
    (fun i ↦ by simp [fwd, bwd]) j
  have hfb : fwd.comp bwd = MonoidHom.id _ := PresentedGroup.ext fun i ↦ by simp [fwd, bwd]
  exact ⟨⟨fwd, bwd, DFunLike.congr_fun hbf, DFunLike.congr_fun hfb⟩, fwd.map_mul⟩

private lemma normalClosure_update {n : ℕ} (P Q : Fin n → FreeGroup (Fin n)) (i : Fin n)
    (hother : ∀ k ≠ i, Q k = P k) (h1 : Q i ∈ Subgroup.normalClosure (Set.range P))
    (h2 : P i ∈ Subgroup.normalClosure (Set.range Q)) :
    Subgroup.normalClosure (Set.range Q) = Subgroup.normalClosure (Set.range P) := by
  refine le_antisymm (Subgroup.normalClosure_le_normal ?_) (Subgroup.normalClosure_le_normal ?_)
  · rintro _ ⟨k, rfl⟩; by_cases hki : k = i
    · subst hki; exact h1
    · rw [hother k hki]; exact Subgroup.subset_normalClosure ⟨k, rfl⟩
  · rintro _ ⟨k, rfl⟩; by_cases hki : k = i
    · subst hki; exact h2
    · rw [← hother k hki]; exact Subgroup.subset_normalClosure ⟨k, rfl⟩

/-- Elementary Andrews-Curtis relator multiplication replacing relator `i` by `P i * P j`. -/
def relatorMul {n : ℕ} (i j : Fin n) (P : Fin n → FreeGroup (Fin n)) (k : Fin n) :
    FreeGroup (Fin n) := if k = i then P i * P j else P k

@[simp, grind =] theorem relatorMul_self {n : ℕ} (i j : Fin n) (P : Fin n → FreeGroup (Fin n)) :
    relatorMul i j P i = P i * P j := by simp [relatorMul]

@[simp] theorem relatorMul_of_ne {n : ℕ} (i j k : Fin n) (hki : k ≠ i)
    (P : Fin n → FreeGroup (Fin n)) : relatorMul i j P k = P k := by simp [relatorMul, hki]

/-- Relator multiplication for `i ≠ j` preserves the normal closure of relators. -/
theorem normalClosure_relatorMul {n : ℕ} {i j : Fin n} (hne : i ≠ j)
    (P : Fin n → FreeGroup (Fin n)) :
    Subgroup.normalClosure (Set.range (relatorMul i j P)) =
      Subgroup.normalClosure (Set.range P) := by
  refine normalClosure_update P (relatorMul i j P) i (fun k hk ↦ relatorMul_of_ne i j k hk P) ?_ ?_
  · rw [relatorMul_self]; exact mul_mem (Subgroup.subset_normalClosure ⟨i, rfl⟩)
      (Subgroup.subset_normalClosure ⟨j, rfl⟩)
  · have hi := Subgroup.subset_normalClosure (s := Set.range (relatorMul i j P)) ⟨i, rfl⟩
    have hj := Subgroup.subset_normalClosure (s := Set.range (relatorMul i j P)) ⟨j, rfl⟩
    rw [relatorMul_self] at hi; rw [relatorMul_of_ne i j j hne.symm] at hj
    simpa using mul_mem hi (inv_mem hj)

/-- Group isomorphism induced by relator multiplication (`i ≠ j`). -/
def relatorMulMulEquiv {n : ℕ} {i j : Fin n} (hne : i ≠ j) (P : Fin n → FreeGroup (Fin n)) :
    PresentedGroup (Set.range P) ≃* PresentedGroup (Set.range (relatorMul i j P)) :=
  QuotientGroup.quotientMulEquivOfEq (normalClosure_relatorMul hne P).symm

/-- Elementary Andrews-Curtis relator inversion replacing relator `i` by `(P i)⁻¹`. -/
def relatorInv {n : ℕ} (i : Fin n) (P : Fin n → FreeGroup (Fin n)) (k : Fin n) :
    FreeGroup (Fin n) := if k = i then (P i)⁻¹ else P k

@[simp, grind =] theorem relatorInv_self {n : ℕ} (i : Fin n) (P : Fin n → FreeGroup (Fin n)) :
    relatorInv i P i = (P i)⁻¹ := by simp [relatorInv]

@[simp] theorem relatorInv_of_ne {n : ℕ} (i k : Fin n) (hki : k ≠ i)
    (P : Fin n → FreeGroup (Fin n)) : relatorInv i P k = P k := by simp [relatorInv, hki]

/-- Relator inversion preserves the normal closure of relators. -/
theorem normalClosure_relatorInv {n : ℕ} (i : Fin n) (P : Fin n → FreeGroup (Fin n)) :
    Subgroup.normalClosure (Set.range (relatorInv i P)) =
      Subgroup.normalClosure (Set.range P) := by
  refine normalClosure_update P (relatorInv i P) i (fun k hk ↦ relatorInv_of_ne i k hk P) ?_ ?_
  · rw [relatorInv_self]; exact inv_mem (Subgroup.subset_normalClosure ⟨i, rfl⟩)
  · have hi := Subgroup.subset_normalClosure (s := Set.range (relatorInv i P)) ⟨i, rfl⟩
    rw [relatorInv_self] at hi; exact inv_mem_iff.mp hi

/-- Group isomorphism induced by relator inversion. -/
def relatorInvMulEquiv {n : ℕ} (i : Fin n) (P : Fin n → FreeGroup (Fin n)) :
    PresentedGroup (Set.range P) ≃* PresentedGroup (Set.range (relatorInv i P)) :=
  QuotientGroup.quotientMulEquivOfEq (normalClosure_relatorInv i P).symm

/-- Single-letter conjugator word `x_g` or `x_g⁻¹`. -/
def relatorConjWord {n : ℕ} (g : Fin n) (pos : Bool) : FreeGroup (Fin n) :=
  if pos then FreeGroup.of g else (FreeGroup.of g)⁻¹

/-- Elementary Andrews-Curtis relator conjugation replacing relator `i` by
`x_g^{±1} * P i * x_g^{∓1}`. -/
def relatorConj {n : ℕ} (i g : Fin n) (pos : Bool) (P : Fin n → FreeGroup (Fin n)) (k : Fin n) :
    FreeGroup (Fin n) :=
  if k = i then relatorConjWord g pos * P i * (relatorConjWord g pos)⁻¹ else P k

@[simp, grind =] theorem relatorConj_self {n : ℕ} (i g : Fin n) (pos : Bool)
    (P : Fin n → FreeGroup (Fin n)) :
    relatorConj i g pos P i = relatorConjWord g pos * P i * (relatorConjWord g pos)⁻¹ := by
  simp [relatorConj]

@[simp] theorem relatorConj_of_ne {n : ℕ} (i g k : Fin n) (pos : Bool) (hki : k ≠ i)
    (P : Fin n → FreeGroup (Fin n)) : relatorConj i g pos P k = P k := by simp [relatorConj, hki]

/-- Relator conjugation preserves the normal closure of relators. -/
theorem normalClosure_relatorConj {n : ℕ} (i g : Fin n) (pos : Bool)
    (P : Fin n → FreeGroup (Fin n)) :
    Subgroup.normalClosure (Set.range (relatorConj i g pos P)) =
      Subgroup.normalClosure (Set.range P) := by
  refine normalClosure_update P (relatorConj i g pos P) i
      (fun k hk ↦ relatorConj_of_ne i g k pos hk P) ?_ ?_
  · rw [relatorConj_self]; exact (Subgroup.normalClosure_normal (s := Set.range P)).conj_mem _
      (Subgroup.subset_normalClosure ⟨i, rfl⟩) _
  · have hi := Subgroup.subset_normalClosure (s := Set.range (relatorConj i g pos P)) ⟨i, rfl⟩
    rw [relatorConj_self] at hi
    have hc := (Subgroup.normalClosure_normal (s := Set.range (relatorConj i g pos P))).conj_mem _
      hi (relatorConjWord g pos)⁻¹
    exact (show (relatorConjWord g pos)⁻¹ * (relatorConjWord g pos * P i *
      (relatorConjWord g pos)⁻¹) * ((relatorConjWord g pos)⁻¹)⁻¹ = P i by group) ▸ hc

/-- Group isomorphism induced by relator conjugation. -/
def relatorConjMulEquiv {n : ℕ} (i g : Fin n) (pos : Bool) (P : Fin n → FreeGroup (Fin n)) :
    PresentedGroup (Set.range P) ≃* PresentedGroup (Set.range (relatorConj i g pos P)) :=
  QuotientGroup.quotientMulEquivOfEq (normalClosure_relatorConj i g pos P).symm

/-- Action of a free-group automorphism on a balanced relator tuple. -/
def mapRelators {n : ℕ} (φ : FreeGroup (Fin n) ≃* FreeGroup (Fin n))
    (P : Fin n → FreeGroup (Fin n)) (i : Fin n) : FreeGroup (Fin n) := φ (P i)

@[simp, grind =] theorem mapRelators_apply {n : ℕ} (φ : FreeGroup (Fin n) ≃* FreeGroup (Fin n))
    (P : Fin n → FreeGroup (Fin n)) (i : Fin n) : mapRelators φ P i = φ (P i) := by rw [mapRelators]

/-- Applying any automorphism of `FreeGroup (Fin n)` to all relators preserves the presented
group. -/
def mapRelatorsMulEquiv {n : ℕ} (φ : FreeGroup (Fin n) ≃* FreeGroup (Fin n))
    (P : Fin n → FreeGroup (Fin n)) :
    PresentedGroup (Set.range P) ≃* PresentedGroup (Set.range (mapRelators φ P)) :=
  QuotientGroup.congr (Subgroup.normalClosure (Set.range P))
    (Subgroup.normalClosure (Set.range (mapRelators φ P))) φ <| by
    erw [Subgroup.map_normalClosure (Set.range P) φ.toMonoidHom φ.surjective]
    congr 1; ext w; simp only [Set.mem_image, Set.mem_range, mapRelators_apply,
      MulEquiv.coe_toMonoidHom]
    exact ⟨by rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩,
      by rintro ⟨i, rfl⟩; exact ⟨P i, ⟨i, rfl⟩, rfl⟩⟩

/-- Elementary `1`-handle slide (`TauCeti.FreeGroup.nielsenMul`) on a balanced relator tuple. -/
noncomputable def nielsenSlide {n : ℕ} (a b : Fin n) (hab : a ≠ b) (m : ℤ)
    (P : Fin n → FreeGroup (Fin n)) : Fin n → FreeGroup (Fin n) :=
  mapRelators (TauCeti.FreeGroup.nielsenMul a b hab m) P

/-- Generator orientation reversal (`TauCeti.FreeGroup.generatorInversion`) on relators. -/
noncomputable def generatorInvert {n : ℕ} (P : Fin n → FreeGroup (Fin n)) :
    Fin n → FreeGroup (Fin n) := mapRelators TauCeti.FreeGroup.generatorInversion P

/-- Extended (`QAC`) Andrews-Curtis equivalence combining elementary relator moves,
`(1, 2)` stabilization, `nielsenSlide`, and `generatorInvert`. -/
inductive QACEquiv :
    ∀ {m n : ℕ}, (Fin m → FreeGroup (Fin m)) → (Fin n → FreeGroup (Fin n)) → Prop
  | refl {n : ℕ} (P : Fin n → FreeGroup (Fin n)) : QACEquiv P P
  | of_relatorMul {n : ℕ} (i j : Fin n) (hne : i ≠ j) (P : Fin n → FreeGroup (Fin n)) :
      QACEquiv P (relatorMul i j P)
  | of_relatorInv {n : ℕ} (i : Fin n) (P : Fin n → FreeGroup (Fin n)) :
      QACEquiv P (relatorInv i P)
  | of_relatorConj {n : ℕ} (i g : Fin n) (pos : Bool) (P : Fin n → FreeGroup (Fin n)) :
      QACEquiv P (relatorConj i g pos P)
  | of_stabilize {n : ℕ} (P : Fin n → FreeGroup (Fin n)) : QACEquiv P (stabilizeRelators P)
  | of_nielsenSlide {n : ℕ} (a b : Fin n) (hab : a ≠ b) (m : ℤ)
      (P : Fin n → FreeGroup (Fin n)) : QACEquiv P (nielsenSlide a b hab m P)
  | of_generatorInvert {n : ℕ} (P : Fin n → FreeGroup (Fin n)) : QACEquiv P (generatorInvert P)
  | symm {m n : ℕ} {P : Fin m → FreeGroup (Fin m)} {Q : Fin n → FreeGroup (Fin n)} :
      QACEquiv P Q → QACEquiv Q P
  | trans {l m n : ℕ} {P : Fin l → FreeGroup (Fin l)} {Q : Fin m → FreeGroup (Fin m)}
      {R : Fin n → FreeGroup (Fin n)} : QACEquiv P Q → QACEquiv Q R → QACEquiv P R

/-- Andrews-Curtis moves, `(1, 2)` stabilization, Nielsen slides, and generator inversions preserve
the presented group up to isomorphism and preserve triviality (`Subsingleton`). -/
theorem andrewsCurtisMove_preserves_presentedGroup {m n : ℕ}
    {P : Fin m → FreeGroup (Fin m)} {Q : Fin n → FreeGroup (Fin n)} (h : QACEquiv P Q) :
    Nonempty (PresentedGroup (Set.range P) ≃* PresentedGroup (Set.range Q)) ∧
    (Subsingleton (PresentedGroup (Set.range P)) ↔
      Subsingleton (PresentedGroup (Set.range Q))) := by
  have heq : Nonempty (PresentedGroup (Set.range P) ≃* PresentedGroup (Set.range Q)) := by
    induction h with
    | refl _ => exact ⟨MulEquiv.refl _⟩
    | of_relatorMul _ _ hne P => exact ⟨relatorMulMulEquiv hne P⟩
    | of_relatorInv i P => exact ⟨relatorInvMulEquiv i P⟩
    | of_relatorConj i g pos P => exact ⟨relatorConjMulEquiv i g pos P⟩
    | of_stabilize P => exact ⟨(stabilizeRelatorsMulEquiv P).symm⟩
    | of_nielsenSlide a b hab m P =>
      exact ⟨mapRelatorsMulEquiv (TauCeti.FreeGroup.nielsenMul a b hab m) P⟩
    | of_generatorInvert P =>
      exact ⟨mapRelatorsMulEquiv TauCeti.FreeGroup.generatorInversion P⟩
    | symm _ ih => exact ih.elim fun e ↦ ⟨e.symm⟩
    | trans _ _ ih1 ih2 => exact ih1.elim fun e1 ↦ ih2.elim fun e2 ↦ ⟨e1.trans e2⟩
  exact heq.elim fun e ↦ ⟨⟨e⟩, e.toEquiv.subsingleton_congr⟩

/-- Exponent-sum homomorphism `FreeGroup (Fin n) →* Multiplicative (Fin n → ℤ)`. -/
def wordExponentHom (n : ℕ) : FreeGroup (Fin n) →* Multiplicative (Fin n → ℤ) :=
  FreeGroup.lift fun i : Fin n ↦ Multiplicative.ofAdd (Pi.single i (1 : ℤ))

/-- Abelianized exponent vector `wordExponent w : Fin n → ℤ` of a free-group word `w`. -/
def wordExponent {n : ℕ} (w : FreeGroup (Fin n)) : Fin n → ℤ :=
  Multiplicative.toAdd (wordExponentHom n w)

@[simp, grind =] theorem wordExponent_one {n : ℕ} :
    wordExponent (1 : FreeGroup (Fin n)) = 0 := by simp [wordExponent, wordExponentHom]

@[simp, grind =] theorem wordExponent_mul {n : ℕ} (u v : FreeGroup (Fin n)) :
    wordExponent (u * v) = wordExponent u + wordExponent v := by simp [wordExponent, map_mul]

@[simp, grind =] theorem wordExponent_inv {n : ℕ} (u : FreeGroup (Fin n)) :
    wordExponent u⁻¹ = -wordExponent u := by simp [wordExponent, map_inv]

@[simp, grind =] theorem wordExponent_of {n : ℕ} (i : Fin n) :
    wordExponent (FreeGroup.of i) = Pi.single i (1 : ℤ) := by simp [wordExponent, wordExponentHom]

theorem wordExponent_conj {n : ℕ} (u v : FreeGroup (Fin n)) :
    wordExponent (u * v * u⁻¹) = wordExponent v := by simp

theorem wordExponent_zpow {n : ℕ} (u : FreeGroup (Fin n)) (m : ℤ) :
    wordExponent (u ^ m) = m • wordExponent u := by simp [wordExponent, map_zpow]

private lemma wordExponent_nielsenMul {n : ℕ} (a b : Fin n) (hab : a ≠ b) (m : ℤ)
    (w : FreeGroup (Fin n)) :
    wordExponent (TauCeti.FreeGroup.nielsenMul a b hab m w) =
      Matrix.mulVec (TauCeti.transvectionUnit hab.symm m : Matrix (Fin n) (Fin n) ℤ)
        (wordExponent w) := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of k =>
    ext r; by_cases hka : k = a
    · subst hka; rw [TauCeti.FreeGroup.nielsenMul_of_left, wordExponent_mul, wordExponent_of,
        wordExponent_zpow, wordExponent_of, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simp only [Matrix.mulVec, dotProduct, Pi.single_apply, TauCeti.coe_transvectionUnit,
        Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      by_cases hrb : r = b <;> simp [hrb, hab.symm, Ne.symm]
    · rw [TauCeti.FreeGroup.nielsenMul_of_ne a b k hab m hka, wordExponent_of]
      simp [Matrix.mulVec, dotProduct, TauCeti.coe_transvectionUnit, Matrix.transvection,
        Matrix.one_apply, Pi.single_apply, Ne.symm hka]
  | inv_of k ih => rw [map_inv, wordExponent_inv, ih, wordExponent_inv, Matrix.mulVec_neg]
  | mul u v ihu ihv => rw [map_mul, wordExponent_mul, ihu, ihv, wordExponent_mul, Matrix.mulVec_add]

/-- The `n × n` integer boundary matrix of a balanced relator tuple. -/
def presentationBoundaryMatrix {n : ℕ} (P : Fin n → FreeGroup (Fin n)) :
    Matrix (Fin n) (Fin n) ℤ := fun j i ↦ wordExponent (P i) j

@[simp, grind =] theorem presentationBoundaryMatrix_apply {n : ℕ}
    (P : Fin n → FreeGroup (Fin n)) (j i : Fin n) :
    presentationBoundaryMatrix P j i = wordExponent (P i) j := by rw [presentationBoundaryMatrix]

/-- `relatorMul` acts on `presentationBoundaryMatrix` by a right transvection. -/
theorem presentationBoundaryMatrix_relatorMul {n : ℕ} (P : Fin n → FreeGroup (Fin n))
    {i j : Fin n} (hne : i ≠ j) :
    presentationBoundaryMatrix (relatorMul i j P) = presentationBoundaryMatrix P *
      (TauCeti.transvectionUnit hne.symm (1 : ℤ) : Matrix (Fin n) (Fin n) ℤ) := by
  ext r s; rw [presentationBoundaryMatrix_apply, Matrix.mul_apply]
  simp only [TauCeti.coe_transvectionUnit, Matrix.transvection, Matrix.add_apply, Matrix.one_apply,
    Matrix.single_apply, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hsi : s = i <;> simp [hsi, Ne.symm]

/-- `nielsenSlide` acts on `presentationBoundaryMatrix` by a left transvection. -/
theorem presentationBoundaryMatrix_nielsenSlide {n : ℕ} (P : Fin n → FreeGroup (Fin n))
    (a b : Fin n) (hab : a ≠ b) (m : ℤ) :
    presentationBoundaryMatrix (nielsenSlide a b hab m P) =
      (TauCeti.transvectionUnit hab.symm m : Matrix (Fin n) (Fin n) ℤ) *
        presentationBoundaryMatrix P := by
  ext r s; rw [presentationBoundaryMatrix_apply, nielsenSlide, mapRelators_apply,
    wordExponent_nielsenMul, Matrix.mul_apply]; rfl

/-- `relatorConj` leaves `presentationBoundaryMatrix` invariant. -/
theorem presentationBoundaryMatrix_relatorConj {n : ℕ} (P : Fin n → FreeGroup (Fin n))
    (i g : Fin n) (pos : Bool) :
    presentationBoundaryMatrix (relatorConj i g pos P) = presentationBoundaryMatrix P := by
  ext r s; by_cases hsi : s = i <;> simp [presentationBoundaryMatrix, hsi]

/-- Graded modules `ℤ^n → ℤ^n → ℤ` of the abelianized `(1, 2)`-handle chain complex. -/
def presentationChainComplexObj (n : ℕ) : ℕ → ModuleCat.{0} ℤ
  | 0 => ModuleCat.of ℤ ℤ | 1 => ModuleCat.of ℤ (Fin n → ℤ)
  | 2 => ModuleCat.of ℤ (Fin n → ℤ) | _ => ModuleCat.of ℤ PUnit

private def presentationChainComplexDiff {n : ℕ} (P : Fin n → FreeGroup (Fin n)) :
    ∀ k : ℕ, presentationChainComplexObj n (k + 1) ⟶ presentationChainComplexObj n k
  | 1 => ModuleCat.ofHom (Matrix.mulVecLin (presentationBoundaryMatrix P)) | _ => 0

private lemma presentationChainComplexDiff_comp_zero {n : ℕ} (P : Fin n → FreeGroup (Fin n))
    (k : ℕ) : presentationChainComplexDiff P (k + 1) ≫ presentationChainComplexDiff P k = 0 := by
  cases k with | zero => exact comp_zero | succ m => cases m <;> exact zero_comp

/-- The abelianized `(1, 2)`-handle chain complex `0 → ℤ^n → ℤ^n → ℤ → 0`. -/
def presentationChainComplex {n : ℕ} (P : Fin n → FreeGroup (Fin n)) :
    ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  ChainComplex.of (presentationChainComplexObj n)
    (presentationChainComplexDiff P) (presentationChainComplexDiff_comp_zero P)

private lemma presentationChainComplex_d_one_zero {n : ℕ} (P : Fin n → FreeGroup (Fin n)) :
    (presentationChainComplex P).d 1 0 = 0 :=
  by change ChainComplex.of.d _ _ (0 + 1) 0 = 0; rw [ChainComplex.of_d]; rfl

private lemma presentationChainComplex_d_two_one {n : ℕ} (P : Fin n → FreeGroup (Fin n))
    (y : (presentationChainComplex P).X 2) : ((presentationChainComplex P).d 2 1).hom y =
      Matrix.mulVec (presentationBoundaryMatrix P) y := by
  change (ChainComplex.of.d (presentationChainComplexObj n)
    (presentationChainComplexDiff P) (1 + 1) 1).hom y = _; rw [ChainComplex.of_d]; rfl

private lemma presentationChainComplex_d_add_three {n : ℕ} (P : Fin n → FreeGroup (Fin n))
    (r : ℕ) : (presentationChainComplex P).d (r + 3) (r + 2) = 0 :=
  by change ChainComplex.of.d _ _ ((r + 2) + 1) (r + 2) = 0; rw [ChainComplex.of_d]; rfl

/-- `H_1(presentationChainComplex P)` is canonically isomorphic to
`Abelianization (PresentedGroup (Set.range P))`. -/
noncomputable def presentationChainComplexHomologyOneEquiv {n : ℕ}
    (P : Fin n → FreeGroup (Fin n)) :
    Group.Abelianization (PresentedGroup (Set.range P)) ≃*
      Multiplicative ((presentationChainComplex P).homology 1) := by
  have hd10 := presentationChainComplex_d_one_zero P
  let π : (Fin n → ℤ) →ₗ[ℤ] (presentationChainComplex P).homology 1 :=
    (presentationChainComplex P).moduleCatHomologyClass (ChainComplex.next_nat_succ 0)
      (LinearMap.id : (Fin n → ℤ) →ₗ[ℤ] (presentationChainComplex P).X 1) (fun _ ↦ by simp [hd10])
  have hπ_surj : Function.Surjective π :=
    (presentationChainComplex P).moduleCatHomologyClass_surjective (ChainComplex.next_nat_succ 0)
      _ _ (fun x _ ↦ ⟨x, rfl⟩)
  have hπ_zero : ∀ v : Fin n → ℤ, π v = 0 ↔ ∃ y : Fin n → ℤ,
      Matrix.mulVec (presentationBoundaryMatrix P) y = v := fun v ↦ by
    have h0 := (presentationChainComplex P).moduleCatHomologyClass_eq_zero_iff
      (ChainComplex.next_nat_succ 0) (LinearMap.id : _ →ₗ[ℤ] (presentationChainComplex P).X 1)
      (fun _ ↦ by simp [hd10]) (ChainComplex.prev ℕ 1) v
    simp only [Nat.reduceAdd, presentationChainComplex_d_two_one] at h0; exact h0
  have hlift_π : ∀ w : FreeGroup (Fin n),
      FreeGroup.lift (fun i ↦ Multiplicative.ofAdd (π (Pi.single i 1))) w =
        Multiplicative.ofAdd (π (wordExponent w)) := fun w ↦ by
    induction w using FreeGroup.induction_on with
    | one => simp | of _ => simp
    | inv_of _ ih => rw [map_inv, ih, wordExponent_inv, map_neg, ofAdd_neg]
    | mul _ _ ihu ihv => rw [map_mul, ihu, ihv, wordExponent_mul, map_add, ofAdd_add]
  let fwd : Group.Abelianization (PresentedGroup (Set.range P)) →*
      Multiplicative ((presentationChainComplex P).homology 1) :=
    Group.Abelianization.lift <| PresentedGroup.toGroup
      (f := fun i ↦ Multiplicative.ofAdd (π (Pi.single i 1))) <| by
        rintro _ ⟨i, rfl⟩; rw [hlift_π, (hπ_zero _).mpr ⟨Pi.single i 1,
          by ext r; simp [Matrix.mulVec, dotProduct, Pi.single_apply]⟩, ofAdd_zero]
  let ψ₀ : (Fin n → ℤ) →ₗ[ℤ] Additive (Group.Abelianization (PresentedGroup (Set.range P))) :=
    { toFun := fun v ↦ ∑ i : Fin n,
        v i • Additive.ofMul (Group.Abelianization.of (PresentedGroup.of i))
      map_add' := fun _ _ ↦ by simp [add_zsmul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [mul_zsmul, Finset.smul_sum] }
  have hψ₀_word : ∀ w : FreeGroup (Fin n), ψ₀ (wordExponent w) =
      Additive.ofMul (Group.Abelianization.of (PresentedGroup.mk (Set.range P) w)) := fun w ↦ by
    induction w using FreeGroup.induction_on with
    | one => simp | of i => simp [ψ₀, wordExponent_of, Pi.single_apply]; rfl
    | inv_of _ ih => rw [wordExponent_inv, map_neg, ih, map_inv, map_inv, ofMul_inv]
    | mul _ _ ihu ihv => rw [wordExponent_mul, map_add, ihu, ihv, map_mul, map_mul, ofMul_mul]
  have hker : LinearMap.ker π ≤ LinearMap.ker ψ₀ := by
    intro v hv; rw [LinearMap.mem_ker] at hv ⊢; rcases (hπ_zero v).mp hv with ⟨y, hy⟩
    rw [show v = ∑ i, y i • wordExponent (P i) from by
      rw [← hy]; ext r; simp [Matrix.mulVec, dotProduct, mul_comm], map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_; rw [map_zsmul, hψ₀_word]
    simp [PresentedGroup.mk_eq_one_iff.mpr
      (Subgroup.subset_normalClosure (s := Set.range P) ⟨i, rfl⟩)]
  let ψ_lin : (presentationChainComplex P).homology 1 →ₗ[ℤ]
      Additive (Group.Abelianization (PresentedGroup (Set.range P))) :=
    (Submodule.liftQ _ ψ₀ hker).comp
      (LinearMap.quotKerEquivOfSurjective π hπ_surj).symm.toLinearMap
  have hψ_π : ∀ v : Fin n → ℤ, ψ_lin (π v) = ψ₀ v := fun v ↦ by
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe,
      (LinearMap.quotKerEquivOfSurjective π hπ_surj).injective (by simp :
        (LinearMap.quotKerEquivOfSurjective π hπ_surj) ((LinearMap.quotKerEquivOfSurjective π
          hπ_surj).symm (π v)) = LinearMap.quotKerEquivOfSurjective π hπ_surj
          (Submodule.Quotient.mk v)), Submodule.liftQ_apply]
  let bwd : Multiplicative ((presentationChainComplex P).homology 1) →*
      Group.Abelianization (PresentedGroup (Set.range P)) :=
    ⟨⟨fun x ↦ Additive.toMul (ψ_lin (Multiplicative.toAdd x)), by simp⟩,
      fun _ _ ↦ by simp [map_add]⟩
  refine ⟨⟨fwd, bwd, fun x ↦ ?_, fun x ↦ ?_⟩, fwd.map_mul⟩
  · have hid : bwd.comp fwd = MonoidHom.id _ := Group.Abelianization.hom_ext _ _
      (PresentedGroup.ext fun i ↦ by simp [fwd, bwd, hψ_π, ψ₀, Pi.single_apply])
    exact DFunLike.congr_fun hid x
  · rcases hπ_surj (Multiplicative.toAdd x) with ⟨v, hv⟩
    rw [show x = Multiplicative.ofAdd (π v) by rw [hv]; rfl]
    change fwd (Additive.toMul (ψ_lin (π v))) = Multiplicative.ofAdd (π v); rw [hψ_π]
    rw [show Additive.toMul (ψ₀ v) = ∏ i : Fin n,
        (Group.Abelianization.of (PresentedGroup.of (rels := Set.range P) i)) ^ v i by
      simp [ψ₀, toMul_sum, toMul_zsmul], map_prod,
      show (∏ i : Fin n, fwd ((Group.Abelianization.of (PresentedGroup.of i)) ^ v i)) =
        Multiplicative.ofAdd (π (∑ i : Fin n, v i • Pi.single i (1 : ℤ))) from by
        rw [map_sum, ofAdd_sum]; refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [map_zpow, map_zsmul, ofAdd_zsmul]; simp [fwd],
      ← show v = ∑ i : Fin n, v i • Pi.single i (1 : ℤ) by ext r; simp [Pi.single_apply]]

private lemma wordExponent_map_castSucc {n : ℕ} (w : FreeGroup (Fin n)) :
    wordExponent (FreeGroup.map Fin.castSucc w) = Fin.lastCases 0 (wordExponent w) := by
  induction w using FreeGroup.induction_on with
  | one => ext i; refine Fin.lastCases ?_ ?_ i <;> simp
  | of _ => ext i; refine Fin.lastCases ?_ ?_ i <;>
      simp [Pi.single_apply, Fin.castSucc_inj, Fin.castSucc_ne_last, Ne.symm]
  | inv_of _ => ext i; refine Fin.lastCases ?_ ?_ i <;> simp [map_inv, Pi.single_apply,
      Fin.castSucc_inj, Fin.castSucc_ne_last, Ne.symm]
  | mul _ _ ih1 ih2 => ext i; refine Fin.lastCases ?_ ?_ i <;> simp [ih1, ih2]

/-- Stabilizing a balanced relator tuple shifts `presentationChainComplex` by an elementary
`(1, 2)` Cerf birth-death complex with fiber `ℤ`. -/
noncomputable def presentationChainComplexStabilizeIso {n : ℕ} (P : Fin n → FreeGroup (Fin n)) :
    presentationChainComplex (stabilizeRelators P) ≅
      presentationChainComplex P ⊞
        elementaryBirthDeathComplex (R := ℤ) 1 (Iso.refl (ModuleCat.of ℤ ℤ)) := by
  let E := elementaryBirthDeathComplex (R := ℤ) 1 (Iso.refl (ModuleCat.of ℤ ℤ))
  have hE0 : E.X 0 = 0 := by rw [elementaryBirthDeathComplex_X]; simp
  have hE1 : E.X 1 = ModuleCat.of ℤ ℤ := by rw [elementaryBirthDeathComplex_X]; rfl
  have hE2 : E.X 2 = ModuleCat.of ℤ ℤ := by rw [elementaryBirthDeathComplex_X]; rfl
  let fstProj : ModuleCat.of ℤ (Fin (n + 1) → ℤ) ⟶ ModuleCat.of ℤ (Fin n → ℤ) := ModuleCat.ofHom
    { toFun := fun v i ↦ v (Fin.castSucc i), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let sndProj : ModuleCat.of ℤ (Fin (n + 1) → ℤ) ⟶ ModuleCat.of ℤ ℤ := ModuleCat.ofHom
    { toFun := fun v ↦ v (Fin.last n), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let splitBiprod :
      ModuleCat.of ℤ (Fin (n + 1) → ℤ) ≅ ModuleCat.of ℤ (Fin n → ℤ) ⊞ ModuleCat.of ℤ ℤ :=
    { hom := biprod.lift fstProj sndProj
      inv := biprod.desc
        (ModuleCat.ofHom ⟨⟨Fin.lastCases 0,
          fun _ _ ↦ by ext j; refine Fin.lastCases ?_ ?_ j <;> simp⟩,
          fun _ _ ↦ by ext j; refine Fin.lastCases ?_ ?_ j <;> simp⟩)
        (ModuleCat.ofHom ⟨⟨fun z ↦ Fin.lastCases z (fun _ ↦ 0),
          fun _ _ ↦ by ext j; refine Fin.lastCases ?_ ?_ j <;> simp⟩,
          fun _ _ ↦ by ext j; refine Fin.lastCases ?_ ?_ j <;> simp⟩)
      hom_inv_id := by ext v j; refine Fin.lastCases ?_ ?_ j <;> simp [fstProj, sndProj]
      inv_hom_id := by
        apply biprod.hom_ext' <;> apply biprod.hom_ext <;> ext <;> simp [fstProj, sndProj]; rfl }
  let zeroRightIso (X : ModuleCat ℤ) (k : ℕ) (h0 : E.X k = 0) : X ≅ X ⊞ E.X k :=
    { hom := biprod.inl, inv := biprod.fst, hom_inv_id := biprod.inl_fst
      inv_hom_id := by
        have ht := biprod.total (X := X) (Y := E.X k)
        rwa [Limits.IsZero.eq_of_tgt (h0 ▸ Limits.isZero_zero _) (biprod.snd : X ⊞ E.X k ⟶ _) 0,
          zero_comp, add_zero] at ht }
  let splitAt (k : ℕ) (h1 : (presentationChainComplex (stabilizeRelators P)).X k =
      ModuleCat.of ℤ (Fin (n + 1) → ℤ)) (h2 : ModuleCat.of ℤ (Fin n → ℤ) =
      (presentationChainComplex P).X k) (hE : E.X k = ModuleCat.of ℤ ℤ) :
      (presentationChainComplex (stabilizeRelators P)).X k ≅ (presentationChainComplex P ⊞ E).X k :=
    ((eqToIso h1 ≪≫ splitBiprod) ≪≫ biprod.mapIso (eqToIso h2) (eqToIso hE).symm) ≪≫
      (HomologicalComplex.biprodXIso _ E k).symm
  let compIso : ∀ k : ℕ,
      (presentationChainComplex (stabilizeRelators P)).X k ≅ (presentationChainComplex P ⊞ E).X k
    | 0 => zeroRightIso ((presentationChainComplex P).X 0) 0 hE0 ≪≫
        (HomologicalComplex.biprodXIso _ E 0).symm
    | 1 => splitAt 1 rfl rfl hE1 | 2 => splitAt 2 rfl rfl hE2
    | m + 3 => zeroRightIso ((presentationChainComplex P).X (m + 3)) (m + 3) (by
        rw [elementaryBirthDeathComplex_X]; simp) ≪≫ (HomologicalComplex.biprodXIso _ E _).symm
  have hd0 (k : ℕ) (h1 : (presentationChainComplex (stabilizeRelators P)).d (k + 1) k = 0)
      (h2 : (presentationChainComplex P).d (k + 1) k = 0) (h3 : E.d (k + 1) k = 0) :
      (compIso (k + 1)).hom ≫ (presentationChainComplex P ⊞ E).d (k + 1) k =
        (presentationChainComplex (stabilizeRelators P)).d (k + 1) k ≫ (compIso k).hom := by
    have h4 : (presentationChainComplex P ⊞ E).d (k + 1) k = 0 := by
      apply HomologicalComplex.biprodX_ext_from <;> simp [h2, h3]
    rw [h1, h4, zero_comp, comp_zero]
  have hproj (k : ℕ) (h1 : (presentationChainComplex (stabilizeRelators P)).X k =
      ModuleCat.of ℤ (Fin (n + 1) → ℤ)) (h2 : ModuleCat.of ℤ (Fin n → ℤ) =
      (presentationChainComplex P).X k) (hE : E.X k = ModuleCat.of ℤ ℤ) :
      ((splitAt k h1 h2 hE).hom ≫ (biprod.fst : presentationChainComplex P ⊞ E ⟶ _).f k =
        (eqToIso h1).hom ≫ fstProj ≫ (eqToIso h2).hom) ∧
      ((splitAt k h1 h2 hE).hom ≫ (biprod.snd : presentationChainComplex P ⊞ E ⟶ _).f k =
        (eqToIso h1).hom ≫ sndProj ≫ eqToHom hE.symm) := by
    refine ⟨?_, ?_⟩ <;> [rw [← HomologicalComplex.biprodXIso_hom_fst];
        rw [← HomologicalComplex.biprodXIso_hom_snd]] <;>
      simp only [splitAt, splitBiprod, Iso.trans_hom, Iso.symm_hom, biprod.mapIso_hom,
        Category.assoc, Iso.inv_hom_id_assoc, biprod.map_fst, biprod.lift_fst_assoc,
        biprod.map_snd, biprod.lift_snd_assoc, eqToIso.inv]
  refine HomologicalComplex.Hom.isoOfComponents compIso ?_
  intro i j hij; change j + 1 = i at hij; subst hij; rcases j with _ | _ | r
  · exact hd0 0 (presentationChainComplex_d_one_zero (stabilizeRelators P))
      (presentationChainComplex_d_one_zero P) (elementaryBirthDeathComplex_d_of_ne 1 _ (by omega))
  · change (compIso 2).hom ≫ (presentationChainComplex P ⊞ E).d 2 1 =
      (presentationChainComplex (stabilizeRelators P)).d 2 1 ≫ (compIso 1).hom
    apply HomologicalComplex.biprodX_ext_to
    · rw [Category.assoc, ← (biprod.fst : presentationChainComplex P ⊞ E ⟶ _).comm 2 1,
        ← Category.assoc, show (compIso 2).hom ≫ _ = _ from (hproj 2 rfl rfl hE2).1,
        Category.assoc _ (compIso 1).hom,
        show (compIso 1).hom ≫ _ = _ from (hproj 1 rfl rfl hE1).1]
      ext v; funext r; change ((presentationChainComplex P).d 2 1).hom
        (fun i ↦ (v : Fin (n + 1) → ℤ) (Fin.castSucc i)) r =
        ((presentationChainComplex (stabilizeRelators P)).d 2 1).hom v (Fin.castSucc r)
      erw [presentationChainComplex_d_two_one, presentationChainComplex_d_two_one]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, presentationBoundaryMatrix_apply,
        stabilizeRelators_castSucc, stabilizeRelators_last, wordExponent_of, Pi.single_apply,
        Fin.castSucc_ne_last, ↓reduceIte, zero_mul, add_zero, wordExponent_map_castSucc,
        Fin.lastCases_castSucc]
    · rw [Category.assoc, ← (biprod.snd : presentationChainComplex P ⊞ E ⟶ _).comm 2 1,
        ← Category.assoc, show (compIso 2).hom ≫ _ = _ from (hproj 2 rfl rfl hE2).2,
        Category.assoc _ (compIso 1).hom,
        show (compIso 1).hom ≫ _ = _ from (hproj 1 rfl rfl hE1).2, Category.assoc,
        Category.assoc, show eqToHom hE2.symm ≫ E.d 2 1 = eqToHom hE1.symm by
        simp [E, elementaryBirthDeathComplex_d_self]]
      ext v; change (eqToHom hE1.symm).hom ((v : Fin (n + 1) → ℤ) (Fin.last n)) =
        (eqToHom hE1.symm).hom
          (((presentationChainComplex (stabilizeRelators P)).d 2 1).hom v (Fin.last n))
      congr 1; erw [presentationChainComplex_d_two_one]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, presentationBoundaryMatrix_apply,
        stabilizeRelators_castSucc, stabilizeRelators_last, wordExponent_of, Pi.single_apply,
        wordExponent_map_castSucc, Fin.lastCases_last, zero_mul, Finset.sum_const_zero, zero_add,
        ↓reduceIte, one_mul]
  · exact hd0 (r + 2) (presentationChainComplex_d_add_three (stabilizeRelators P) r)
      (presentationChainComplex_d_add_three P r) (elementaryBirthDeathComplex_d_of_ne 1 _
      (by omega))

end AndrewsCurtis

/-! ## Section 4: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma coupledBirthDeath_nonzero_crossTerms_witness {R : Type u} [Ring R] [Nontrivial R] :
    ∃ (D : ChainComplex (ModuleCat.{u} R) ℕ) (M : ModuleCat.{u} R) (u : M ≅ M)
      (γ : D.X 1 ⟶ M) (δ : M ⟶ D.X 0), γ ≠ 0 ∧ δ ≠ 0 ∧ D.d 1 0 + γ ≫ u.inv ≫ δ ≠ D.d 1 0 ∧
      Nonempty (HomotopyEquiv (coupledBirthDeathComplex D 0 u γ δ) D) := by
  let D := ChainComplex.of (fun _ : ℕ ↦ ModuleCat.of R R) (fun _ ↦ 0) (fun _ ↦ by simp)
  let M : ModuleCat.{u} R := ModuleCat.of R R
  have h10 : (𝟙 M : M ⟶ M) ≠ 0 := fun h ↦ by simpa using congrArg (fun f : M ⟶ M ↦ f.hom 1) h
  exact ⟨D, M, Iso.refl M, 𝟙 M, 𝟙 M, h10, h10, fun h ↦ h10 (by simpa using h),
    ⟨coupledBirthDeathHomotopyEquiv D 0 (Iso.refl M) (𝟙 M) (𝟙 M)⟩⟩

/-- Non-vacuity witness over `ℤ`: coupled `(0, 1)` birth-death cancellation with nonzero
cross-terms strictly perturbs `d_1` while admitting an explicit chain homotopy equivalence. -/
theorem coupledBirthDeath_nonzero_crossTerms_witness_int :
    ∃ (D : ChainComplex (ModuleCat.{0} ℤ) ℕ) (M : ModuleCat.{0} ℤ) (u : M ≅ M) (γ : D.X 1 ⟶ M)
      (δ : M ⟶ D.X 0), γ ≠ 0 ∧ δ ≠ 0 ∧ D.d 1 0 + γ ≫ u.inv ≫ δ ≠ D.d 1 0 ∧
      Nonempty (HomotopyEquiv (coupledBirthDeathComplex D 0 u γ δ) D) :=
  coupledBirthDeath_nonzero_crossTerms_witness

/-- Non-vacuity witness over `ℚ`: coupled `(0, 1)` birth-death cancellation with nonzero
cross-terms strictly perturbs `d_1` while admitting an explicit chain homotopy equivalence. -/
theorem coupledBirthDeath_nonzero_crossTerms_witness_rat :
    ∃ (D : ChainComplex (ModuleCat.{0} ℚ) ℕ) (M : ModuleCat.{0} ℚ) (u : M ≅ M) (γ : D.X 1 ⟶ M)
      (δ : M ⟶ D.X 0), γ ≠ 0 ∧ δ ≠ 0 ∧ D.d 1 0 + γ ≫ u.inv ≫ δ ≠ D.d 1 0 ∧
      Nonempty (HomotopyEquiv (coupledBirthDeathComplex D 0 u γ δ) D) :=
  coupledBirthDeath_nonzero_crossTerms_witness

/-- Sharpness witness over `ℚ`: a nontrivial handleslide transvection preserves Reidemeister
torsion `τ = 1`, whereas scaling a single basis vector by `2 : ℚˣ` alters `τ` to `2⁻¹ ∉ {1, -1}`. -/
private theorem twoHandleSlide_vs_scaling_sharpness_witness :
    let C := elementaryBirthDeathComplexInt ℚ 0 2 1
    let b := elementaryBirthDeathBasisInt ℚ 0 2 1
    let i0 : Fin (birthDeathRankInt 0 2 1) := ⟨0, by simp [birthDeathRankInt]⟩
    let i1 : Fin (birthDeathRankInt 0 2 1) := ⟨1, by simp [birthDeathRankInt]⟩
    let hne : i0 ≠ i1 := fun h ↦ absurd (congrArg Fin.val h) (by decide)
    let w : ∀ r : ℤ, Fin (birthDeathRankInt 0 2 r) → ℚˣ := fun r l ↦
      if r = 1 ∧ l.val = 0 then Units.mk0 (2 : ℚ) (by norm_num) else 1
    C.reidemeisterTorsion b = 1 ∧
    C.reidemeisterTorsion (transvectionBasisFamily b 1 hne (3 : ℚ)) = 1 ∧
    C.reidemeisterTorsion (fun r ↦ (b r).unitsSMul (w r)) = (2 : ℚ)⁻¹ ∧
    C.reidemeisterTorsion (fun r ↦ (b r).unitsSMul (w r)) ≠ 1 ∧
    C.reidemeisterTorsion (fun r ↦ (b r).unitsSMul (w r)) ≠ -1 := by
  intro C b i0 i1 hne w
  have hτ : C.reidemeisterTorsion b = 1 := by
    simp [C, b, reidemeisterTorsion_elementaryBirthDeathComplexInt]
  have hscale : C.reidemeisterTorsion (fun r ↦ (b r).unitsSMul (w r)) = (2 : ℚ)⁻¹ := by
    rw [HomologicalComplex.reidemeisterTorsion_unitsSMul, hτ, one_mul,
      finprod_eq_single _ (1 : ℤ) (fun r hr ↦ by simp [w, hr]),
      show (∏ l : Fin (birthDeathRankInt 0 2 1), (w 1 l : ℚ)) = 2 by
        change (∏ l : Fin 2, if (1 : ℤ) = 1 ∧ l.val = 0 then (2 : ℚ) else 1) = 2
        rw [Fin.prod_univ_two]; norm_num]; norm_num
  refine ⟨hτ, by rw [twoHandleSlide_reidemeisterTorsion_eq, hτ], hscale,
    by rw [hscale]; norm_num, by rw [hscale]; norm_num⟩

/-- Non-vacuity and faithfulness witness for rank-2 presentations under `relatorMul`,
`nielsenSlide`, and `stabilizeRelators`. -/
private theorem rankTwo_qac_witness :
    let P : Fin 2 → FreeGroup (Fin 2) :=
      ![FreeGroup.of (0 : Fin 2) ^ (2 : ℕ), FreeGroup.of (1 : Fin 2) ^ (3 : ℕ)]
    let P₁ := relatorMul (0 : Fin 2) 1 P
    let P₂ := nielsenSlide (0 : Fin 2) 1 (by decide) 1 P₁
    let P₃ := stabilizeRelators P₂
    QACEquiv P P₃ ∧ Nonempty (PresentedGroup (Set.range P) ≃* PresentedGroup (Set.range P₃)) ∧
    Nontrivial (PresentedGroup (Set.range P)) ∧ Nontrivial (PresentedGroup (Set.range P₃)) ∧
    ¬ QACEquiv P (trivialRelators 2) ∧
    presentationBoundaryMatrix P₁ = presentationBoundaryMatrix P *
      (TauCeti.transvectionUnit (by decide : (1 : Fin 2) ≠ 0) (1 : ℤ) :
        Matrix (Fin 2) (Fin 2) ℤ) ∧
    presentationBoundaryMatrix P₂ = (TauCeti.transvectionUnit (by decide : (1 : Fin 2) ≠ 0)
      (1 : ℤ) : Matrix (Fin 2) (Fin 2) ℤ) * presentationBoundaryMatrix P₁ := by
  intro P P₁ P₂ P₃
  have hqac : QACEquiv P P₃ := (QACEquiv.of_relatorMul 0 1 (by decide) P).trans
    ((QACEquiv.of_nielsenSlide 0 1 (by decide) 1 P₁).trans (QACEquiv.of_stabilize P₂))
  have hpres := andrewsCurtisMove_preserves_presentedGroup hqac
  have hntP : Nontrivial (PresentedGroup (Set.range P)) := by
    let φ : PresentedGroup (Set.range P) →* Multiplicative (ZMod 2) := PresentedGroup.toGroup
      (f := fun i : Fin 2 ↦ if i = 0 then Multiplicative.ofAdd (1 : ZMod 2) else 1) <| by
        rintro _ ⟨i, rfl⟩; fin_cases i
        · change (FreeGroup.lift _) (P 0) = 1; simp only [P, Matrix.cons_val_zero, map_pow,
            FreeGroup.lift_apply_of, ↓reduceIte]; rw [← ofAdd_nsmul]; decide
        · change (FreeGroup.lift _) (P 1) = 1; simp [P, map_pow]
    exact ⟨PresentedGroup.of (0 : Fin 2), 1, fun h ↦ (one_ne_zero : (1 : ZMod 2) ≠ 0)
      (Multiplicative.ofAdd.injective (by simpa [φ] using congrArg φ h))⟩
  exact ⟨hqac, hpres.1, hntP,
    (by rcases hpres.1 with ⟨e⟩; rcases hntP with ⟨x, y, hxy⟩
        exact ⟨e x, e y, e.injective.ne hxy⟩),
    fun ht ↦ not_subsingleton_iff_nontrivial.mpr hntP
      ((andrewsCurtisMove_preserves_presentedGroup ht).2.mpr
        (subsingleton_presentedGroup_trivialRelators 2)),
    presentationBoundaryMatrix_relatorMul P (by decide),
    presentationBoundaryMatrix_nielsenSlide P₁ 0 1 (by decide) 1⟩

end Witnesses

end PaperLib.LowDimTopology.WuCerfSeifertPlumb
