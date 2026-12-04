/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Topology.Homotopy.HSpaces
public import Mathlib.Topology.Homotopy.HomotopyGroup
public import TauCeti.AlgebraicTopology.Homotopy.Whitehead

import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.GroupTheory.Abelianization.Defs
import PaperLib.Algebra.KTheory.QuillenFiniteField.HSpaceMonodromy
import PaperLib.Algebra.KTheory.QuillenFiniteField.ModPrimeDuality
import PaperLib.AlgebraicTopology.Homotopy.HomologyWhitehead
import TauCeti.AlgebraicTopology.ClassifyingSpace.Cellular
import TauCeti.AlgebraicTopology.ClassifyingSpace.Comparison
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Naturality
import TauCeti.AlgebraicTopology.Homotopy.KillHomotopyGroups
import TauCeti.AlgebraicTopology.Singular.Additivity
import TauCeti.AlgebraicTopology.Singular.Fibration.CellFiber
import TauCeti.AlgebraicTopology.Singular.Fibration.SerreLocalSystem
import TauCeti.AlgebraicTopology.Singular.Fibration.Skeleton
import TauCeti.AlgebraicTopology.Singular.Homotopy.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.Singular.Relative
import TauCeti.AlgebraicTopology.Singular.Triple
import TauCeti.Topology.Homotopy.HurewiczFibration.Basic
import TauCeti.Topology.Homotopy.HurewiczFibration.MappingPath
import TauCeti.Topology.Homotopy.HurewiczFibration.Transport
import TauCeti.Topology.Homotopy.MappingPath.Basic
import TauCeti.Topology.Homotopy.MappingPath.LiftingFunction
import TauCeti.Topology.Homotopy.SerreFibration.WeakHomotopyEquivalence

/-!
# H-Space Homological Whitehead Theorem via Trivial-Monodromy Skeletal Comparison

Proves the non-simply-connected **H-Space Homological Whitehead Theorem** for connected H-spaces of
CW type: if $f : X \to Y$ induces isomorphisms on integral singular homology $H_n(-; \mathbb{Z})$
for all $n \in \mathbb{N}$, then $f$ is a weak homotopy equivalence
(`isWeakHomotopyEquivalence_of_isIso_singularHomology_of_hSpace`), induces isomorphisms on all
homotopy groups $\pi_m(X, x_0) \simeq^* \pi_m(Y, f(x_0))$ for $m \ge 1$
(`homotopyGroupMulEquivOfHSpaceIntegralHomologyEquiv`), and upgrades to a homotopy equivalence
$X \simeq_h Y$ with forward map $f$ (`homotopyEquivOfHSpaceIntegralHomologyEquiv`).

## References

* D. Quillen, *On the cohomology and $K$-theory of the general linear groups over a finite field*,
  Ann. of Math. (2) **96** (1972), 552–586, Lemma 9 and §9.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, §4.1–4.3.
* G. W. Whitehead, *Elements of Homotopy Theory*, GTM 61, Springer, 1978, Chapters IV and VI.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Limits Metric Set Topology TauCeti
open PaperLib.Algebra.KTheory.QuillenFiniteField.ModPrimeDuality
open PaperLib.Algebra.KTheory.QuillenFiniteField.HSpaceMonodromy
open scoped BigOperators ContinuousMap HSpaces Topology Topology.Homotopy unitInterval

namespace PaperLib.Algebra.KTheory.QuillenFiniteField.HSpaceWhitehead

/-! ### 4. Trivial-Monodromy Skeletal Comparison and H-Space Homological Whitehead Theorem -/

section SkeletalComparison

private lemma five_lemma_isIso {A₁ A₂ A₃ A₄ A₅ B₁ B₂ B₃ B₄ B₅ : ModuleCat.{0} ℤ}
    (a₁ : A₁ ⟶ A₂) (a₂ : A₂ ⟶ A₃) (a₃ : A₃ ⟶ A₄) (a₄ : A₄ ⟶ A₅)
    (b₁ : B₁ ⟶ B₂) (b₂ : B₂ ⟶ B₃) (b₃ : B₃ ⟶ B₄) (b₄ : B₄ ⟶ B₅)
    (f₁ : A₁ ⟶ B₁) (f₂ : A₂ ⟶ B₂) (f₃ : A₃ ⟶ B₃) (f₄ : A₄ ⟶ B₄) (f₅ : A₅ ⟶ B₅)
    (h12 : a₁ ≫ f₂ = f₁ ≫ b₁) (h23 : a₂ ≫ f₃ = f₂ ≫ b₂)
    (h34 : a₃ ≫ f₄ = f₃ ≫ b₃) (h45 : a₄ ≫ f₅ = f₄ ≫ b₄)
    (ha12 : a₁ ≫ a₂ = 0) (ha23 : a₂ ≫ a₃ = 0) (ha34 : a₃ ≫ a₄ = 0)
    (hb12 : b₁ ≫ b₂ = 0) (hb23 : b₂ ≫ b₃ = 0) (hb34 : b₃ ≫ b₄ = 0)
    (exa3 : (ShortComplex.mk a₂ a₃ ha23).Exact)
    (exa4 : (ShortComplex.mk a₃ a₄ ha34).Exact)
    (exb2 : (ShortComplex.mk b₁ b₂ hb12).Exact)
    (exb3 : (ShortComplex.mk b₂ b₃ hb23).Exact)
    (hf1 : Epi f₁) (hf2 : IsIso f₂) (hf4 : IsIso f₄) (hf5 : Mono f₅) :
    IsIso f₃ := by
  have h1s := (ModuleCat.epi_iff_surjective f₁).mp hf1
  have h2b := (ConcreteCategory.isIso_iff_bijective f₂).mp hf2
  have h4b := (ConcreteCategory.isIso_iff_bijective f₄).mp hf4
  have h5i := (ModuleCat.mono_iff_injective f₅).mp hf5
  have exa3' := (ShortComplex.moduleCat_exact_iff _).mp exa3
  have exa4' := (ShortComplex.moduleCat_exact_iff _).mp exa4
  have exb2' := (ShortComplex.moduleCat_exact_iff _).mp exb2
  have exb3' := (ShortComplex.moduleCat_exact_iff _).mp exb3
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨?_, ?_⟩
  · intro x₁ x₂ hx
    suffices h0 : ∀ x : A₃, f₃ x = 0 → x = 0 by
      have hd : f₃ (x₁ - x₂) = 0 := by
        rw [map_sub, hx, sub_self]
      exact sub_eq_zero.mp (h0 (x₁ - x₂) hd)
    intro x hx0
    have h4x : f₄ (a₃ x) = 0 := by
      rw [← ConcreteCategory.comp_apply, h34, ConcreteCategory.comp_apply, hx0, map_zero]
    have ha3x : a₃ x = 0 := h4b.1 (h4x.trans (map_zero f₄.hom).symm)
    obtain ⟨y, rfl⟩ := exa3' x ha3x
    have hb2y : b₂ (f₂ y) = 0 := by
      rw [← ConcreteCategory.comp_apply, ← h23, ConcreteCategory.comp_apply, hx0]
    obtain ⟨z, hz⟩ := exb2' (f₂ y) hb2y
    obtain ⟨w, rfl⟩ := h1s z
    have h2eq : f₂ (a₁ w) = f₂ y := by
      rw [← ConcreteCategory.comp_apply, h12, ConcreteCategory.comp_apply, hz]
    have hy : a₁ w = y := h2b.1 h2eq
    rw [← hy, ← ConcreteCategory.comp_apply, ha12]
    rfl
  · intro y
    obtain ⟨x₄, hx₄⟩ := h4b.2 (b₃ y)
    have h50 : f₅ (a₄ x₄) = 0 := by
      rw [← ConcreteCategory.comp_apply, h45, ConcreteCategory.comp_apply, hx₄,
        ← ConcreteCategory.comp_apply, hb34]
      rfl
    have ha40 : a₄ x₄ = 0 := h5i (h50.trans (map_zero f₅.hom).symm)
    obtain ⟨x₃, rfl⟩ := exa4' x₄ ha40
    have hb3d : b₃ (y - f₃ x₃) = 0 := by
      rw [map_sub, ← ConcreteCategory.comp_apply, ← h34, ConcreteCategory.comp_apply, hx₄, sub_self]
    obtain ⟨z₂, hz₂⟩ := exb3' (y - f₃ x₃) hb3d
    obtain ⟨x₂, hx₂⟩ := h2b.2 z₂
    refine ⟨x₃ + a₂ x₂, ?_⟩
    rw [map_add, ← ConcreteCategory.comp_apply, h23, ConcreteCategory.comp_apply, hx₂, hz₂,
      add_sub_cancel]

private lemma ker_descent_five_lemma_isIso
    {F₂ F₁ S₁ M O K₀ K₁ T₁ F₂' F₁' S₁' M' O' K₀' K₁' T₁' : ModuleCat.{0} ℤ}
    (πP : F₂ ⟶ M) (δP : M ⟶ S₁) (iS : S₁ ⟶ F₁) (πP₁ : F₁ ⟶ T₁)
    (jIn : K₀ ⟶ M) (πOut : M ⟶ O) (δtr : O ⟶ K₁)
    (πP' : F₂' ⟶ M') (δP' : M' ⟶ S₁') (iS' : S₁' ⟶ F₁') (πP₁' : F₁' ⟶ T₁')
    (jIn' : K₀' ⟶ M') (πOut' : M' ⟶ O') (δtr' : O' ⟶ K₁')
    (fF₂ : F₂ ⟶ F₂') (fF₁ : F₁ ⟶ F₁') (fS₁ : S₁ ⟶ S₁') (fM : M ⟶ M')
    (fO : O ⟶ O') (fK₁ : K₁ ⟶ K₁') (fT₁ : T₁ ⟶ T₁')
    (hjπ : jIn ≫ πOut = 0) (hπδtr : πOut ≫ δtr = 0) (hjδ : jIn ≫ δP = 0)
    (hπδ : πP ≫ δP = 0) (hδi : δP ≫ iS = 0) (hiπ : iS ≫ πP₁ = 0)
    (hjπ' : jIn' ≫ πOut' = 0) (hπδtr' : πOut' ≫ δtr' = 0) (hjδ' : jIn' ≫ δP' = 0)
    (hπδ' : πP' ≫ δP' = 0) (hδi' : δP' ≫ iS' = 0) (hiπ' : iS' ≫ πP₁' = 0)
    (hExTot : (ShortComplex.mk jIn πOut hjπ).Exact)
    (hExOut : (ShortComplex.mk πOut δtr hπδtr).Exact)
    (hExSub : (ShortComplex.mk δP iS hδi).Exact)
    (hExSp : (ShortComplex.mk iS πP₁ hiπ).Exact)
    (hExTot' : (ShortComplex.mk jIn' πOut' hjπ').Exact)
    (hExOut' : (ShortComplex.mk πOut' δtr' hπδtr').Exact)
    (hExRel' : (ShortComplex.mk πP' δP' hπδ').Exact)
    (hExSub' : (ShortComplex.mk δP' iS' hδi').Exact)
    (hSqπP : fF₂ ≫ πP' = πP ≫ fM) (hSqπOut : πOut ≫ fO = fM ≫ πOut')
    (hSqδtr : δtr ≫ fK₁ = fO ≫ δtr') (hSqδP : δP ≫ fS₁ = fM ≫ δP')
    (hSqiS : iS ≫ fF₁ = fS₁ ≫ iS') (hSqπP₁ : πP₁ ≫ fT₁ = fF₁ ≫ πP₁')
    (hfF₂ : IsIso fF₂) (hfF₁ : IsIso fF₁) (hfO : IsIso fO) (hfK₁ : IsIso fK₁)
    (hfT₁ : IsIso fT₁) :
    IsIso fS₁ := by
  let Qker : ModuleCat.{0} ℤ := ModuleCat.of ℤ (LinearMap.ker δtr.hom)
  let Qker' : ModuleCat.{0} ℤ := ModuleCat.of ℤ (LinearMap.ker δtr'.hom)
  let fQ : Qker ⟶ Qker' :=
    ModuleCat.ofHom
      { toFun x := ⟨fO x.1, by
          change δtr' (fO x.1) = 0
          rw [← ConcreteCategory.comp_apply, ← hSqδtr, ConcreteCategory.comp_apply]
          have hx : δtr x.1 = 0 := x.2
          rw [hx, map_zero]⟩
        map_add' x y := Subtype.ext (fO.hom.map_add x.1 y.1)
        map_smul' c x := Subtype.ext (by simp) }
  have hfQ : IsIso fQ := by
    rw [ConcreteCategory.isIso_iff_bijective]
    have hOb := (ConcreteCategory.isIso_iff_bijective fO).mp hfO
    have hIb := (ConcreteCategory.isIso_iff_bijective fK₁).mp hfK₁
    refine ⟨fun x₁ x₂ h ↦ Subtype.ext (hOb.1 (congrArg Subtype.val h)), fun y ↦ ?_⟩
    obtain ⟨x, hx⟩ := hOb.2 y.1
    have hxKer : x ∈ LinearMap.ker δtr.hom := by
      change δtr x = 0
      apply hIb.1
      rw [map_zero, ← ConcreteCategory.comp_apply, hSqδtr, ConcreteCategory.comp_apply, hx]
      exact y.2
    exact ⟨⟨x, hxKer⟩, Subtype.ext hx⟩
  have hOut := (ShortComplex.moduleCat_exact_iff _).mp hExOut
  have hOut' := (ShortComplex.moduleCat_exact_iff _).mp hExOut'
  have hTot := (ShortComplex.moduleCat_exact_iff _).mp hExTot
  have hTot' := (ShortComplex.moduleCat_exact_iff _).mp hExTot'
  have hWell (u : Qker) (v₁ v₂ : M) (h1 : πOut v₁ = u.1) (h2 : πOut v₂ = u.1) :
      δP v₁ = δP v₂ := by
    have hd : πOut (v₁ - v₂) = 0 := by
      rw [map_sub, h1, h2, sub_self]
    obtain ⟨w, hw⟩ := hTot (v₁ - v₂) hd
    have h0 : δP (v₁ - v₂) = 0 := by
      rw [← hw, ← ConcreteCategory.comp_apply, hjδ]
      rfl
    exact sub_eq_zero.mp (by rwa [map_sub] at h0)
  have hWell' (u : Qker') (v₁ v₂ : M') (h1 : πOut' v₁ = u.1) (h2 : πOut' v₂ = u.1) :
      δP' v₁ = δP' v₂ := by
    have hd : πOut' (v₁ - v₂) = 0 := by
      rw [map_sub, h1, h2, sub_self]
    obtain ⟨w, hw⟩ := hTot' (v₁ - v₂) hd
    have h0 : δP' (v₁ - v₂) = 0 := by
      rw [← hw, ← ConcreteCategory.comp_apply, hjδ']
      rfl
    exact sub_eq_zero.mp (by rwa [map_sub] at h0)
  let δbar : Qker ⟶ S₁ :=
    ModuleCat.ofHom
      { toFun u := δP (hOut u.1 u.2).choose
        map_add' u₁ u₂ := by
          rw [← map_add]
          exact hWell (u₁ + u₂) _ _ (hOut (u₁ + u₂).1 (u₁ + u₂).2).choose_spec
            (by
              rw [map_add, (hOut u₁.1 u₁.2).choose_spec, (hOut u₂.1 u₂.2).choose_spec]
              rfl)
        map_smul' c u := by
          rw [RingHom.id_apply]
          refine (hWell (c • u) _ _ (hOut (c • u).1 (c • u).2).choose_spec ?_).trans
            (δP.hom.map_smul c _)
          rw [πOut.hom.map_smul, (hOut u.1 u.2).choose_spec]
          simpa using congrArg (fun m : Module ℤ O ↦
            @HSMul.hSMul ℤ O O (@instHSMul ℤ O m.toDistribMulAction.toDistribSMul.toSMul) c u.1)
            (Subsingleton.elim O.isModule (AddCommGroup.toIntModule O)) }
  let δbar' : Qker' ⟶ S₁' :=
    ModuleCat.ofHom
      { toFun u := δP' (hOut' u.1 u.2).choose
        map_add' u₁ u₂ := by
          rw [← map_add]
          exact hWell' (u₁ + u₂) _ _ (hOut' (u₁ + u₂).1 (u₁ + u₂).2).choose_spec
            (by
              rw [map_add, (hOut' u₁.1 u₁.2).choose_spec, (hOut' u₂.1 u₂.2).choose_spec]
              rfl)
        map_smul' c u := by
          rw [RingHom.id_apply]
          refine (hWell' (c • u) _ _ (hOut' (c • u).1 (c • u).2).choose_spec ?_).trans
            (δP'.hom.map_smul c _)
          rw [πOut'.hom.map_smul, (hOut' u.1 u.2).choose_spec]
          simpa using congrArg (fun m : Module ℤ O' ↦
            @HSMul.hSMul ℤ O' O' (@instHSMul ℤ O' m.toDistribMulAction.toDistribSMul.toSMul) c u.1)
            (Subsingleton.elim O'.isModule (AddCommGroup.toIntModule O')) }
  have hδbar_eq (v : M) :
      δbar ⟨πOut v, by
        change δtr (πOut v) = 0
        rw [← ConcreteCategory.comp_apply, hπδtr]
        rfl⟩ = δP v := by
    have hv : δtr (πOut v) = 0 := by
      rw [← ConcreteCategory.comp_apply, hπδtr]
      rfl
    exact hWell ⟨πOut v, hv⟩ _ v (hOut (πOut v) hv).choose_spec rfl
  have hδbar'_eq (v : M') :
      δbar' ⟨πOut' v, by
        change δtr' (πOut' v) = 0
        rw [← ConcreteCategory.comp_apply, hπδtr']
        rfl⟩ = δP' v := by
    have hv : δtr' (πOut' v) = 0 := by
      rw [← ConcreteCategory.comp_apply, hπδtr']
      rfl
    exact hWell' ⟨πOut' v, hv⟩ _ v (hOut' (πOut' v) hv).choose_spec rfl
  let αQ : F₂ ⟶ Qker :=
    ModuleCat.ofHom
      { toFun x := ⟨πOut (πP x), by
          change δtr (πOut (πP x)) = 0
          rw [← ConcreteCategory.comp_apply, hπδtr]
          rfl⟩
        map_add' x y := Subtype.ext (by simp)
        map_smul' c x := Subtype.ext (by
          rw [RingHom.id_apply]
          refine (congrArg πOut.hom (πP.hom.map_smul c x)).trans ((πOut.hom.map_smul c _).trans ?_)
          simpa using congrArg (fun m : Module ℤ O ↦
            @HSMul.hSMul ℤ O O (@instHSMul ℤ O m.toDistribMulAction.toDistribSMul.toSMul) c
              (πOut (πP x)))
            (Subsingleton.elim O.isModule (AddCommGroup.toIntModule O))) }
  let αQ' : F₂' ⟶ Qker' :=
    ModuleCat.ofHom
      { toFun x := ⟨πOut' (πP' x), by
          change δtr' (πOut' (πP' x)) = 0
          rw [← ConcreteCategory.comp_apply, hπδtr']
          rfl⟩
        map_add' x y := Subtype.ext (by simp)
        map_smul' c x := Subtype.ext (by
          rw [RingHom.id_apply]
          refine (congrArg πOut'.hom (πP'.hom.map_smul c x)).trans
            ((πOut'.hom.map_smul c _).trans ?_)
          simpa using congrArg (fun m : Module ℤ O' ↦
            @HSMul.hSMul ℤ O' O' (@instHSMul ℤ O' m.toDistribMulAction.toDistribSMul.toSMul) c
              (πOut' (πP' x)))
            (Subsingleton.elim O'.isModule (AddCommGroup.toIntModule O'))) }
  have hαδ : αQ ≫ δbar = 0 := by
    ext x
    change δbar ⟨πOut (πP x), _⟩ = 0
    rw [hδbar_eq, ← ConcreteCategory.comp_apply, hπδ]
    rfl
  have hαδ' : αQ' ≫ δbar' = 0 := by
    ext x
    change δbar' ⟨πOut' (πP' x), _⟩ = 0
    rw [hδbar'_eq, ← ConcreteCategory.comp_apply, hπδ']
    rfl
  have hδiS : δbar ≫ iS = 0 := by
    ext u
    change iS (δP (hOut u.1 u.2).choose) = 0
    rw [← ConcreteCategory.comp_apply, hδi]
    rfl
  have hδiS' : δbar' ≫ iS' = 0 := by
    ext u
    change iS' (δP' (hOut' u.1 u.2).choose) = 0
    rw [← ConcreteCategory.comp_apply, hδi']
    rfl
  have hExQ' : (ShortComplex.mk αQ' δbar' hαδ').Exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro u hu
    let v := (hOut' u.1 u.2).choose
    have hvπ : πOut' v = u.1 := (hOut' u.1 u.2).choose_spec
    obtain ⟨x, hx⟩ := (ShortComplex.moduleCat_exact_iff _).mp hExRel' v hu
    refine ⟨x, Subtype.ext ?_⟩
    change πOut' (πP' x) = u.1
    rw [hx, hvπ]
  have hExSnd : (ShortComplex.mk δbar iS hδiS).Exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro y hy
    obtain ⟨v, hv⟩ := (ShortComplex.moduleCat_exact_iff _).mp hExSub y hy
    refine ⟨⟨πOut v, by
      change δtr (πOut v) = 0
      rw [← ConcreteCategory.comp_apply, hπδtr]
      rfl⟩, ?_⟩
    rw [hδbar_eq v, hv]
  have hExSnd' : (ShortComplex.mk δbar' iS' hδiS').Exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro y hy
    obtain ⟨v, hv⟩ := (ShortComplex.moduleCat_exact_iff _).mp hExSub' y hy
    refine ⟨⟨πOut' v, by
      change δtr' (πOut' v) = 0
      rw [← ConcreteCategory.comp_apply, hπδtr']
      rfl⟩, ?_⟩
    rw [hδbar'_eq v, hv]
  have hSq12 : αQ ≫ fQ = fF₂ ≫ αQ' := by
    ext x
    change fO (πOut (πP x)) = πOut' (πP' (fF₂ x))
    calc fO (πOut (πP x))
        = (πOut ≫ fO) (πP x) := rfl
      _ = (fM ≫ πOut') (πP x) := ConcreteCategory.congr_hom hSqπOut (πP x)
      _ = πOut' ((πP ≫ fM) x) := rfl
      _ = πOut' ((fF₂ ≫ πP') x) := congrArg πOut' (ConcreteCategory.congr_hom hSqπP.symm x)
      _ = πOut' (πP' (fF₂ x)) := rfl
  have hSq23 : δbar ≫ fS₁ = fQ ≫ δbar' := by
    ext u
    let v := (hOut u.1 u.2).choose
    have hv : πOut v = u.1 := (hOut u.1 u.2).choose_spec
    have hEqU : fQ u = ⟨πOut' (fM v), by
        change δtr' (πOut' (fM v)) = 0
        rw [← ConcreteCategory.comp_apply, hπδtr']
        rfl⟩ := Subtype.ext (by
      change fO u.1 = πOut' (fM v)
      rw [← hv, ← ConcreteCategory.comp_apply, hSqπOut, ConcreteCategory.comp_apply])
    change fS₁ (δP v) = δbar' (fQ u)
    rw [hEqU, hδbar'_eq, ← ConcreteCategory.comp_apply, hSqδP, ConcreteCategory.comp_apply]
  exact five_lemma_isIso αQ δbar iS πP₁ αQ' δbar' iS' πP₁' fF₂ fQ fS₁ fF₁ fT₁
    hSq12 hSq23 hSqiS hSqπP₁ hαδ hδiS hiπ hαδ' hδiS' hiπ'
    hExSnd hExSp hExQ' hExSnd'
    (@IsIso.epi_of_iso _ _ _ _ _ hfF₂) hfQ hfF₁ (@IsIso.mono_of_iso _ _ _ _ _ hfT₁)

/-- For a Serre fibration `p : E ⟶ B` over `B = cellularClassifyingSpace R` whose fiber homology
transport along every loop at `b₀` is the identity, the boundary map
`δ : H_{q+1}(E_1, E_0; ℤ) → H_q(E_0; ℤ)` vanishes. -/
private lemma singularHomologyδ_preimageSkeletonPair_one_eq_zero
    {S : Type} {R : Set (FreeGroup S)}
    {E : TopCat.{0}} {p : E ⟶ cellularClassifyingSpace R}
    (hp : TauCeti.TopCat.serreFibrations p)
    (hTriv : ∀ (q : ℕ) (γ : Path (cellularClassifyingSpaceBasepoint R)
      (cellularClassifyingSpaceBasepoint R)),
      TauCeti.TopCat.fiberHomologyTransport hp (ModuleCat.of ℤ ℤ) q γ = 𝟙 _)
    (q : ℕ) :
    (TauCeti.TopCat.preimageSkeletonPair p (univ : Set (cellularClassifyingSpace R)) 1
      ).singularHomologyδ (ModuleCat.of ℤ ℤ) (q + 1) q rfl = 0 := by
  let B := cellularClassifyingSpace R
  let b₀ := cellularClassifyingSpaceBasepoint R
  let Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
  let C : Set B := univ
  apply (TauCeti.TopCat.isColimitCofanSingularHomologyPreimageSkeletonPair C hp ℤ 1 (q + 1)).hom_ext
  rintro ⟨j⟩
  simp only [Cofan.mk_pt, Cofan.mk_ι_app, Limits.comp_zero]
  let Pj := TauCeti.TopCat.cellDiskPullbackPair p C 1 j
  let φj := TauCeti.TopCat.cellDiskPullbackPairMap p C 1 j
  have hnat := TopPair.singularHomologyδ_naturality Z φj (q + 1) q rfl
  rw [← hnat]
  let D1 := TopCat.of (closedBall (0 : ULift.{0} (Fin 1 → ℝ)) 1)
  let g : D1 ⟶ B := TauCeti.TopCat.cellULiftMap C 1 j
  let neg1 : D1 := ⟨ULift.up (fun _ ↦ (-1 : ℝ)), by
    simp [Metric.mem_closedBall, dist_zero_right, Pi.norm_def]⟩
  let pos1 : D1 := ⟨ULift.up (fun _ ↦ (1 : ℝ)), by
    simp [Metric.mem_closedBall, dist_zero_right, Pi.norm_def]⟩
  have hnegS : (neg1 : ULift.{0} (Fin 1 → ℝ)) ∈ sphere (0 : ULift.{0} (Fin 1 → ℝ)) 1 := by
    simp [neg1, Pi.norm_def]
  have hposS : (pos1 : ULift.{0} (Fin 1 → ℝ)) ∈ sphere (0 : ULift.{0} (Fin 1 → ℝ)) 1 := by
    simp [pos1, Pi.norm_def]
  have hmemSkel (x : D1) (hx : (x : ULift.{0} (Fin 1 → ℝ)) ∈ sphere 0 1) : g x = b₀ := by
    have h1 : g x ∈ Topology.RelCWComplex.skeletonLT C 1 := by
      have hsph : (x.1.down : Fin 1 → ℝ) ∈ sphere (0 : Fin 1 → ℝ) 1 := by
        simpa [Metric.mem_sphere, dist_zero_right] using hx
      exact Topology.RelCWComplex.cellFrontier_subset_skeletonLT 1 j
        ⟨_, hsph, (TauCeti.TopCat.cellULiftMap_apply (C := C) 1 j x).symm⟩
    change g x ∈ (Topology.RelCWComplex.skeletonLT (univ : Set B) 1 : Set B) at h1
    rw [skeletonLT_one_cellularClassifyingSpace R] at h1
    exact h1
  have hneg : g neg1 = b₀ := hmemSkel neg1 hnegS
  have hpos : g pos1 = b₀ := hmemSkel pos1 hposS
  let leg (b : Bool) : p.fiber b₀ ⟶ Pj.snd :=
    match b with
    | false => TopCat.ofHom ⟨fun e ↦ ⟨⟨(neg1, e.1), hneg.trans e.2.symm⟩, hnegS⟩, by fun_prop⟩
    | true => TopCat.ofHom ⟨fun e ↦ ⟨⟨(pos1, e.1), hpos.trans e.2.symm⟩, hposS⟩, by fun_prop⟩
  have hHomeo : IsHomeomorph (fun z : Σ _ : Bool, (p.fiber b₀ : Type) ↦ leg z.1 z.2) := by
    have hcoord (x : Pj.snd) : x.1.1.1.1.down 0 = -1 ∨ x.1.1.1.1.down 0 = 1 := by
      have hnorm : ‖x.1.1.1.1.down‖ = 1 := by
        rw [ULift.norm_down]
        exact mem_sphere_zero_iff_norm.mp x.2
      have habs : |x.1.1.1.1.down 0| = 1 := by
        rw [Pi.norm_def, (show (Finset.univ : Finset (Fin 1)) = {0} from rfl),
          Finset.sup_singleton, coe_nnNorm, Real.norm_eq_abs] at hnorm
        exact hnorm
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp habs with h | h
      · exact Or.inr h
      · exact Or.inl h
    have hEqNeg (x : Pj.snd) (hx : x.1.1.1.1.down 0 = -1) : x.1.1.1 = neg1 := by
      apply Subtype.ext
      apply ULift.ext
      ext i
      rw [Fin.eq_zero i]
      exact hx
    have hEqPos (x : Pj.snd) (hx : x.1.1.1.1.down 0 = 1) : x.1.1.1 = pos1 := by
      apply Subtype.ext
      apply ULift.ext
      ext i
      rw [Fin.eq_zero i]
      exact hx
    have hContCoord : Continuous (fun x : Pj.snd ↦ x.1.1.1.1.down 0) :=
      (continuous_apply 0).comp (continuous_uliftDown.comp
        (continuous_subtype_val.comp (continuous_fst.comp
          (continuous_subtype_val.comp continuous_subtype_val))))
    refine ⟨continuous_sigma fun b ↦ (leg b).hom.continuous, isOpenMap_sigma.2 fun b ↦ ?_, ?_⟩
    · cases b with
      | false =>
        have hOpenEmb : IsOpenEmbedding (leg false) := by
          refine ⟨?_, ?_⟩
          · exact ⟨IsInducing.of_comp (leg false).hom.continuous
              (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))
              IsInducing.subtypeVal,
              fun a b h ↦ Subtype.ext (congrArg (fun z : Pj.snd ↦ z.1.1.2) h)⟩
          · have hRng : Set.range (leg false) = {x : Pj.snd | x.1.1.1.1.down 0 < 0} := by
              ext x
              constructor
              · rintro ⟨e, rfl⟩
                change (-1 : ℝ) < 0
                norm_num
              · intro hx
                change x.1.1.1.1.down 0 < 0 at hx
                have hxm : x.1.1.1.1.down 0 = -1 := by
                  rcases hcoord x with h | h
                  · exact h
                  · linarith
                refine ⟨⟨x.1.1.2, (x.1.2.symm.trans (congrArg g (hEqNeg x hxm))).trans hneg⟩, ?_⟩
                apply Subtype.ext
                apply Subtype.ext
                exact Prod.ext (hEqNeg x hxm).symm rfl
            rw [hRng]
            exact isOpen_lt hContCoord continuous_const
        exact hOpenEmb.isOpenMap
      | true =>
        have hOpenEmb : IsOpenEmbedding (leg true) := by
          refine ⟨?_, ?_⟩
          · exact ⟨IsInducing.of_comp (leg true).hom.continuous
              (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))
              IsInducing.subtypeVal,
              fun a b h ↦ Subtype.ext (congrArg (fun z : Pj.snd ↦ z.1.1.2) h)⟩
          · have hRng : Set.range (leg true) = {x : Pj.snd | (0 : ℝ) < x.1.1.1.1.down 0} := by
              ext x
              constructor
              · rintro ⟨e, rfl⟩
                change (0 : ℝ) < 1
                norm_num
              · intro hx
                change (0 : ℝ) < x.1.1.1.1.down 0 at hx
                have hxp : x.1.1.1.1.down 0 = 1 := by
                  rcases hcoord x with h | h
                  · linarith
                  · exact h
                refine ⟨⟨x.1.1.2, (x.1.2.symm.trans (congrArg g (hEqPos x hxp))).trans hpos⟩, ?_⟩
                apply Subtype.ext
                apply Subtype.ext
                exact Prod.ext (hEqPos x hxp).symm rfl
            rw [hRng]
            exact isOpen_lt continuous_const hContCoord
        exact hOpenEmb.isOpenMap
    · refine Function.bijective_iff_has_inverse.2
        ⟨fun x ↦ if hx : x.1.1.1.1.down 0 = -1 then
            ⟨false, ⟨x.1.1.2, (x.1.2.symm.trans (congrArg g (hEqNeg x hx))).trans hneg⟩⟩
          else
            ⟨true, ⟨x.1.1.2, (x.1.2.symm.trans (congrArg g
              (hEqPos x ((hcoord x).resolve_left hx)))).trans hpos⟩⟩,
         fun z ↦ ?_, fun x ↦ ?_⟩
      · cases z with
        | mk b e =>
          cases b with
          | false =>
            have h : (leg false e).1.1.1.1.down 0 = -1 := rfl
            simp only [h, ↓reduceDIte]
            rfl
          | true =>
            have h : (leg true e).1.1.1.1.down 0 ≠ -1 := by
              change (1 : ℝ) ≠ -1
              norm_num
            simp only [h, ↓reduceDIte]
            rfl
      · by_cases hx : x.1.1.1.1.down 0 = -1
        · simp only [hx, ↓reduceDIte]
          apply Subtype.ext
          apply Subtype.ext
          exact Prod.ext (hEqNeg x hx).symm rfl
        · simp only [hx, ↓reduceDIte]
          apply Subtype.ext
          apply Subtype.ext
          exact Prod.ext (hEqPos x ((hcoord x).resolve_left hx)).symm rfl
  let eTop : TopCat.of (Σ _ : Bool, (p.fiber b₀ : Type)) ≅ Pj.snd :=
    TopCat.isoOfHomeo hHomeo.homeomorph
  have heTop_leg (b : Bool) : TopCat.sigmaι (fun _ : Bool ↦ p.fiber b₀) b ≫ eTop.hom = leg b := rfl
  let Hq := (singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj Z
  have hColim : IsColimit (Cofan.mk (Hq.obj Pj.snd) fun b : Bool ↦ Hq.map (leg b)) :=
    IsColimit.ofIsoColimit
      (TauCeti.isColimitCofanSingularHomology (fun _ : Bool ↦ p.fiber b₀) (ModuleCat.{0} ℤ) Z q)
      (Cofan.ext (Hq.mapIso eTop) fun b ↦ by
        change Hq.map (TopCat.sigmaι (fun _ : Bool ↦ p.fiber b₀) b) ≫ Hq.map eTop.hom =
          Hq.map (leg b)
        rw [← Functor.map_comp, heTop_leg])
  have hLegMap_false : leg false ≫ Pj.map = p.pullbackFiberι g hneg := by
    ext e
    apply Subtype.ext
    exact (TopCat.Hom.coe_pullbackFiberι_apply p g hneg e).symm
  have hLegMap_true : leg true ≫ Pj.map = p.pullbackFiberι g hpos := by
    ext e
    apply Subtype.ext
    exact (TopCat.Hom.coe_pullbackFiberι_apply p g hpos e).symm
  have hLegSnd_eq : leg false ≫ TopPair.Hom.snd φj = leg true ≫ TopPair.Hom.snd φj := by
    ext e
    apply Subtype.ext
    have hF : (TopPair.Hom.snd φj (leg false e)).1 = e.1 := by
      have hw := TopPair.Hom.w_apply φj (leg false e)
      have h1 := congrArg Subtype.val hw
      have h2 := TauCeti.TopCat.coe_cellDiskPullbackPairMap_fst_apply (p := p) (C := C) 1 j
        (Pj.map (leg false e))
      exact h1.trans h2
    have hT : (TopPair.Hom.snd φj (leg true e)).1 = e.1 := by
      have hw := TopPair.Hom.w_apply φj (leg true e)
      have h1 := congrArg Subtype.val hw
      have h2 := TauCeti.TopCat.coe_cellDiskPullbackPairMap_fst_apply (p := p) (C := C) 1 j
        (Pj.map (leg true e))
      exact h1.trans h2
    exact hF.trans hT.symm
  have hmemD1 (t : I) :
      ULift.up (fun _ : Fin 1 ↦ 2 * (t : ℝ) - 1) ∈ closedBall (0 : ULift.{0} (Fin 1 → ℝ)) 1 := by
    have ht0 : (0 : ℝ) ≤ t := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    rw [Metric.mem_closedBall, dist_zero_right, ULift.norm_up, Pi.norm_def,
      (show (Finset.univ : Finset (Fin 1)) = {0} from rfl),
      Finset.sup_singleton, coe_nnNorm, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith, by linarith⟩
  let γj : Path b₀ b₀ :=
    { toFun t := g ⟨ULift.up (fun _ ↦ 2 * (t : ℝ) - 1), hmemD1 t⟩
      continuous_toFun := by fun_prop
      source' := by
        have h : (⟨ULift.up (fun _ ↦ 2 * ((0 : I) : ℝ) - 1), hmemD1 0⟩ : D1) = neg1 := by
          apply Subtype.ext
          apply ULift.ext
          ext _
          change 2 * (0 : ℝ) - 1 = -1
          norm_num
        exact (congrArg g h).trans hneg
      target' := by
        have h : (⟨ULift.up (fun _ ↦ 2 * ((1 : I) : ℝ) - 1), hmemD1 1⟩ : D1) = pos1 := by
          apply Subtype.ext
          apply ULift.ext
          ext _
          change 2 * (1 : ℝ) - 1 = 1
          norm_num
        exact (congrArg g h).trans hpos }
  let lineMap : TopCat.I.{0} ⟶ D1 :=
    TopCat.ofHom ⟨fun t ↦ ⟨ULift.up (fun _ ↦ 2 * (TopCat.I.homeomorph t : ℝ) - 1),
      hmemD1 (TopCat.I.homeomorph t)⟩, by fun_prop⟩
  have hline0 : lineMap 0 = neg1 := by
    apply Subtype.ext
    apply ULift.ext
    ext _
    simp [lineMap, neg1]
  have hline1 : lineMap 1 = pos1 := by
    apply Subtype.ext
    apply ULift.ext
    ext _
    simp only [lineMap, pos1, TopCat.hom_ofHom, ContinuousMap.coe_mk]
    rw [TopCat.I.homeomorph_one]
    change 2 * (1 : ℝ) - 1 = 1
    norm_num
  have hlineComp : lineMap ≫ g = (TopCat.pathEquiv.symm γj).hom := by
    ext t
    rfl
  have : ContractibleSpace D1 :=
    (convex_closedBall (0 : ULift.{0} (Fin 1 → ℝ)) 1).contractibleSpace
      ⟨0, mem_closedBall_self zero_le_one⟩
  have hTrD1 : TauCeti.TopCat.pullbackFiberTransport hp Z q g hneg hpos = 𝟙 _ := by
    have h1 := TauCeti.TopCat.pullbackFiberTransport_comp_left hp Z q g
      (TopCat.pathEquiv.symm γj).hom lineMap hlineComp hline0 hline1
      (TopCat.pathEquiv.symm γj).hom₀ (TopCat.pathEquiv.symm γj).hom₁ hneg hpos
    rw [← h1, ← TauCeti.TopCat.fiberHomologyTransport_eq_pullbackFiberTransport]
    exact hTriv q γj
  have hPullEq : Hq.map (p.pullbackFiberι g hneg) = Hq.map (p.pullbackFiberι g hpos) := by
    have h := TauCeti.TopCat.pullbackFiberTransport_comp_map_pullbackFiberι hp Z q g hneg hpos
    rw [hTrD1, Category.id_comp] at h
    exact h.symm
  have hIsoPos : IsIso (Hq.map (p.pullbackFiberι g hpos)) :=
    TauCeti.TopCat.isIso_singularHomologyMap_pullbackFiberι hp Z q g hpos
  let r : Hq.obj Pj.fst ⟶ Hq.obj (TauCeti.TopCat.preimageSkeletonPair p C 1).snd :=
    @inv _ _ _ _ (Hq.map (p.pullbackFiberι g hpos)) hIsoPos ≫ Hq.map (leg true ≫ TopPair.Hom.snd φj)
  have hEqPos : Hq.map (p.pullbackFiberι g hpos) ≫
      @inv _ _ _ _ (Hq.map (p.pullbackFiberι g hpos)) hIsoPos = 𝟙 _ :=
    @IsIso.hom_inv_id _ _ _ _ (Hq.map (p.pullbackFiberι g hpos)) hIsoPos
  have hFac : Hq.map Pj.map ≫ r = Hq.map (TopPair.Hom.snd φj) := by
    refine hColim.hom_ext fun ⟨b⟩ ↦ ?_
    simp only [Cofan.mk_pt, Cofan.mk_ι_app, ← Category.assoc]
    cases b with
    | false =>
      have h1 : Hq.map (leg false) ≫ Hq.map Pj.map = Hq.map (p.pullbackFiberι g hpos) :=
        ((Functor.map_comp Hq (leg false) Pj.map).symm.trans
          (congrArg Hq.map hLegMap_false)).trans hPullEq
      calc (Hq.map (leg false) ≫ Hq.map Pj.map) ≫ r
          = Hq.map (p.pullbackFiberι g hpos) ≫ r := congrArg (· ≫ r) h1
        _ = (Hq.map (p.pullbackFiberι g hpos) ≫
              @inv _ _ _ _ (Hq.map (p.pullbackFiberι g hpos)) hIsoPos) ≫
              Hq.map (leg true ≫ TopPair.Hom.snd φj) := (Category.assoc _ _ _).symm
        _ = 𝟙 _ ≫ Hq.map (leg true ≫ TopPair.Hom.snd φj) := congrArg (· ≫ _) hEqPos
        _ = Hq.map (leg false ≫ TopPair.Hom.snd φj) := by rw [Category.id_comp, ← hLegSnd_eq]
        _ = Hq.map (leg false) ≫ Hq.map (TopPair.Hom.snd φj) := Functor.map_comp _ _ _
    | true =>
      have h1 : Hq.map (leg true) ≫ Hq.map Pj.map = Hq.map (p.pullbackFiberι g hpos) :=
        (Functor.map_comp Hq (leg true) Pj.map).symm.trans (congrArg Hq.map hLegMap_true)
      calc (Hq.map (leg true) ≫ Hq.map Pj.map) ≫ r
          = Hq.map (p.pullbackFiberι g hpos) ≫ r := congrArg (· ≫ r) h1
        _ = (Hq.map (p.pullbackFiberι g hpos) ≫
              @inv _ _ _ _ (Hq.map (p.pullbackFiberι g hpos)) hIsoPos) ≫
              Hq.map (leg true ≫ TopPair.Hom.snd φj) := (Category.assoc _ _ _).symm
        _ = 𝟙 _ ≫ Hq.map (leg true ≫ TopPair.Hom.snd φj) := congrArg (· ≫ _) hEqPos
        _ = Hq.map (leg true) ≫ Hq.map (TopPair.Hom.snd φj) := by
            rw [Category.id_comp, Functor.map_comp]
  have hFac' : SSet.homologyMap (TopCat.toSSet.map Pj.map) Z q ≫ r =
      SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.snd φj)) Z q := hFac
  exact (congrArg (Pj.singularHomologyδ Z (q + 1) q rfl ≫ ·) hFac'.symm).trans
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ r) (Pj.singularHomologyδ_comp Z (q + 1) q rfl)).trans
        Limits.zero_comp))

/-- **Trivial-Monodromy Fiber Homology Comparison**: for a map of Serre fibrations over
`B = cellularClassifyingSpace R` inducing isomorphisms on total-space integral homology, if both
fibrations have path-connected fibers over `b₀` and trivial fiber homology monodromy, then the
induced map on fibers over `b₀` is an integral homology isomorphism in every degree `q`. -/
private lemma isIso_fiberMap_of_trivialMonodromy_cellularClassifyingSpace
    {S : Type} {R : Set (FreeGroup S)}
    {E E' : TopCat.{0}} {p : E ⟶ cellularClassifyingSpace R} {p' : E' ⟶ cellularClassifyingSpace R}
    (hp : TauCeti.TopCat.serreFibrations p) (hp' : TauCeti.TopCat.serreFibrations p')
    (f : E ⟶ E') (hf : f ≫ p' = p)
    [PathConnectedSpace (p.fiber (cellularClassifyingSpaceBasepoint R))]
    [PathConnectedSpace (p'.fiber (cellularClassifyingSpaceBasepoint R))]
    (hTriv : ∀ (q : ℕ) (γ : Path (cellularClassifyingSpaceBasepoint R)
      (cellularClassifyingSpaceBasepoint R)),
      TauCeti.TopCat.fiberHomologyTransport hp (ModuleCat.of ℤ ℤ) q γ = 𝟙 _)
    (hTriv' : ∀ (q : ℕ) (γ : Path (cellularClassifyingSpaceBasepoint R)
      (cellularClassifyingSpaceBasepoint R)),
      TauCeti.TopCat.fiberHomologyTransport hp' (ModuleCat.of ℤ ℤ) q γ = 𝟙 _)
    (hTot : ∀ n : ℕ, IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ ℤ)).map f)) :
    let sq : CommSq f p p' (𝟙 (cellularClassifyingSpace R)) :=
      CommSq.mk (hf.trans (Category.comp_id p).symm)
    ∀ q : ℕ, IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj
      (ModuleCat.of ℤ ℤ)).map (sq.fiberMap (cellularClassifyingSpaceBasepoint R))) := by
  intro sq
  let B := cellularClassifyingSpace R
  let b₀ := cellularClassifyingSpaceBasepoint R
  let Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
  let C : Set B := univ
  let H (n : ℕ) := (singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj Z
  have hFiberAny (q : ℕ) (hq : IsIso ((H q).map (sq.fiberMap b₀))) (b : B) :
      IsIso ((H q).map (sq.fiberMap b)) := by
    let γ : Path b₀ b := PathConnectedSpace.somePath b₀ b
    have hNat : TauCeti.TopCat.fiberHomologyTransport hp Z q γ ≫ (H q).map (sq.fiberMap b) =
        (H q).map (sq.fiberMap b₀) ≫ TauCeti.TopCat.fiberHomologyTransport hp' Z q γ := by
      simpa [Path.map_id] using TauCeti.TopCat.fiberHomologyTransport_naturality hp Z q sq hp' γ
    have hTrIso : IsIso (TauCeti.TopCat.fiberHomologyTransport hp Z q γ) := by
      refine ⟨⟨TauCeti.TopCat.fiberHomologyTransport hp Z q γ.symm, ?_, ?_⟩⟩
      · rw [← TauCeti.TopCat.fiberHomologyTransport_trans,
          TauCeti.TopCat.fiberHomologyTransport_congr hp Z q (Path.Homotopic.trans_symm γ),
          TauCeti.TopCat.fiberHomologyTransport_refl]
      · rw [← TauCeti.TopCat.fiberHomologyTransport_trans,
          TauCeti.TopCat.fiberHomologyTransport_congr hp Z q (Path.Homotopic.symm_trans γ),
          TauCeti.TopCat.fiberHomologyTransport_refl]
    have hTrIso' : IsIso (TauCeti.TopCat.fiberHomologyTransport hp' Z q γ) := by
      refine ⟨⟨TauCeti.TopCat.fiberHomologyTransport hp' Z q γ.symm, ?_, ?_⟩⟩
      · rw [← TauCeti.TopCat.fiberHomologyTransport_trans,
          TauCeti.TopCat.fiberHomologyTransport_congr hp' Z q (Path.Homotopic.trans_symm γ),
          TauCeti.TopCat.fiberHomologyTransport_refl]
      · rw [← TauCeti.TopCat.fiberHomologyTransport_trans,
          TauCeti.TopCat.fiberHomologyTransport_congr hp' Z q (Path.Homotopic.symm_trans γ),
          TauCeti.TopCat.fiberHomologyTransport_refl]
    have hEq : (H q).map (sq.fiberMap b) =
        @inv _ _ _ _ (TauCeti.TopCat.fiberHomologyTransport hp Z q γ) hTrIso ≫
          ((H q).map (sq.fiberMap b₀) ≫ TauCeti.TopCat.fiberHomologyTransport hp' Z q γ) := by
      rw [← hNat]
      exact (Category.id_comp _).symm.trans
        ((congrArg (· ≫ _) (@IsIso.inv_hom_id _ _ _ _ _ hTrIso).symm).trans
          (Category.assoc _ _ _))
    rw [hEq]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _
      (@IsIso.inv_isIso _ _ _ _ _ hTrIso)
      (@IsIso.comp_isIso _ _ _ _ _ _ _ hq hTrIso')
  have hStageIso (q : ℕ) (ih : ∀ i < q, IsIso ((H i).map (sq.fiberMap b₀)))
      (n m : ℕ) (hmn : m < q + n) :
      IsIso (TopPair.singularHomologyMap
        (TopCat.Hom.preimagePairMap f hf
          (Topology.RelCWComplex.skeletonLT_mono (C := C)
            (show (n : ℕ∞) ≤ ((n + 1 : ℕ) : ℕ∞) by
              norm_cast
              omega))) Z m) := by
    rcases Nat.lt_or_ge m n with hm | hm
    · have hz {X : TopCat.{0}} {r : X ⟶ B} (hr : TauCeti.TopCat.serreFibrations r) :
          IsZero ((TauCeti.TopCat.preimageSkeletonPair r C n).singularHomology Z m) := by
        rw [IsZero.iff_id_eq_zero]
        exact (TauCeti.TopCat.isColimitCofanSingularHomologyPreimageSkeletonPair C hr ℤ n m
          ).hom_ext fun ⟨j⟩ ↦
            (TauCeti.TopCat.isZero_singularHomology_preimage_sphere Z
              (TauCeti.TopCat.mem_serreFibrations_pullbackFst hr
                (TauCeti.TopCat.cellULiftMap C n j))
              (by simpa using hm)).eq_of_src _ _
      exact (hz hp).isIso (hz hp') _
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hm
      have hi : i < q := by omega
      have hNat := TauCeti.TopCat.preimageSkeletonPairSingularHomologyIsoSigma_hom_naturality
        (C := C) hp ℤ hp' hf n i (fun j ↦ sq.fiberMap (Topology.RelCWComplex.map n j 0))
        (fun j x ↦ sq.fiberMap_apply_coe _ x)
      have hIsoJ (j : Topology.RelCWComplex.cell C n) :
          IsIso ((H i).map (sq.fiberMap (Topology.RelCWComplex.map n j 0))) :=
        hFiberAny i (ih i hi) _
      have hSigIso : IsIso (Limits.Sigma.map fun j : Topology.RelCWComplex.cell C n ↦
          (H i).map (sq.fiberMap (Topology.RelCWComplex.map n j 0))) :=
        (Limits.Sigma.mapIso fun j ↦
          @asIso _ _ _ _ ((H i).map (sq.fiberMap (Topology.RelCWComplex.map n j 0)))
            (hIsoJ j)).isIso_hom
      have hEq : TopPair.singularHomologyMap
          (TopCat.Hom.preimagePairMap f hf
            (Topology.RelCWComplex.skeletonLT_mono (C := C)
              (show (n : ℕ∞) ≤ ((n + 1 : ℕ) : ℕ∞) by
                norm_cast
                omega))) Z (i + n) =
          (TauCeti.TopCat.preimageSkeletonPairSingularHomologyIsoSigma C hp ℤ n i).hom ≫
            ((Limits.Sigma.map fun j ↦ (H i).map (sq.fiberMap (Topology.RelCWComplex.map n j 0))) ≫
              (TauCeti.TopCat.preimageSkeletonPairSingularHomologyIsoSigma C hp' ℤ n i).inv) := by
        rw [← Iso.eq_comp_inv] at hNat
        simpa [Category.assoc] using hNat
      rw [hEq]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ (Iso.isIso_hom _)
        (@IsIso.comp_isIso _ _ _ _ _ _ _ hSigIso (Iso.isIso_inv _))
  let prePair (k₁ k₂ : ℕ∞) (hle : k₁ ≤ k₂) :
      TopPair.ofInclusion (X := E)
          (preimage_mono (f := p) (Topology.RelCWComplex.skeletonLT_mono (C := C) hle)) ⟶
        TopPair.ofInclusion (X := E')
          (preimage_mono (f := p') (Topology.RelCWComplex.skeletonLT_mono (C := C) hle)) :=
    TopCat.Hom.preimagePairMap f hf (Topology.RelCWComplex.skeletonLT_mono (C := C) hle)
  let preTriple (k₁ k₂ k₃ : ℕ∞) (h12 : k₁ ≤ k₂) (h23 : k₂ ≤ k₃) :
      TopTriple.ofInclusions (X := E)
          (preimage_mono (f := p) (Topology.RelCWComplex.skeletonLT_mono (C := C) h12))
          (preimage_mono (f := p) (Topology.RelCWComplex.skeletonLT_mono (C := C) h23)) ⟶
        TopTriple.ofInclusions (X := E')
          (preimage_mono (f := p') (Topology.RelCWComplex.skeletonLT_mono (C := C) h12))
          (preimage_mono (f := p') (Topology.RelCWComplex.skeletonLT_mono (C := C) h23)) :=
    TopTriple.homMk
      (f.preimageMap hf _) (f.preimageMap hf _) (f.preimageMap hf _)
      (by
        ext x
        apply Subtype.ext
        change (f.preimageMap hf _ _).1 = (f.preimageMap hf _ x).1
        rw [f.coe_preimageMap_apply, f.coe_preimageMap_apply]
        rfl)
      (by
        ext x
        apply Subtype.ext
        change (f.preimageMap hf _ _).1 = (f.preimageMap hf _ x).1
        rw [f.coe_preimageMap_apply, f.coe_preimageMap_apply]
        rfl)
  have hTripleFive (k₁ k₂ k₃ : ℕ∞) (h12 : k₁ ≤ k₂) (h23 : k₂ ≤ k₃) (m : ℕ)
      (hOuterSucc : IsIso (TopPair.singularHomologyMap (prePair k₂ k₃ h23) Z (m + 1)))
      (hInner : IsIso (TopPair.singularHomologyMap (prePair k₁ k₂ h12) Z m))
      (hOuter : IsIso (TopPair.singularHomologyMap (prePair k₂ k₃ h23) Z m))
      (hInnerPrev : ∀ m' : ℕ, m' + 1 = m →
        IsIso (TopPair.singularHomologyMap (prePair k₁ k₂ h12) Z m')) :
      IsIso (TopPair.singularHomologyMap (prePair k₁ k₃ (h12.trans h23)) Z m) := by
    let T := TopTriple.ofInclusions (X := E)
      (preimage_mono (f := p) (Topology.RelCWComplex.skeletonLT_mono (C := C) h12))
      (preimage_mono (f := p) (Topology.RelCWComplex.skeletonLT_mono (C := C) h23))
    let T' := TopTriple.ofInclusions (X := E')
      (preimage_mono (f := p') (Topology.RelCWComplex.skeletonLT_mono (C := C) h12))
      (preimage_mono (f := p') (Topology.RelCWComplex.skeletonLT_mono (C := C) h23))
    let Φ : T ⟶ T' := preTriple k₁ k₂ k₃ h12 h23
    have hOutEq : TopTriple.outerPair.map Φ = prePair k₂ k₃ h23 :=
      TopPair.hom_ext_of_fst _ (TopCat.Hom.preimagePairMap_fst f hf _).symm
    have hInEq : TopTriple.innerPair.map Φ = prePair k₁ k₂ h12 :=
      TopPair.hom_ext_of_fst _ (TopCat.Hom.preimagePairMap_fst f hf _).symm
    have hTotEq : TopTriple.totalPair.map Φ = prePair k₁ k₃ (h12.trans h23) :=
      TopPair.hom_ext_of_fst _ (TopCat.Hom.preimagePairMap_fst f hf _).symm
    rw [← hTotEq]
    cases m with
    | zero =>
      let Z0 : ModuleCat.{0} ℤ := ModuleCat.of ℤ PUnit
      have hEx4 : (ShortComplex.mk
          (TopPair.singularHomologyMap (TopTriple.totalToOuter.app T) Z 0)
          (0 : (TopTriple.outerPair.obj T).singularHomology Z 0 ⟶ Z0) (by simp)).Exact :=
        (ShortComplex.moduleCat_exact_iff _).mpr fun y _ ↦
          (ModuleCat.epi_iff_surjective _).mp inferInstance y
      have hMonoZ0 : Mono (0 : Z0 ⟶ Z0) :=
        (ModuleCat.mono_iff_injective _).mpr fun a b _ ↦ Subsingleton.elim a b
      refine five_lemma_isIso
        (T.singularHomologyδ Z 1 0 rfl)
        (TopPair.singularHomologyMap (TopTriple.innerToTotal.app T) Z 0)
        (TopPair.singularHomologyMap (TopTriple.totalToOuter.app T) Z 0)
        (0 : (TopTriple.outerPair.obj T).singularHomology Z 0 ⟶ Z0)
        (T'.singularHomologyδ Z 1 0 rfl)
        (TopPair.singularHomologyMap (TopTriple.innerToTotal.app T') Z 0)
        (TopPair.singularHomologyMap (TopTriple.totalToOuter.app T') Z 0)
        (0 : (TopTriple.outerPair.obj T').singularHomology Z 0 ⟶ Z0)
        (TopPair.singularHomologyMap (TopTriple.outerPair.map Φ) Z 1)
        (TopPair.singularHomologyMap (TopTriple.innerPair.map Φ) Z 0)
        (TopPair.singularHomologyMap (TopTriple.totalPair.map Φ) Z 0)
        (TopPair.singularHomologyMap (TopTriple.outerPair.map Φ) Z 0)
        (0 : Z0 ⟶ Z0)
        (TopTriple.singularHomologyδ_naturality Φ Z 1 0 rfl)
        (by
          rw [← TopPair.singularHomologyMap_comp, ← TopPair.singularHomologyMap_comp,
            TopTriple.innerToTotal.naturality Φ])
        (by
          rw [← TopPair.singularHomologyMap_comp, ← TopPair.singularHomologyMap_comp,
            TopTriple.totalToOuter.naturality Φ])
        (by simp)
        (T.singularHomologyδ_comp Z 1 0 rfl)
        (T.singularHomologyMap_innerToTotal_comp_totalToOuter Z 0)
        (by simp)
        (T'.singularHomologyδ_comp Z 1 0 rfl)
        (T'.singularHomologyMap_innerToTotal_comp_totalToOuter Z 0)
        (by simp)
        (T.singularHomology_exact_total Z 0)
        hEx4
        (T'.singularHomology_exact_inner Z 1 0 rfl)
        (T'.singularHomology_exact_total Z 0)
        (@IsIso.epi_of_iso _ _ _ _ _ (hOutEq.symm ▸ hOuterSucc))
        (hInEq.symm ▸ hInner) (hOutEq.symm ▸ hOuter) hMonoZ0
    | succ k =>
      have hPrev : IsIso (TopPair.singularHomologyMap (prePair k₁ k₂ h12) Z k) :=
        hInnerPrev k rfl
      refine five_lemma_isIso
        (T.singularHomologyδ Z (k + 2) (k + 1) rfl)
        (TopPair.singularHomologyMap (TopTriple.innerToTotal.app T) Z (k + 1))
        (TopPair.singularHomologyMap (TopTriple.totalToOuter.app T) Z (k + 1))
        (T.singularHomologyδ Z (k + 1) k rfl)
        (T'.singularHomologyδ Z (k + 2) (k + 1) rfl)
        (TopPair.singularHomologyMap (TopTriple.innerToTotal.app T') Z (k + 1))
        (TopPair.singularHomologyMap (TopTriple.totalToOuter.app T') Z (k + 1))
        (T'.singularHomologyδ Z (k + 1) k rfl)
        (TopPair.singularHomologyMap (TopTriple.outerPair.map Φ) Z (k + 2))
        (TopPair.singularHomologyMap (TopTriple.innerPair.map Φ) Z (k + 1))
        (TopPair.singularHomologyMap (TopTriple.totalPair.map Φ) Z (k + 1))
        (TopPair.singularHomologyMap (TopTriple.outerPair.map Φ) Z (k + 1))
        (TopPair.singularHomologyMap (TopTriple.innerPair.map Φ) Z k)
        (TopTriple.singularHomologyδ_naturality Φ Z (k + 2) (k + 1) rfl)
        (by
          rw [← TopPair.singularHomologyMap_comp, ← TopPair.singularHomologyMap_comp,
            TopTriple.innerToTotal.naturality Φ])
        (by
          rw [← TopPair.singularHomologyMap_comp, ← TopPair.singularHomologyMap_comp,
            TopTriple.totalToOuter.naturality Φ])
        (TopTriple.singularHomologyδ_naturality Φ Z (k + 1) k rfl)
        (T.singularHomologyδ_comp Z (k + 2) (k + 1) rfl)
        (T.singularHomologyMap_innerToTotal_comp_totalToOuter Z (k + 1))
        (T.comp_singularHomologyδ Z (k + 1) k rfl)
        (T'.singularHomologyδ_comp Z (k + 2) (k + 1) rfl)
        (T'.singularHomologyMap_innerToTotal_comp_totalToOuter Z (k + 1))
        (T'.comp_singularHomologyδ Z (k + 1) k rfl)
        (T.singularHomology_exact_total Z (k + 1))
        (T.singularHomology_exact_outer Z (k + 1) k rfl)
        (T'.singularHomology_exact_inner Z (k + 2) (k + 1) rfl)
        (T'.singularHomology_exact_total Z (k + 1))
        (@IsIso.epi_of_iso _ _ _ _ _ (hOutEq.symm ▸ hOuterSucc))
        (hInEq.symm ▸ hInner) (hOutEq.symm ▸ hOuter)
        (@IsIso.mono_of_iso _ _ _ _ _ (hInEq.symm ▸ hPrev))
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    cases q with
    | zero =>
      have : PathConnectedSpace (p'.fiber ((𝟙 B : B ⟶ B) b₀)) :=
        inferInstanceAs (PathConnectedSpace (p'.fiber b₀))
      exact isIso_singularHomology_zero_pathConnected Z (sq.fiberMap b₀)
    | succ r =>
      have hRelSkel (n : ℕ) : ∀ m ≤ r + 2,
          IsIso (TopPair.singularHomologyMap
            (prePair (2 : ℕ∞) ((n + 2 : ℕ) : ℕ∞) (by
              norm_cast
              omega)) Z m) := by
        induction n with
        | zero =>
          intro m _
          have hZero {X : TopCat.{0}} (rMap : X ⟶ B) :
              IsZero ((TopPair.ofInclusion (X := X)
                (preimage_mono (f := rMap)
                  (Topology.RelCWComplex.skeletonLT_mono (C := C)
                    (le_refl (2 : ℕ∞))))).singularHomology Z m) :=
            TopPair.isZero_singularHomology_ofInclusion_self Z _ m
          exact (hZero p).isIso (hZero p') _
        | succ k ihk =>
          intro m hm
          rcases k with _ | k'
          · exact hStageIso (r + 1) ih 2 m (by omega)
          · have h12 : (2 : ℕ∞) ≤ ((k' + 3 : ℕ) : ℕ∞) := by
              norm_cast
              omega
            have h23 : ((k' + 3 : ℕ) : ℕ∞) ≤ ((k' + 4 : ℕ) : ℕ∞) := by
              norm_cast
              omega
            have hOutSucc : IsIso (TopPair.singularHomologyMap (prePair _ _ h23) Z (m + 1)) :=
              hStageIso (r + 1) ih (k' + 3) (m + 1) (by omega)
            have hOut : IsIso (TopPair.singularHomologyMap (prePair _ _ h23) Z m) :=
              hStageIso (r + 1) ih (k' + 3) m (by omega)
            exact hTripleFive (2 : ℕ∞) ((k' + 3 : ℕ) : ℕ∞) ((k' + 4 : ℕ) : ℕ∞) h12 h23 m
              hOutSucc (ihk m hm) hOut fun m' hm' ↦ ihk m' (by omega)
      have hRelTop1 (m : ℕ) (hm : m ≤ r + 2) :
          IsIso (TopPair.singularHomologyMap (prePair (2 : ℕ∞) ⊤ le_top) Z m) := by
        let N : ℕ := r + 3
        have h12 : (2 : ℕ∞) ≤ ((N + 2 : ℕ) : ℕ∞) := by
          norm_cast
          omega
        have h23 : ((N + 2 : ℕ) : ℕ∞) ≤ ⊤ := le_top
        have hOutZ (k : ℕ) (hk : k ≤ r + 3) :
            IsIso (TopPair.singularHomologyMap (prePair ((N + 2 : ℕ) : ℕ∞) ⊤ h23) Z k) :=
          (TauCeti.TopCat.isZero_singularHomology_preimage_skeletonLT (C := C) hp ℤ
            (i := N + 1) (k := ⊤) le_top (by omega)).isIso
            (TauCeti.TopCat.isZero_singularHomology_preimage_skeletonLT (C := C) hp' ℤ
              (i := N + 1) (k := ⊤) le_top (by omega)) _
        exact hTripleFive (2 : ℕ∞) ((N + 2 : ℕ) : ℕ∞) ⊤ h12 h23 m
          (hOutZ (m + 1) (by omega)) (hRelSkel N m hm) (hOutZ m (by omega))
          fun m' hm' ↦ hRelSkel N m' (by omega)
      have hRelTop0_deg (m : ℕ) (hm : m ≤ r + 1) :
          IsIso (TopPair.singularHomologyMap (prePair (1 : ℕ∞) ⊤ le_top) Z m) := by
        have h12 : (1 : ℕ∞) ≤ (2 : ℕ∞) := by norm_cast
        have h23 : (2 : ℕ∞) ≤ ⊤ := le_top
        have h12Iso (k : ℕ) (hk : k ≤ r + 1) :
            IsIso (TopPair.singularHomologyMap (prePair (1 : ℕ∞) (2 : ℕ∞) h12) Z k) :=
          hStageIso (r + 1) ih 1 k (by omega)
        exact hTripleFive (1 : ℕ∞) (2 : ℕ∞) ⊤ h12 h23 m
          (hRelTop1 (m + 1) (by omega)) (h12Iso m hm) (hRelTop1 m (by omega))
          fun m' hm' ↦ h12Iso m' (by omega)
      let T0 := TopTriple.ofInclusions (X := E)
        (preimage_mono (f := p) (Topology.RelCWComplex.skeletonLT_mono (C := C)
          (show (1 : ℕ∞) ≤ 2 by norm_cast)))
        (preimage_mono (f := p) (Topology.RelCWComplex.skeletonLT_mono (C := C)
          (le_top : (2 : ℕ∞) ≤ ⊤)))
      let T0' := TopTriple.ofInclusions (X := E')
        (preimage_mono (f := p') (Topology.RelCWComplex.skeletonLT_mono (C := C)
          (show (1 : ℕ∞) ≤ 2 by norm_cast)))
        (preimage_mono (f := p') (Topology.RelCWComplex.skeletonLT_mono (C := C)
          (le_top : (2 : ℕ∞) ≤ ⊤)))
      let Φ0 : T0 ⟶ T0' := preTriple (1 : ℕ∞) (2 : ℕ∞) ⊤ (by norm_cast) le_top
      let P0 := TopTriple.totalPair.obj T0
      let P0' := TopTriple.totalPair.obj T0'
      let φP0 : P0 ⟶ P0' := TopTriple.totalPair.map Φ0
      have hP0_fst_iso (n : ℕ) : IsIso ((H n).map (TopPair.Hom.fst φP0)) := by
        let eTop (X : TopCat.{0}) (rMap : X ⟶ B) :
            TopCat.of (rMap ⁻¹' (Topology.RelCWComplex.skeletonLT C ⊤ : Set B)) ≅ X :=
          TopCat.isoOfHomeo
            { toFun x := x.1
              invFun x := ⟨x, by
                rw [Topology.RelCWComplex.skeletonLT_top]
                trivial⟩
              left_inv _ := rfl
              right_inv _ := rfl
              continuous_toFun := continuous_subtype_val
              continuous_invFun := continuous_id.subtype_mk fun x ↦ by
                rw [Topology.RelCWComplex.skeletonLT_top]
                trivial }
        have hEq : TopPair.Hom.fst φP0 ≫ (eTop E' p').hom = (eTop E p).hom ≫ f := by
          ext x
          exact f.coe_preimageMap_apply hf (Topology.RelCWComplex.skeletonLT C ⊤ : Set B) x
        have hIsoTop' : IsIso ((H n).map (eTop E' p').hom) :=
          Functor.map_isIso (H n) (eTop E' p').hom
        have hMapEq : (H n).map (TopPair.Hom.fst φP0) =
            (H n).map (eTop E p).hom ≫ ((H n).map f ≫
              @inv _ _ _ _ ((H n).map (eTop E' p').hom) hIsoTop') := by
          have h1 := congrArg (H n).map hEq
          rw [Functor.map_comp, Functor.map_comp] at h1
          have hInv : (H n).map (eTop E' p').hom ≫
              @inv _ _ _ _ ((H n).map (eTop E' p').hom) hIsoTop' = 𝟙 _ :=
            @IsIso.hom_inv_id _ _ _ _ _ hIsoTop'
          exact (Category.comp_id _).symm.trans
            ((congrArg ((H n).map (TopPair.Hom.fst φP0) ≫ ·) hInv.symm).trans
              ((Category.assoc _ _ _).symm.trans
                ((congrArg (· ≫ _) h1).trans (Category.assoc _ _ _))))
        rw [hMapEq]
        exact @IsIso.comp_isIso _ _ _ _ _ _ _
          (Functor.map_isIso (H n) (eTop E p).hom)
          (@IsIso.comp_isIso _ _ _ _ _ _ _ (hTot n) (@IsIso.inv_isIso _ _ _ _ _ hIsoTop'))
      let δtr := T0.singularHomologyδ Z (r + 2) (r + 1) rfl
      let δtr' := T0'.singularHomologyδ Z (r + 2) (r + 1) rfl
      let fOuter := TopPair.singularHomologyMap (TopTriple.outerPair.map Φ0) Z (r + 2)
      let fInner := TopPair.singularHomologyMap (TopTriple.innerPair.map Φ0) Z (r + 1)
      have hΦ0_out : TopTriple.outerPair.map Φ0 = prePair (2 : ℕ∞) ⊤ le_top :=
        TopPair.hom_ext_of_fst _ (TopCat.Hom.preimagePairMap_fst f hf _).symm
      have hΦ0_in : TopTriple.innerPair.map Φ0 =
          TopCat.Hom.preimagePairMap f hf (Topology.RelCWComplex.skeletonLT_mono (C := C)
            (show (1 : ℕ∞) ≤ ((1 + 1 : ℕ) : ℕ∞) by norm_cast)) :=
        TopPair.hom_ext_of_fst _ (TopCat.Hom.preimagePairMap_fst f hf _).symm
      have hΦ0_tot : φP0 = prePair (1 : ℕ∞) ⊤ le_top :=
        TopPair.hom_ext_of_fst _ (TopCat.Hom.preimagePairMap_fst f hf _).symm
      have hfOuter_iso : IsIso fOuter := by
        change IsIso (TopPair.singularHomologyMap (TopTriple.outerPair.map Φ0) Z (r + 2))
        rw [hΦ0_out]
        exact hRelTop1 (r + 2) le_rfl
      have hfInner_iso : IsIso fInner := by
        change IsIso (TopPair.singularHomologyMap (TopTriple.innerPair.map Φ0) Z (r + 1))
        rw [hΦ0_in]
        exact hStageIso (r + 1) ih 1 (r + 1) (by omega)
      have hTot1_iso : IsIso (TopPair.singularHomologyMap φP0 Z (r + 1)) := by
        rw [hΦ0_tot]
        exact hRelTop0_deg (r + 1) le_rfl
      have hNatδtr : δtr ≫ fInner = fOuter ≫ δtr' :=
        TopTriple.singularHomologyδ_naturality Φ0 Z (r + 2) (r + 1) rfl
      let πOut := TopPair.singularHomologyMap (TopTriple.totalToOuter.app T0) Z (r + 2)
      let πOut' := TopPair.singularHomologyMap (TopTriple.totalToOuter.app T0') Z (r + 2)
      let jIn := TopPair.singularHomologyMap (TopTriple.innerToTotal.app T0) Z (r + 2)
      let jIn' := TopPair.singularHomologyMap (TopTriple.innerToTotal.app T0') Z (r + 2)
      have hδ1Zero : (TopTriple.innerPair.obj T0).singularHomologyδ Z (r + 2) (r + 1) rfl = 0 :=
        singularHomologyδ_preimageSkeletonPair_one_eq_zero hp hTriv (r + 1)
      have hδ1Zero' : (TopTriple.innerPair.obj T0').singularHomologyδ Z (r + 2) (r + 1) rfl = 0 :=
        singularHomologyδ_preimageSkeletonPair_one_eq_zero hp' hTriv' (r + 1)
      have hjδZero : jIn ≫ P0.singularHomologyδ Z (r + 2) (r + 1) rfl = 0 := by
        have hnat := TopPair.singularHomologyδ_naturality Z
          (TopTriple.innerToTotal.app T0) (r + 2) (r + 1) rfl
        exact hnat.symm.trans ((congrArg (· ≫ _) hδ1Zero).trans Limits.zero_comp)
      have hjδZero' : jIn' ≫ P0'.singularHomologyδ Z (r + 2) (r + 1) rfl = 0 := by
        have hnat := TopPair.singularHomologyδ_naturality Z
          (TopTriple.innerToTotal.app T0') (r + 2) (r + 1) rfl
        exact hnat.symm.trans ((congrArg (· ≫ _) hδ1Zero').trans Limits.zero_comp)
      have hSqπOut : πOut ≫ fOuter = TopPair.singularHomologyMap φP0 Z (r + 2) ≫ πOut' := by
        rw [← TopPair.singularHomologyMap_comp, ← TopPair.singularHomologyMap_comp]
        exact congrArg (fun m ↦ TopPair.singularHomologyMap m Z (r + 2))
          (TopTriple.totalToOuter.naturality Φ0).symm
      have hSndIso : IsIso ((H (r + 1)).map (TopPair.Hom.snd φP0)) :=
        ker_descent_five_lemma_isIso
          (P0.singularHomologyπ Z (r + 2)) (P0.singularHomologyδ Z (r + 2) (r + 1) rfl)
          ((H (r + 1)).map P0.map) (P0.singularHomologyπ Z (r + 1)) jIn πOut δtr
          (P0'.singularHomologyπ Z (r + 2)) (P0'.singularHomologyδ Z (r + 2) (r + 1) rfl)
          ((H (r + 1)).map P0'.map) (P0'.singularHomologyπ Z (r + 1)) jIn' πOut' δtr'
          ((H (r + 2)).map (TopPair.Hom.fst φP0)) ((H (r + 1)).map (TopPair.Hom.fst φP0))
          ((H (r + 1)).map (TopPair.Hom.snd φP0)) (TopPair.singularHomologyMap φP0 Z (r + 2))
          fOuter fInner (TopPair.singularHomologyMap φP0 Z (r + 1))
          (T0.singularHomologyMap_innerToTotal_comp_totalToOuter Z (r + 2))
          (T0.comp_singularHomologyδ Z (r + 2) (r + 1) rfl) hjδZero
          (P0.singularHomologyπ_comp_singularHomologyδ Z (r + 2) (r + 1) rfl)
          (P0.singularHomologyδ_comp Z (r + 2) (r + 1) rfl)
          (P0.homologyMap_comp_singularHomologyπ Z (r + 1))
          (T0'.singularHomologyMap_innerToTotal_comp_totalToOuter Z (r + 2))
          (T0'.comp_singularHomologyδ Z (r + 2) (r + 1) rfl) hjδZero'
          (P0'.singularHomologyπ_comp_singularHomologyδ Z (r + 2) (r + 1) rfl)
          (P0'.singularHomologyδ_comp Z (r + 2) (r + 1) rfl)
          (P0'.homologyMap_comp_singularHomologyπ Z (r + 1))
          (T0.singularHomology_exact_total Z (r + 2))
          (T0.singularHomology_exact_outer Z (r + 2) (r + 1) rfl)
          (P0.singularHomology_exact_subspace Z (r + 2) (r + 1) rfl)
          (P0.singularHomology_exact_space Z (r + 1))
          (T0'.singularHomology_exact_total Z (r + 2))
          (T0'.singularHomology_exact_outer Z (r + 2) (r + 1) rfl)
          (P0'.singularHomology_exact_relative Z (r + 2) (r + 1) rfl)
          (P0'.singularHomology_exact_subspace Z (r + 2) (r + 1) rfl)
          (TopPair.singularHomologyπ_naturality φP0 Z (r + 2)) hSqπOut hNatδtr
          (TopPair.singularHomologyδ_naturality Z φP0 (r + 2) (r + 1) rfl)
          ((Functor.map_comp (H (r + 1)) _ _).symm.trans
            ((congrArg (H (r + 1)).map (TopPair.Hom.w φP0).symm).trans
              (Functor.map_comp (H (r + 1)) _ _)))
          (TopPair.singularHomologyπ_naturality φP0 Z (r + 1)).symm
          (hP0_fst_iso (r + 2)) (hP0_fst_iso (r + 1)) hfOuter_iso hfInner_iso hTot1_iso
      let eFib (X : TopCat.{0}) (rMap : X ⟶ B) :
          rMap.fiber b₀ ≅
            TopCat.of (rMap ⁻¹' (Topology.RelCWComplex.skeletonLT C 1 : Set B)) :=
        TopCat.isoOfHomeo
          { toFun x := ⟨x.1, by
              change x.1 ∈ rMap ⁻¹' (Topology.RelCWComplex.skeletonLT (univ : Set B) 1 : Set B)
              rw [Set.mem_preimage, skeletonLT_one_cellularClassifyingSpace R]
              exact x.2⟩
            invFun x := ⟨x.1, by
              let y : X := x.1
              have hy : rMap y ∈ (Topology.RelCWComplex.skeletonLT (univ : Set B) 1 : Set B) := x.2
              rw [skeletonLT_one_cellularClassifyingSpace R] at hy
              exact hy⟩
            left_inv _ := rfl
            right_inv _ := rfl
            continuous_toFun := by fun_prop
            continuous_invFun := by fun_prop }
      have hFibEq : sq.fiberMap b₀ ≫ (eFib E' p').hom =
          (eFib E p).hom ≫ TopPair.Hom.snd φP0 := by
        ext x
        exact (sq.fiberMap_apply_coe b₀ x).trans
          (f.coe_preimageMap_apply hf _ ((eFib E p).hom x)).symm
      have hIsoE' : IsIso ((H (r + 1)).map (eFib E' p').hom) :=
        Functor.map_isIso (H (r + 1)) (eFib E' p').hom
      have hMapEq : (H (r + 1)).map (sq.fiberMap b₀) =
          (H (r + 1)).map (eFib E p).hom ≫ ((H (r + 1)).map (TopPair.Hom.snd φP0) ≫
            @inv _ _ _ _ ((H (r + 1)).map (eFib E' p').hom) hIsoE') := by
        have h : (H (r + 1)).map (sq.fiberMap b₀) ≫ (H (r + 1)).map (eFib E' p').hom =
            (H (r + 1)).map (eFib E p).hom ≫ (H (r + 1)).map (TopPair.Hom.snd φP0) :=
          (Functor.map_comp (H (r + 1)) _ _).symm.trans
            ((congrArg (H (r + 1)).map hFibEq).trans (Functor.map_comp (H (r + 1)) _ _))
        have hInv : (H (r + 1)).map (eFib E' p').hom ≫
            @inv _ _ _ _ ((H (r + 1)).map (eFib E' p').hom) hIsoE' = 𝟙 _ :=
          @IsIso.hom_inv_id _ _ _ _ _ hIsoE'
        exact (Category.comp_id _).symm.trans
          ((congrArg ((H (r + 1)).map (sq.fiberMap b₀) ≫ ·) hInv.symm).trans
            ((Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ _) h).trans (Category.assoc _ _ _))))
      rw [hMapEq]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _
        (Functor.map_isIso (H (r + 1)) (eFib E p).hom)
        (@IsIso.comp_isIso _ _ _ _ _ _ _ hSndIso (@IsIso.inv_isIso _ _ _ _ _ hIsoE'))

/-- **H-Space Homological Whitehead Theorem**: a continuous map `f : X ⟶ Y` between path-connected
H-spaces of CW type that induces isomorphisms on integral singular homology `H_n(-; ℤ)` for all
`n : ℕ` is a weak homotopy equivalence (`\label{thm:hw-hspace-whitehead}`). -/
theorem isWeakHomotopyEquivalence_of_isIso_singularHomology_of_hSpace
    {X Y : TopCat.{0}} [PathConnectedSpace X] [PathConnectedSpace Y]
    [HSpace X] [HSpace Y] [TauCeti.CWType X] [TauCeti.CWType Y]
    (f : X ⟶ Y)
    (hInt : ∀ n : ℕ, IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ ℤ)).map f)) :
    f.hom.IsWeakHomotopyEquivalence := by
  obtain ⟨ZX, _, _, CX, _, ⟨eX⟩⟩ := (inferInstance : TauCeti.CWType X).exists_homotopyEquiv
  obtain ⟨ZY, _, _, CY, _, ⟨eY⟩⟩ := (inferInstance : TauCeti.CWType Y).exists_homotopyEquiv
  have : PathConnectedSpace CX :=
    eX.isWeakHomotopyEquivalence.pathConnectedSpace_iff.mp inferInstance
  have : PathConnectedSpace CY :=
    eY.isWeakHomotopyEquivalence.pathConnectedSpace_iff.mp inferInstance
  have : LocallyPathConnectedSpace CX := inferInstance
  have : LocallyPathConnectedSpace CY := inferInstance
  let HX : FreeHSpace CX := freeHSpaceOfHSpace eX
  let HY : FreeHSpace CY := freeHSpaceOfHSpace eY
  let fC : TopCat.of CX ⟶ TopCat.of CY := TopCat.ofHom ((eY.toFun.comp f.hom).comp eX.invFun)
  have hIntC : ∀ n : ℕ, IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ ℤ)).map fC) := fun n ↦ by
    have := hInt n
    have : IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom eX.invFun)) :=
      eX.symm.isWeakHomotopyEquivalence.isIso_singularHomologyMap (ModuleCat.of ℤ ℤ) n
    have : IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom eY.toFun)) :=
      eY.isWeakHomotopyEquivalence.isIso_singularHomologyMap (ModuleCat.of ℤ ℤ) n
    have hfC : fC = TopCat.ofHom eX.invFun ≫ f ≫ TopCat.ofHom eY.toFun := rfl
    rw [hfC, Functor.map_comp, Functor.map_comp]
    infer_instance
  have hcommCX : ∀ a b : FundamentalGroup CX HX.e, a * b = b * a := by
    let ePi := (eX.fundamentalGroupMulEquiv HSpace.e).trans
      (FundamentalGroup.fundamentalGroupMulEquivOfPath
        (PathConnectedSpace.somePath (eX.toFun HSpace.e) HX.e))
    intro a b
    obtain ⟨a', rfl⟩ := ePi.surjective a
    obtain ⟨b', rfl⟩ := ePi.surjective b
    rw [← map_mul, ← map_mul, fundamentalGroup_comm_of_hSpace a' b']
  have hcommCY : ∀ a b : FundamentalGroup CY HY.e, a * b = b * a := by
    let ePi := (eY.fundamentalGroupMulEquiv HSpace.e).trans
      (FundamentalGroup.fundamentalGroupMulEquivOfPath
        (PathConnectedSpace.somePath (eY.toFun HSpace.e) HY.e))
    intro a b
    obtain ⟨a', rfl⟩ := ePi.surjective a
    obtain ⟨b', rfl⟩ := ePi.surjective b
    rw [← map_mul, ← map_mul, fundamentalGroup_comm_of_hSpace a' b']
  have hBijPi1 : Function.Bijective (FundamentalGroup.map fC.hom HX.e) := by
    have hBijH1 : Function.Bijective
        (HomologicalComplex.homologyMap ((singularChains ℤ).map fC) 1).hom :=
      (ConcreteCategory.isIso_iff_bijective _).1 (hIntC 1)
    have hEq : (fun a : Additive (Group.Abelianization (FundamentalGroup CX HX.e)) ↦
        Additive.ofMul (Group.Abelianization.map (FundamentalGroup.map fC.hom HX.e) a.toMul)) =
        (TauCeti.HurewiczOne.hurewiczHomologyAddEquiv (X := TopCat.of CY) (fC HX.e)).symm ∘
          (HomologicalComplex.homologyMap ((singularChains ℤ).map fC) 1).hom ∘
          (TauCeti.HurewiczOne.hurewiczHomologyAddEquiv (X := TopCat.of CX) HX.e) := by
      funext a
      simp only [Function.comp_apply]
      rw [TauCeti.HurewiczOne.homologyMap_hurewiczHomologyAddEquiv, AddEquiv.symm_apply_apply]
    have hBijAdd : Function.Bijective
        (fun a : Additive (Group.Abelianization (FundamentalGroup CX HX.e)) ↦
          Additive.ofMul
            (Group.Abelianization.map (FundamentalGroup.map fC.hom HX.e) a.toMul)) := by
      rw [hEq]
      exact (TauCeti.HurewiczOne.hurewiczHomologyAddEquiv (X := TopCat.of CY)
        (fC HX.e)).symm.bijective.comp
        (hBijH1.comp
          (TauCeti.HurewiczOne.hurewiczHomologyAddEquiv (X := TopCat.of CX) HX.e).bijective)
    have hBijAb : Function.Bijective
        (Group.Abelianization.map (FundamentalGroup.map fC.hom HX.e)) :=
      Additive.toMul.bijective.comp (hBijAdd.comp Additive.ofMul.bijective)
    have hcommfC : ∀ a b : FundamentalGroup CY (fC HX.e), a * b = b * a := by
      let γ := PathConnectedSpace.somePath HY.e (fC HX.e)
      let eγ := FundamentalGroup.fundamentalGroupMulEquivOfPath γ
      intro a b
      obtain ⟨a', rfl⟩ := eγ.surjective a
      obtain ⟨b', rfl⟩ := eγ.surjective b
      rw [← map_mul, ← map_mul, hcommCY a' b']
    have hAbX := bijective_abelianization_of_comm hcommCX
    have hAbY := bijective_abelianization_of_comm hcommfC
    have hnat : (Group.Abelianization.of (G := FundamentalGroup CY (fC HX.e))) ∘
        (FundamentalGroup.map fC.hom HX.e) =
        (Group.Abelianization.map (FundamentalGroup.map fC.hom HX.e)) ∘
          (Group.Abelianization.of (G := FundamentalGroup CX HX.e)) := by
      funext a
      exact (Group.Abelianization.map_of _ a).symm
    have hcompBij : Function.Bijective
        ((Group.Abelianization.of (G := FundamentalGroup CY (fC HX.e))) ∘
          (FundamentalGroup.map fC.hom HX.e)) := by
      rw [hnat]
      exact hBijAb.comp hAbX
    exact (Function.Bijective.of_comp_iff' hAbY _).1 hcompBij
  let cY : CY := fC HX.e
  have hcommCY_cY : ∀ a b : FundamentalGroup CY cY, a * b = b * a := by
    let γ := PathConnectedSpace.somePath HY.e cY
    let eγ := FundamentalGroup.fundamentalGroupMulEquivOfPath γ
    intro a b
    obtain ⟨a', rfl⟩ := eγ.surjective a
    obtain ⟨b', rfl⟩ := eγ.surjective b
    rw [← map_mul, ← map_mul, hcommCY a' b']
  obtain ⟨R, _, _, hB_K1⟩ :=
    exists_isEilenbergMacLaneSpaceOne_cellularClassifyingSpace (FundamentalGroup CY cY)
  let B := cellularClassifyingSpace R
  let b₀ := cellularClassifyingSpaceBasepoint R
  let K := killHomotopyGroups 2 (TopCat.of CY) cY
  let k₀ : K := killHomotopyGroupsIncl 2 (TopCat.of CY) cY cY
  have hK_K1 := isEilenbergMacLaneSpaceOne_killHomotopyGroups (TopCat.of CY) cY
  let eB : FundamentalGroup B b₀ ≃* FundamentalGroup CY cY :=
    hB_K1.nonempty_fundamentalGroupMulEquiv.some
  let eK : FundamentalGroup K k₀ ≃* FundamentalGroup CY cY :=
    (killHomotopyGroupsFundamentalGroupMulEquiv 2 (TopCat.of CY) cY one_lt_two).symm
  obtain ⟨w, hwk₀, hwPi1⟩ := exists_mapOfEq_cellularClassifyingSpace R
    (fun k hk ↦ subsingleton_homotopyGroup_killHomotopyGroups 2 (TopCat.of CY) cY hk)
    (eK.symm.toMonoidHom.comp eB.toMonoidHom)
  have hwWE : w.IsWeakHomotopyEquivalence :=
    (hB_K1.isAspherical.isWeakHomotopyEquivalence_iff hK_K1.isAspherical hwk₀).2
      (hwPi1 ▸ (eB.trans eK.symm).bijective)
  have : TauCeti.CWType CY := TauCeti.CWType.of_cwComplex CY
  obtain ⟨αY, hαY⟩ := hwWE.exists_comp_homotopic (killHomotopyGroupsIncl 2 (TopCat.of CY) cY).hom
  obtain ⟨Hα⟩ := hαY
  have hαY_bij : Function.Bijective (FundamentalGroup.map αY cY) := by
    have hcomp_we : Function.Bijective (FundamentalGroup.map (w.comp αY) cY) := by
      have hInclEq : ⇑(FundamentalGroup.mapOfEq (killHomotopyGroupsIncl 2 (TopCat.of CY) cY).hom
          rfl) = ⇑(killHomotopyGroupsFundamentalGroupMulEquiv 2 (TopCat.of CY) cY one_lt_two) :=
        funext fun g ↦ (killHomotopyGroupsFundamentalGroupMulEquiv_apply 2 (TopCat.of CY) cY
          one_lt_two g).symm
      have hIncl1 : Function.Bijective (HomotopyGroup.map (N := Fin 1)
          (killHomotopyGroupsIncl 2 (TopCat.of CY) cY).hom (x := cY) rfl) := by
        rw [HomotopyGroup.bijective_map_iff_bijective_mapOfEq, hInclEq]
        exact (killHomotopyGroupsFundamentalGroupMulEquiv 2 (TopCat.of CY) cY one_lt_two).bijective
      have hWA1 :
          Function.Bijective (HomotopyGroup.map (N := Fin 1) (w.comp αY) (x := cY) rfl) := by
        rw [HomotopyGroup.map_eq_homotopyGroupEquivOfPath_comp_of_homotopy Hα.symm]
        exact (Equiv.bijective _).comp hIncl1
      rw [← FundamentalGroup.mapOfEq_rfl]
      exact (HomotopyGroup.bijective_map_iff_bijective_mapOfEq _ rfl).mp hWA1
    have hwBij : Function.Bijective (FundamentalGroup.map w (αY cY)) :=
      FundamentalGroup.mapOfEq_rfl w ▸
        (HomotopyGroup.bijective_map_iff_bijective_mapOfEq w rfl).mp (hwWE.bijective 1 (αY cY))
    have hfac : ⇑(FundamentalGroup.map (w.comp αY) cY) =
        (FundamentalGroup.map w (αY cY)) ∘ (FundamentalGroup.map αY cY) := by
      funext a
      exact congrArg (fun φ : _ →* _ ↦ φ a) (FundamentalGroup.map_comp w αY cY)
    rw [hfac] at hcomp_we
    exact (Function.Bijective.of_comp_iff' hwBij _).1 hcomp_we
  let αX : C(CX, B) := αY.comp fC.hom
  have hαX_bij : Function.Bijective (FundamentalGroup.map αX HX.e) := by
    have hcomp : ⇑(FundamentalGroup.map αX HX.e) =
        (FundamentalGroup.map αY cY) ∘ (FundamentalGroup.map fC.hom HX.e) := by
      funext a
      exact congrArg (fun φ : _ →* _ ↦ φ a) (FundamentalGroup.map_comp αY fC.hom HX.e)
    rw [hcomp]
    exact hαY_bij.comp hBijPi1
  let HY' : FreeHSpace CY :=
    { hmul := HY.hmul
      e := cY
      hL := by
        let γ := PathConnectedSpace.somePath cY HY.e
        have h1 : (HY.hmul.comp ((ContinuousMap.const CY cY).prodMk
            (ContinuousMap.id CY))).Homotopic
            (HY.hmul.comp ((ContinuousMap.const CY HY.e).prodMk (ContinuousMap.id CY))) :=
          ⟨{ toFun q := HY.hmul (γ q.1, q.2)
             continuous_toFun := by fun_prop
             map_zero_left y := by simp [γ]
             map_one_left y := by simp [γ] }⟩
        exact (h1.trans ⟨HY.hL⟩).some
      hR := by
        let γ := PathConnectedSpace.somePath cY HY.e
        have h1 : (HY.hmul.comp ((ContinuousMap.id CY).prodMk
            (ContinuousMap.const CY cY))).Homotopic
            (HY.hmul.comp ((ContinuousMap.id CY).prodMk (ContinuousMap.const CY HY.e))) :=
          ⟨{ toFun q := HY.hmul (q.2, γ q.1)
             continuous_toFun := by fun_prop
             map_zero_left y := by simp [γ]
             map_one_left y := by simp [γ] }⟩
        exact (h1.trans ⟨HY.hR⟩).some }
  obtain ⟨hSC_FX, hTrivX⟩ :=
    mappingPath_fiber_simplyConnected_and_trivialMonodromy.{0} HX hcommCX αX hαX_bij
  obtain ⟨hSC_FY, hTrivY⟩ :=
    mappingPath_fiber_simplyConnected_and_trivialMonodromy.{0} HY' hcommCY_cY αY hαY_bij
  let EX : TopCat.{0} := TopCat.of (MappingPathSpace αX)
  let EY : TopCat.{0} := TopCat.of (MappingPathSpace αY)
  let pX : EX ⟶ B := TopCat.ofHom (MappingPathSpace.endpoint αX)
  let pY : EY ⟶ B := TopCat.ofHom (MappingPathSpace.endpoint αY)
  have hpX : TauCeti.TopCat.serreFibrations pX :=
    TauCeti.IsHurewiczFibration.mem_serreFibrations.{0, 0}
      (MappingPathSpace.isHurewiczFibration_endpoint.{0, 0, 0} αX)
  have hpY : TauCeti.TopCat.serreFibrations pY :=
    TauCeti.IsHurewiczFibration.mem_serreFibrations.{0, 0}
      (MappingPathSpace.isHurewiczFibration_endpoint.{0, 0, 0} αY)
  let fHat : EX ⟶ EY := TopCat.ofHom (MappingPathSpace.map fC.hom (ContinuousMap.id B) rfl)
  have hfHat_comp : fHat ≫ pY = pX :=
    TopCat.ext fun x ↦
      congrFun (congrArg DFunLike.coe
        (MappingPathSpace.endpoint_comp_map fC.hom (ContinuousMap.id B) rfl)) x
  let sq : CommSq fHat pX pY (𝟙 B) := CommSq.mk (hfHat_comp.trans (Category.comp_id pX).symm)
  have htoFunX : (MappingPathSpace.homotopyEquiv αX).toFun = MappingPathSpace.incl αX :=
    ContinuousMap.ext (MappingPathSpace.homotopyEquiv_apply αX)
  have htoFunY : (MappingPathSpace.homotopyEquiv αY).toFun = MappingPathSpace.incl αY :=
    ContinuousMap.ext (MappingPathSpace.homotopyEquiv_apply αY)
  have hInclX_WE : (MappingPathSpace.incl αX).IsWeakHomotopyEquivalence :=
    htoFunX ▸ (MappingPathSpace.homotopyEquiv αX).isWeakHomotopyEquivalence
  have hInclY_WE : (MappingPathSpace.incl αY).IsWeakHomotopyEquivalence :=
    htoFunY ▸ (MappingPathSpace.homotopyEquiv αY).isWeakHomotopyEquivalence
  have hTotHat : ∀ n : ℕ, IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ ℤ)).map fHat) := fun n ↦ by
    have hComm : TopCat.ofHom (MappingPathSpace.incl αX) ≫ fHat =
        fC ≫ TopCat.ofHom (MappingPathSpace.incl αY) :=
      TopCat.ext fun x ↦
        congrFun (congrArg DFunLike.coe
          (MappingPathSpace.map_comp_incl fC.hom (ContinuousMap.id B) rfl)) x
    have : IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom (MappingPathSpace.incl αX))) :=
      hInclX_WE.isIso_singularHomologyMap (ModuleCat.of ℤ ℤ) n
    have : IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom (MappingPathSpace.incl αY))) :=
      hInclY_WE.isIso_singularHomologyMap (ModuleCat.of ℤ ℤ) n
    have := hIntC n
    have hEq : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).map fHat =
        inv (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).map
          (TopCat.ofHom (MappingPathSpace.incl αX))) ≫
          ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).map fC ≫
          ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).map
            (TopCat.ofHom (MappingPathSpace.incl αY)) := by
      have h := congrArg ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).map
        hComm
      rw [Functor.map_comp, Functor.map_comp] at h
      simp [h]
    rw [hEq]
    infer_instance
  have : SimplyConnectedSpace (pX.fiber b₀) := hSC_FX
  have : SimplyConnectedSpace (pY.fiber b₀) := hSC_FY
  have : SimplyConnectedSpace (pY.fiber ((𝟙 B : B ⟶ B) b₀)) := hSC_FY
  have hFibIso0 := isIso_fiberMap_of_trivialMonodromy_cellularClassifyingSpace
    hpX hpY fHat hfHat_comp hTrivX hTrivY hTotHat
  have hFibWE0 : (sq.fiberMap b₀).hom.IsWeakHomotopyEquivalence := by
    rw [ContinuousMap.isWeakHomotopyEquivalence_iff_singularHomologyMap_int]
    intro k
    exact (ConcreteCategory.isIso_iff_bijective _).mp (hFibIso0 k)
  have hFibWE : ∀ b : B, (sq.fiberMap b).hom.IsWeakHomotopyEquivalence := fun b ↦ by
    let γ : Path b₀ b := PathConnectedSpace.somePath b₀ b
    let ΛX := MappingPathSpace.endpointLiftingFunction αX
    let ΛY := MappingPathSpace.endpointLiftingFunction αY
    have hTrX_we : (ΛX.transport γ).IsWeakHomotopyEquivalence :=
      ContinuousMap.HomotopyEquiv.isWeakHomotopyEquivalence
        { toFun := ΛX.transport γ
          invFun := ΛX.transport γ.symm
          left_inv := (ΛX.transport_trans_homotopic γ γ.symm).symm.trans
            ((ΛX.transport_homotopic (Path.Homotopic.trans_symm γ)).trans
              (ΛX.transport_refl_homotopic b₀))
          right_inv := (ΛX.transport_trans_homotopic γ.symm γ).symm.trans
            ((ΛX.transport_homotopic (Path.Homotopic.symm_trans γ)).trans
              (ΛX.transport_refl_homotopic b)) }
    have hTrY_we : (ΛY.transport γ).IsWeakHomotopyEquivalence :=
      ContinuousMap.HomotopyEquiv.isWeakHomotopyEquivalence
        { toFun := ΛY.transport γ
          invFun := ΛY.transport γ.symm
          left_inv := (ΛY.transport_trans_homotopic γ γ.symm).symm.trans
            ((ΛY.transport_homotopic (Path.Homotopic.trans_symm γ)).trans
              (ΛY.transport_refl_homotopic b₀))
          right_inv := (ΛY.transport_trans_homotopic γ.symm γ).symm.trans
            ((ΛY.transport_homotopic (Path.Homotopic.symm_trans γ)).trans
              (ΛY.transport_refl_homotopic b)) }
    have hHomot := ΛY.transport_comp_homotopic ΛX (g := fHat.hom) (f := ContinuousMap.id B)
      (fun x ↦ congrFun (congrArg DFunLike.coe
        (MappingPathSpace.endpoint_comp_map fC.hom (ContinuousMap.id B) rfl)) x) γ
      (g₀ := (sq.fiberMap b₀).hom) (g₁ := (sq.fiberMap b).hom)
      (fun x ↦ sq.fiberMap_apply_coe b₀ x) (fun x ↦ sq.fiberMap_apply_coe b x)
    have hγid : γ.map (ContinuousMap.id B).continuous = γ := Path.ext (funext fun _ ↦ rfl)
    rw [hγid] at hHomot
    have hCompWE := (hTrY_we.comp hFibWE0).of_homotopic hHomot
    exact hTrX_we.of_precomp hCompWE
  have hfHat_WE : fHat.hom.IsWeakHomotopyEquivalence :=
    TauCeti.TopCat.isWeakHomotopyEquivalence_of_commSq hpX hpY sq
      ContinuousMap.IsWeakHomotopyEquivalence.id hFibWE
  have hfC_WE : fC.hom.IsWeakHomotopyEquivalence := by
    have hComm : fHat.hom.comp (MappingPathSpace.incl αX) =
        (MappingPathSpace.incl αY).comp fC.hom :=
      MappingPathSpace.map_comp_incl fC.hom (ContinuousMap.id B) rfl
    have h1 : ((MappingPathSpace.incl αY).comp fC.hom).IsWeakHomotopyEquivalence := by
      rw [← hComm]
      exact hfHat_WE.comp hInclX_WE
    exact hInclY_WE.of_postcomp h1
  have h1 : ((eY.toFun.comp f.hom).comp eX.invFun).IsWeakHomotopyEquivalence := hfC_WE
  have h2 : (eY.toFun.comp f.hom).IsWeakHomotopyEquivalence :=
    eX.symm.isWeakHomotopyEquivalence.of_precomp h1
  exact eY.isWeakHomotopyEquivalence.of_postcomp h2

/-- **Homotopy-Group Isomorphism from H-Space Integral Homology Equivalence**: for every `m ≥ 1`
and basepoint `x₀ : X`, `f` induces a group isomorphism `π_m(X, x₀) ≃* π_m(Y, f x₀)`
(`\label{cor:hw-pi-iso}`). -/
def homotopyGroupMulEquivOfHSpaceIntegralHomologyEquiv
    {X Y : TopCat.{0}} [PathConnectedSpace X] [PathConnectedSpace Y]
    [HSpace X] [HSpace Y] [TauCeti.CWType X] [TauCeti.CWType Y]
    (f : X ⟶ Y)
    (hInt : ∀ n : ℕ, IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ ℤ)).map f))
    (m : ℕ) (x₀ : X) :
    π_ (m + 1) X x₀ ≃* π_ (m + 1) Y (f x₀) :=
  MulEquiv.ofBijective (HomotopyGroup.mapHom (N := Fin (m + 1)) f.hom rfl)
    ((isWeakHomotopyEquivalence_of_isIso_singularHomology_of_hSpace f
      hInt).bijective (m + 1) x₀)

/-- **Homotopy Equivalence from H-Space Integral Homology Equivalence**: upgrades `f : X ⟶ Y`
between connected H-spaces of CW type to a homotopy equivalence `X ≃ₕ Y` with forward map `f.hom`
(`\label{cor:hw-pi-iso}`). -/
def homotopyEquivOfHSpaceIntegralHomologyEquiv
    {X Y : TopCat.{0}} [PathConnectedSpace X] [PathConnectedSpace Y]
    [HSpace X] [HSpace Y] [TauCeti.CWType X] [TauCeti.CWType Y]
    (f : X ⟶ Y)
    (hInt : ∀ n : ℕ, IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ ℤ)).map f)) :
    X ≃ₕ Y :=
  (isWeakHomotopyEquivalence_of_isIso_singularHomology_of_hSpace f hInt).homotopyEquiv

@[simp] theorem homotopyEquivOfHSpaceIntegralHomologyEquiv_toFun
    {X Y : TopCat.{0}} [PathConnectedSpace X] [PathConnectedSpace Y]
    [HSpace X] [HSpace Y] [TauCeti.CWType X] [TauCeti.CWType Y]
    (f : X ⟶ Y)
    (hInt : ∀ n : ℕ, IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ ℤ)).map f)) :
    (homotopyEquivOfHSpaceIntegralHomologyEquiv f hInt).toFun = f.hom :=
  ContinuousMap.IsWeakHomotopyEquivalence.homotopyEquiv_toFun _

end SkeletalComparison

end PaperLib.Algebra.KTheory.QuillenFiniteField.HSpaceWhitehead
