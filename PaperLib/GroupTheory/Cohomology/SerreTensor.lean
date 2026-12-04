/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Homology.BoundedProjRes
public import PaperLib.Algebra.Homology.TrivialModule
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.GroupTheory.Torsion

import PaperLib.GroupTheory.Cohomology.KoszulSign
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Projective
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Group

/-!
# Serre's Tensor Induction for Bounded Projective Resolutions

This module proves Serre's multiplicative tensor-induction theorem for finite-index subgroups of
torsion-free groups: if `E` is a torsion-free group (`IsMulTorsionFree E`), `G ≤ E` is a subgroup
of finite index, `R` is a commutative ring, and `TrivMod R G` admits a bounded projective
`R[G]`-resolution of length `bound`, then `TrivMod R E` admits a bounded projective
`R[E]`-resolution of length `G.index * bound`. All results are proved under standard Lean axioms.

## Main results

* `PaperLib.GroupTheory.Cohomology.exists_bounded_proj_res`: Serre's tensor-induction theorem
  constructing a bounded projective `R[E]`-resolution of `TrivMod R E` of length `G.index * bound`.

## References

* J.-P. Serre, *Cohomologie des groupes discrets*, in *Prospects in Mathematics*, Annals of
  Mathematics Studies 70, Princeton University Press, 1971, pp. 77–169,
  DOI `10.1007/bfb0058710`.
* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Mathematics 87, Springer, 1982,
  Chapter VIII, DOI `10.1007/978-1-4684-9327-6`.
-/

namespace PaperLib.GroupTheory.Cohomology

universe u v

open PaperLib.Algebra.Homology
open LinearMap (comp_apply comp_assoc add_comp sub_comp id_comp zero_comp comp_zero range ker
  mem_ker mem_range_self id_apply)
open Finsupp (single linearCombination mapDomain)
open Function (update)

section CosetCocycle
private structure CosetData {E : Type v} [Group E] (G : Subgroup E) [G.FiniteIndex] where
  m : ℕ
  hm_eq : m = G.index
  hm_pos : 0 < m
  eQ : Fin m ≃ E ⧸ G
  heQ0 : eQ ⟨0, hm_pos⟩ = ((1 : E) : E ⧸ G)
  sec : Fin m → E
  hsec_q : ∀ j, (sec j : E ⧸ G) = eQ j
  hsec0 : sec ⟨0, hm_pos⟩ = 1
private noncomputable def mkCosetData {E : Type v} [Group E] (G : Subgroup E) [G.FiniteIndex] :
    CosetData G := by
  classical
  have : Finite (E ⧸ G) := Subgroup.finite_quotient_of_finiteIndex
  have hm_pos : 0 < G.index := Nat.card_pos
  let e0 : Fin G.index ≃ E ⧸ G :=
    (Finite.equivFinOfCardEq (show Nat.card (E ⧸ G) = G.index from rfl)).symm
  let j0 : Fin G.index := e0.symm ((1 : E) : E ⧸ G)
  let eQ : Fin G.index ≃ E ⧸ G := (Equiv.swap ⟨0, hm_pos⟩ j0).trans e0
  have heQ0 : eQ ⟨0, hm_pos⟩ = ((1 : E) : E ⧸ G) := by simp [eQ, j0]
  let sec : Fin G.index → E := fun j ↦
    if j = ⟨0, hm_pos⟩ then 1 else Classical.choose (QuotientGroup.mk_surjective (eQ j))
  have hsec_q : ∀ j, (sec j : E ⧸ G) = eQ j := fun j ↦ by
    dsimp only [sec]; split_ifs with hj
    · subst hj; exact heQ0.symm
    · exact Classical.choose_spec (QuotientGroup.mk_surjective (eQ j))
  exact ⟨G.index, rfl, hm_pos, eQ, heQ0, sec, hsec_q, by simp [sec]⟩
section CosetVars
variable {E : Type v} [Group E] {G : Subgroup E} [G.FiniteIndex]
private def cosetIdx (cd : CosetData G) (e : E) (j : Fin cd.m) : Fin cd.m :=
  cd.eQ.symm (e • cd.eQ j)
private theorem coset_mem_G (cd : CosetData G) (e : E) (j : Fin cd.m) :
    (cd.sec (cosetIdx cd e j))⁻¹ * (e * cd.sec j) ∈ G := by
  rw [← QuotientGroup.eq, cd.hsec_q, cosetIdx, cd.eQ.apply_symm_apply, ← cd.hsec_q]; rfl
private def cosetElem (cd : CosetData G) (e : E) (j : Fin cd.m) : G :=
  ⟨(cd.sec (cosetIdx cd e j))⁻¹ * (e * cd.sec j), coset_mem_G cd e j⟩
private theorem coset_eq (cd : CosetData G) (e : E) (j : Fin cd.m) :
    e * cd.sec j = cd.sec (cosetIdx cd e j) * (cosetElem cd e j : E) := by
  simp only [cosetElem, mul_inv_cancel_left]
private theorem sec_mul_inj (cd : CosetData G) {k l : Fin cd.m} {g h : G}
    (heq : cd.sec k * (g : E) = cd.sec l * (h : E)) : k = l ∧ g = h := by
  have hq : ((cd.sec k * (g : E) : E) : E ⧸ G) = ((cd.sec l * (h : E) : E) : E ⧸ G) :=
    congrArg (fun x : E ↦ (x : E ⧸ G)) heq
  rw [QuotientGroup.mk_mul_of_mem _ g.2, QuotientGroup.mk_mul_of_mem _ h.2,
    cd.hsec_q, cd.hsec_q] at hq
  have hkl : k = l := cd.eQ.injective hq; subst hkl
  exact ⟨rfl, Subtype.ext (mul_left_cancel heq)⟩
private theorem coset_one (cd : CosetData G) (j : Fin cd.m) :
    cosetIdx cd 1 j = j ∧ cosetElem cd 1 j = 1 :=
  sec_mul_inj cd (by simpa using (coset_eq cd 1 j).symm)
private theorem coset_mul (cd : CosetData G) (e₁ e₂ : E) (j : Fin cd.m) :
    cosetIdx cd (e₁ * e₂) j = cosetIdx cd e₁ (cosetIdx cd e₂ j) ∧
      cosetElem cd (e₁ * e₂) j = cosetElem cd e₁ (cosetIdx cd e₂ j) * cosetElem cd e₂ j :=
  sec_mul_inj cd (by
    rw [← coset_eq, mul_assoc, coset_eq cd e₂ j, ← mul_assoc, coset_eq cd e₁, mul_assoc,
      Subgroup.coe_mul])
private def cosetShift (cd : CosetData G) (e : E) : Equiv.Perm (Fin cd.m) where
  toFun := cosetIdx cd e; invFun := cosetIdx cd e⁻¹
  left_inv _ := by rw [← (coset_mul cd _ _ _).1, inv_mul_cancel, (coset_one cd _).1]
  right_inv _ := by rw [← (coset_mul cd _ _ _).1, mul_inv_cancel, (coset_one cd _).1]
private theorem cosetShift_one (cd : CosetData G) : cosetShift cd 1 = 1 :=
  Equiv.ext fun j ↦ (coset_one cd j).1
private theorem cosetShift_mul (cd : CosetData G) (e₁ e₂ : E) :
    cosetShift cd (e₁ * e₂) = cosetShift cd e₁ * cosetShift cd e₂ :=
  Equiv.ext fun j ↦ (coset_mul cd e₁ e₂ j).1
private theorem coset_of_mem_G (cd : CosetData G) (g : G) :
    cosetIdx cd (g : E) ⟨0, cd.hm_pos⟩ = ⟨0, cd.hm_pos⟩ ∧
      cosetElem cd (g : E) ⟨0, cd.hm_pos⟩ = g :=
  sec_mul_inj cd (by simpa [cd.hsec0] using (coset_eq cd (g : E) ⟨0, cd.hm_pos⟩).symm)
end CosetVars
end CosetCocycle
section CellHelpers
private theorem lhom_ext_one {R α M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {f g : (α →₀ R) →ₗ[R] M} (h : ∀ x, f (single x 1) = g (single x 1)) : f = g :=
  Finsupp.lhom_ext' fun x ↦ LinearMap.ext fun a ↦ by
    simp only [comp_apply, Finsupp.lsingle_apply]
    rw [show single x a = a • single x 1 by simp [Finsupp.smul_single], map_smul, map_smul, h]
private theorem mem_supp_sum {R α ι : Type*} [AddCommMonoid R] {s : Finset ι}
    {f : ι → α →₀ R} {a : α} (ha : a ∈ (∑ i ∈ s, f i).support) : ∃ i ∈ s, a ∈ (f i).support := by
  rw [Finsupp.mem_support_iff,
    show (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a from map_sum (Finsupp.applyAddHom (M := R) a) f s] at ha
  obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  exact ⟨i, hi, Finsupp.mem_support_iff.mpr hne⟩
private theorem mapDomain_fsum {R α β ι : Type*} [AddCommMonoid R] (f : α → β) (s : Finset ι)
    (g : ι → α →₀ R) : (∑ i ∈ s, g i).mapDomain f = ∑ i ∈ s, (g i).mapDomain f :=
  map_sum (Finsupp.mapDomain.addMonoidHom f) g s
private theorem lm_sum_comp {R M N P ι : Type*} [Semiring R] [AddCommMonoid M] [AddCommMonoid N]
    [AddCommMonoid P] [Module R M] [Module R N] [Module R P]
    (s : Finset ι) (f : ι → N →ₗ[R] P) (g : M →ₗ[R] N) :
    (∑ i ∈ s, f i).comp g = ∑ i ∈ s, (f i).comp g := by ext; simp
private theorem lm_comp_sum {R M N P ι : Type*} [Semiring R] [AddCommMonoid M] [AddCommMonoid N]
    [AddCommMonoid P] [Module R M] [Module R N] [Module R P]
    (f : N →ₗ[R] P) (s : Finset ι) (g : ι → M →ₗ[R] N) :
    f.comp (∑ i ∈ s, g i) = ∑ i ∈ s, f.comp (g i) := by ext; simp [map_sum]
private abbrev SCell {bound : ℕ} (G : Type v) (B : Fin (bound + 1) → Type (max u v)) :
    Type (max u v) := Σ i : Fin (bound + 1), G × B i
private abbrev CellMod {bound : ℕ} (R : Type u) [Zero R] (G : Type v)
    (B : Fin (bound + 1) → Type (max u v)) : Type (max u v) := SCell G B →₀ R
private abbrev TupleMod {bound : ℕ} (R : Type u) [Zero R] (G : Type v)
    (B : Fin (bound + 1) → Type (max u v)) (m : ℕ) : Type (max u v) := (Fin m → SCell G B) →₀ R
private def actCell {bound : ℕ} {G : Type v} [Mul G] {B : Fin (bound + 1) → Type (max u v)}
    (g : G) (c : SCell G B) : SCell G B := ⟨c.1, (g * c.2.1, c.2.2)⟩
private theorem actCell_one {bound : ℕ} {G : Type v} [Monoid G]
    {B : Fin (bound + 1) → Type (max u v)} (c : SCell G B) : actCell (1 : G) c = c := by
  rcases c; simp [actCell]
private theorem actCell_mul {bound : ℕ} {G : Type v} [Semigroup G]
    {B : Fin (bound + 1) → Type (max u v)} (g₁ g₂ : G) (c : SCell G B) :
    actCell (g₁ * g₂) c = actCell g₁ (actCell g₂ c) := by rcases c; simp [actCell, mul_assoc]
private theorem actCell_inv_mul {bound : ℕ} {G : Type v} [Group G]
    {B : Fin (bound + 1) → Type (max u v)} (g : G) (c : SCell G B) :
    actCell g⁻¹ (actCell g c) = c := by rw [← actCell_mul, inv_mul_cancel, actCell_one]
private theorem actCell_fst {bound : ℕ} {G : Type v} [Mul G]
    {B : Fin (bound + 1) → Type (max u v)} (g : G) (c : SCell G B) : (actCell g c).1 = c.1 := rfl
private theorem mapDom_eq {R α β : Type*} [AddCommMonoid R] (f : α → β)
    (hf : Function.Injective f) (v : α →₀ R) (a : α) : (v.mapDomain f) (f a) = v a := by
  rw [Finsupp.mapDomain_apply, Finsupp.sum, Finset.sum_eq_single a
    (fun b _ hb ↦ Finsupp.single_eq_of_ne (hf.ne hb).symm)
    fun ha ↦ by simp [Finsupp.notMem_support_iff.mp ha], Finsupp.single_eq_same]
end CellHelpers
section SerreProof
private theorem proj_finsupp_monoidAlgebra {R : Type u} [CommRing R] (G : Type v) [Monoid G]
    (ι : Type*) : Module.Projective R (ι →₀ MonoidAlgebra R G) :=
  Module.Projective.of_basis <| Finsupp.basis fun _ : ι ↦
    (Finsupp.basisSingleOne : Module.Basis G R (G →₀ R)).map
      (MonoidAlgebra.coeffLinearEquiv R : MonoidAlgebra R G ≃ₗ[R] (G →₀ R)).symm

private abbrev ResB {R' : Type*} [Ring R'] {M : Type*} [AddCommGroup M] [Module R' M]
    {bound : ℕ} (res : BoundedProjRes R' M bound) (i : Fin (bound + 1)) := res.C i.val

private structure SingleCellData {R : Type u} [CommRing R] (G : Type v) [Group G] {bound : ℕ}
    (res : BoundedProjRes (MonoidAlgebra R G) (TrivMod R G) bound) : Type (max u v + 1) where
  projCell : CellMod R G (ResB res) →ₗ[R] CellMod R G (ResB res)
  singleDiff : CellMod R G (ResB res) →ₗ[R] CellMod R G (ResB res)
  singleHomotopy : CellMod R G (ResB res) →ₗ[R] CellMod R G (ResB res)
  singleEta : CellMod R G (ResB res) →ₗ[R] CellMod R G (ResB res)
  εSingle : CellMod R G (ResB res) →ₗ[R] R
  u₀ : CellMod R G (ResB res)
  projCell_sq : projCell.comp projCell = projCell
  projCell_act : ∀ (g : G) (c : SCell G (ResB res)),
    projCell (single (actCell g c) 1) = (projCell (single c 1)).mapDomain (actCell g)
  projCell_supp_deg : ∀ (c c' : SCell G (ResB res)),
    c' ∈ (projCell (single c 1)).support → c'.1.val = c.1.val
  singleDiff_actCell : ∀ (g : G) (c : SCell G (ResB res)),
    singleDiff (single (actCell g c) 1) = (singleDiff (single c 1)).mapDomain (actCell g)
  singleDiff_supp_deg : ∀ (c c' : SCell G (ResB res)),
    c' ∈ (singleDiff (single c 1)).support → c'.1.val + 1 = c.1.val
  singleHomotopy_supp_deg : ∀ (c c' : SCell G (ResB res)),
    c' ∈ (singleHomotopy (single c 1)).support → c'.1.val = c.1.val + 1
  singleEta_supp_deg : ∀ (c c' : SCell G (ResB res)),
    c' ∈ (singleEta (single c 1)).support → c'.1.val = c.1.val
  projCell_comp_diff : projCell.comp singleDiff = singleDiff
  diff_comp_projCell : singleDiff.comp projCell = singleDiff
  projCell_comp_homotopy : projCell.comp singleHomotopy = singleHomotopy
  homotopy_comp_projCell : singleHomotopy.comp projCell = singleHomotopy
  projCell_comp_eta : projCell.comp singleEta = singleEta
  eta_comp_projCell : singleEta.comp projCell = singleEta
  singleDiff_sq : singleDiff.comp singleDiff = 0
  singleDiff_comp_eta : singleDiff.comp singleEta = 0
  singleEta_comp_diff : singleEta.comp singleDiff = 0
  singleEta_sq : singleEta.comp singleEta = singleEta
  single_homotopy_eq :
    singleDiff.comp singleHomotopy + singleHomotopy.comp singleDiff = projCell - singleEta
  εSingle_act : ∀ (g : G) (c : SCell G (ResB res)),
    εSingle (single (actCell g c) 1) = εSingle (single c 1)
  εSingle_diff : ∀ (c : SCell G (ResB res)), εSingle (singleDiff (single c 1)) = 0
  εSingle_pos_deg : ∀ (c : SCell G (ResB res)), 0 < c.1.val → εSingle (single c 1) = 0
  u₀_proj : projCell u₀ = u₀
  u₀_ε : εSingle u₀ = 1
  u₀_supp : ∀ c ∈ u₀.support, c.1 = ⟨0, Nat.zero_lt_succ bound⟩
  singleEta_proj_eq : ∀ (c : SCell G (ResB res)),
    singleEta (projCell (single c 1)) = εSingle (single c 1) • u₀

private abbrev ResSC (R : Type u) [Semiring R] (G : Type v) (M : Type (max u v)) :=
  RestrictScalars R (MonoidAlgebra R G) M

private noncomputable def gSmul {R : Type u} [CommRing R] {G : Type v} [Group G]
    {M : Type (max u v)} [AddCommGroup M] [Module (MonoidAlgebra R G) M] (g : G)
    (y : ResSC R G M) : ResSC R G M :=
  (RestrictScalars.addEquiv R (MonoidAlgebra R G) M).symm
    (MonoidAlgebra.single g (1 : R) • RestrictScalars.addEquiv R (MonoidAlgebra R G) M y)

private structure BaseHomotopyData {R : Type u} [CommRing R] (G : Type v) [Group G] {bound : ℕ}
    (res : BoundedProjRes (MonoidAlgebra R G) (TrivMod R G) bound) : Type (max u v + 1) where
  dBase : ∀ n, ResSC R G (res.C (n + 1)) →ₗ[R] ResSC R G (res.C n)
  εBase : ResSC R G (res.C 0) →ₗ[R] TrivMod R G
  η : TrivMod R G →ₗ[R] ResSC R G (res.C 0)
  s : ∀ n, ResSC R G (res.C n) →ₗ[R] ResSC R G (res.C (n + 1))
  hεη : εBase.comp η = LinearMap.id
  hds0 : (dBase 0).comp (s 0) + η.comp εBase = LinearMap.id
  hdss : ∀ n, (dBase (n + 1)).comp (s (n + 1)) + (s n).comp (dBase n) = LinearMap.id
  hεd0 : εBase.comp (dBase 0) = 0
  dBase_comp : ∀ n, (dBase n).comp (dBase (n + 1)) = 0
  dBase_gSmul : ∀ n (g : G) y, dBase n (gSmul g y) = gSmul g (dBase n y)
  εBase_gSmul : ∀ (g : G) y, (εBase (gSmul g y)).val = (εBase y).val

private noncomputable def mkBaseHomotopyData {R : Type u} [CommRing R] (G : Type v) [Group G]
    {bound : ℕ} (res : BoundedProjRes (MonoidAlgebra R G) (TrivMod R G) bound) :
    BaseHomotopyData G res := by
  classical
  let RG := MonoidAlgebra R G; let ae (n : ℕ) := RestrictScalars.addEquiv R RG (res.C n)
  have hProjBase : ∀ n, Module.Projective R (ResSC R G (res.C n)) := fun n ↦ by
    obtain ⟨s_res, hs_res⟩ := Module.projective_def.mp (res.instProj n)
    let eTo : ResSC R G (res.C n) →ₗ[R] (res.C n →₀ RG) :=
      { toFun := fun x ↦ s_res (ae n x), map_add' := fun _ _ ↦ by simp
        map_smul' := fun c x ↦ by
          change s_res ((algebraMap R RG c) • ae n x) = _; rw [map_smul, algebraMap_smul]; rfl }
    let eFrom : (res.C n →₀ RG) →ₗ[R] ResSC R G (res.C n) :=
      { toFun := fun w ↦ (ae n).symm (Finsupp.linearCombination RG id w)
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun c w ↦ by
          change (ae n).symm (Finsupp.linearCombination RG id (c • w)) = _
          rw [← algebraMap_smul RG c w, map_smul]; rfl }
    have hcomp : eFrom.comp eTo = LinearMap.id := LinearMap.ext fun x ↦ by
      change (ae n).symm (Finsupp.linearCombination RG id (s_res (ae n x))) = x
      rw [hs_res]; exact (ae n).symm_apply_apply x
    have : Module.Projective R (res.C n →₀ RG) := proj_finsupp_monoidAlgebra G (res.C n)
    exact Module.Projective.of_split eTo eFrom hcomp
  let dBase (n : ℕ) : ResSC R G (res.C (n + 1)) →ₗ[R] ResSC R G (res.C n) :=
    { toFun := fun x ↦ (ae n).symm (res.dC n (ae (n + 1) x)), map_add' := fun _ _ ↦ by simp
      map_smul' := fun c x ↦ by
        change (ae n).symm (res.dC n ((algebraMap R RG c) • ae (n + 1) x)) = _
        rw [map_smul]; rfl }
  let εBase : ResSC R G (res.C 0) →ₗ[R] TrivMod R G :=
    { toFun := fun x ↦ res.εC (ae 0 x), map_add' := fun _ _ ↦ by simp
      map_smul' := fun c x ↦ by
        change res.εC ((algebraMap R RG c) • ae 0 x) = _; rw [map_smul, algebraMap_smul]; rfl }
  have hε_surj : Function.Surjective εBase := fun y ↦
    let ⟨x, hx⟩ := res.hεC_surj y; ⟨(ae 0).symm x, by simpa [εBase] using hx⟩
  have hex0 : range (dBase 0) = ker εBase := by
    ext x; refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun hx ↦ ?_⟩
    · rw [← hy]; exact (SetLike.ext_iff.mp res.hexC0 _).mp ⟨_, rfl⟩
    · obtain ⟨y, hy⟩ := (SetLike.ext_iff.mp res.hexC0 (ae 0 x)).mpr hx
      exact ⟨(ae 1).symm y, (ae 0).injective (by simpa [dBase] using hy)⟩
  have hex : ∀ n, range (dBase (n + 1)) = ker (dBase n) := fun n ↦ by
    ext x; refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun hx ↦ ?_⟩
    · have hy0 : res.dC n (res.dC (n + 1) (ae (n + 2) y)) = 0 := by
        rw [← comp_apply, res.dC_comp_dC n, LinearMap.zero_apply]
      rw [← hy]; change (ae n).symm (res.dC n (res.dC (n + 1) (ae (n + 2) y))) = 0
      rw [hy0, map_zero]
    · have hx' : ae (n + 1) x ∈ ker (res.dC n) := by
        simpa [dBase] using congrArg (ae n) hx
      obtain ⟨y, hy⟩ := (SetLike.ext_iff.mp (res.hexCs n) _).mpr hx'
      exact ⟨(ae (n + 2)).symm y, (ae (n + 1)).injective (by simpa [dBase] using hy)⟩
  have hhom := @exists_contractingHomotopy_of_projective R (TrivMod R G) _ _ _ _
    (fun n ↦ ResSC R G (res.C n)) (fun n ↦ (inferInstance : AddCommGroup (ResSC R G (res.C n))))
    (fun n ↦ (inferInstance : Module R (ResSC R G (res.C n))))
    hProjBase dBase εBase hε_surj hex0 hex
  have hspec := Classical.choose_spec (Classical.choose_spec hhom)
  have hdBase_comp : ∀ n, (dBase n).comp (dBase (n + 1)) = 0 := fun n ↦ LinearMap.ext fun y ↦ by
    change (ae n).symm (res.dC n (res.dC (n + 1) (ae (n + 2) y))) = 0
    rw [← comp_apply, res.dC_comp_dC n, LinearMap.zero_apply, map_zero]
  have hdBase_gSmul : ∀ n (g : G) y, dBase n (gSmul g y) = gSmul g (dBase n y) := fun n g y ↦ by
    change (ae n).symm (res.dC n (MonoidAlgebra.single g (1 : R) • ae (n + 1) y)) = _
    rw [map_smul]; rfl
  have hεBase_gSmul : ∀ (g : G) y, (εBase (gSmul g y)).val = (εBase y).val := fun g y ↦ by
    change (res.εC (MonoidAlgebra.single g (1 : R) • ae 0 y)).val = _
    rw [map_smul, TrivMod.smul_val, PaperLib.MonoidAlgebra.augmentationHom_single, one_mul]; rfl
  exact ⟨dBase, εBase, Classical.choose hhom, Classical.choose (Classical.choose_spec hhom),
    hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2, hdBase_comp, hdBase_gSmul, hεBase_gSmul⟩

private structure DegCellData {R : Type u} [CommRing R] (G : Type v) [Group G] {bound : ℕ}
    (res : BoundedProjRes (MonoidAlgebra R G) (TrivMod R G) bound) : Type (max u v + 1) where
  embedDeg : ∀ i : Fin (bound + 1), ResSC R G (res.C i.val) →ₗ[R] CellMod R G (ResB res)
  projDeg : ∀ i : Fin (bound + 1), CellMod R G (ResB res) →ₗ[R] ResSC R G (res.C i.val)
  projDeg_embedDeg_self : ∀ (i : Fin (bound + 1)) (y : ResSC R G (res.C i.val)),
    projDeg i (embedDeg i y) = y
  projDeg_embedDeg_ne : ∀ {i j : Fin (bound + 1)}, j ≠ i →
    ∀ (y : ResSC R G (res.C j.val)), projDeg i (embedDeg j y) = 0
  embedDeg_supp : ∀ {i : Fin (bound + 1)} (y : ResSC R G (res.C i.val))
    {c : SCell G (ResB res)}, c ∈ (embedDeg i y).support → c.1 = i
  embedDeg_act : ∀ (i : Fin (bound + 1)) (g : G) (y : ResSC R G (res.C i.val)),
    embedDeg i (gSmul g y) = (embedDeg i y).mapDomain (actCell g)
  projDeg_act : ∀ (i : Fin (bound + 1)) (g : G) (x : CellMod R G (ResB res)),
    projDeg i (x.mapDomain (actCell g)) = gSmul g (projDeg i x)
  projDeg_single_ne : ∀ {i : Fin (bound + 1)} {c : SCell G (ResB res)},
    c.1 ≠ i → ∀ a : R, projDeg i (single c a) = 0

private noncomputable def mkDegCellData {R : Type u} [CommRing R] (G : Type v) [Group G]
    {bound : ℕ} (res : BoundedProjRes (MonoidAlgebra R G) (TrivMod R G) bound) :
    DegCellData G res := by
  classical
  let RG := MonoidAlgebra R G; let B (i : Fin (bound + 1)) : Type (max u v) := res.C i.val
  let FreeMod (i : Fin (bound + 1)) := B i →₀ RG
  let ι_res (i : Fin (bound + 1)) : res.C i.val →ₗ[RG] FreeMod i :=
    Classical.choose (Module.projective_def.mp (res.instProj i.val))
  let π_res (i : Fin (bound + 1)) : FreeMod i →ₗ[RG] res.C i.val := Finsupp.linearCombination RG id
  have hπι (i : Fin (bound + 1)) (x : res.C i.val) : π_res i (ι_res i x) = x :=
    Classical.choose_spec (Module.projective_def.mp (res.instProj i.val)) x
  let embedFree (i : Fin (bound + 1)) : FreeMod i →ₗ[R] CellMod R G B :=
    Finsupp.lsum R fun b ↦
      { toFun := fun r ↦ (MonoidAlgebra.coeffLinearEquiv R r).mapDomain fun g ↦ ⟨i, (g, b)⟩
        map_add' := fun _ _ ↦ by simp only [map_add, Finsupp.mapDomain_add]
        map_smul' := fun _ _ ↦ by simp only [map_smul, Finsupp.mapDomain_smul, RingHom.id_apply] }
  have embedFree_single (i : Fin (bound + 1)) (b : B i) (g : G) (a : R) :
      embedFree i (Finsupp.single b (MonoidAlgebra.single g a)) =
        single (⟨i, (g, b)⟩ : SCell G B) a := by
    dsimp only [embedFree]; rw [Finsupp.lsum_single]; dsimp
    rw [MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single, Finsupp.mapDomain_single]
  let projFree (i : Fin (bound + 1)) : CellMod R G B →ₗ[R] FreeMod i :=
    linearCombination R fun c : SCell G B ↦
      if h : c.1 = i then Finsupp.single (h ▸ c.2.2) (MonoidAlgebra.single c.2.1 (1 : R)) else 0
  have projFree_single (i : Fin (bound + 1)) (c : SCell G B) (a : R) :
      projFree i (single c a) =
        if h : c.1 = i then Finsupp.single (h ▸ c.2.2) (MonoidAlgebra.single c.2.1 a) else 0 := by
    simp only [projFree, Finsupp.linearCombination_single]; split_ifs with h
    · rw [Finsupp.smul_single, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    · simp
  have projFree_embedFree_self (i : Fin (bound + 1)) (x : FreeMod i) :
      projFree i (embedFree i x) = x := by
    induction x using Finsupp.induction_linear with
    | zero => simp | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
    | single b r => induction r using MonoidAlgebra.induction_linear with
      | zero => simp | add _ _ h₁ h₂ => rw [Finsupp.single_add, map_add, map_add, h₁, h₂]
      | single g a => rw [embedFree_single, projFree_single]; simp
  have projFree_embedFree_ne {i j : Fin (bound + 1)} (hij : j ≠ i) (x : FreeMod j) :
      projFree i (embedFree j x) = 0 := by
    induction x using Finsupp.induction_linear with
    | zero => simp | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂, add_zero]
    | single b r => induction r using MonoidAlgebra.induction_linear with
      | zero => simp | add _ _ h₁ h₂ => rw [Finsupp.single_add, map_add, map_add, h₁, h₂, add_zero]
      | single g a => rw [embedFree_single, projFree_single]; simp [hij]
  have embedFree_act (i : Fin (bound + 1)) (g : G) (x : FreeMod i) :
      embedFree i (MonoidAlgebra.single g (1 : R) • x) = (embedFree i x).mapDomain (actCell g) := by
    induction x using Finsupp.induction_linear with
    | zero => simp | add _ _ h₁ h₂ => rw [smul_add, map_add, map_add, Finsupp.mapDomain_add, h₁, h₂]
    | single b r => induction r using MonoidAlgebra.induction_linear with
      | zero => simp
      | add _ _ h₁ h₂ =>
        rw [Finsupp.single_add, smul_add, map_add, map_add, Finsupp.mapDomain_add, h₁, h₂]
      | single h a =>
        rw [Finsupp.smul_single, smul_eq_mul, MonoidAlgebra.single_mul_single, one_mul,
          embedFree_single, embedFree_single, Finsupp.mapDomain_single, actCell]
  have projFree_act (i : Fin (bound + 1)) (g : G) (x : CellMod R G B) :
      projFree i (x.mapDomain (actCell g)) = MonoidAlgebra.single g (1 : R) • projFree i x := by
    induction x using Finsupp.induction_linear with
    | zero => simp | add _ _ h₁ h₂ => rw [Finsupp.mapDomain_add, map_add, map_add, smul_add, h₁, h₂]
    | single c a =>
      rcases c with ⟨j, ⟨h, b⟩⟩
      rw [Finsupp.mapDomain_single, actCell, projFree_single, projFree_single]; split_ifs with hj
      · subst hj; rw [Finsupp.smul_single, smul_eq_mul, MonoidAlgebra.single_mul_single, one_mul]
      · simp
  let ι_toFree (i : Fin (bound + 1)) : ResSC R G (res.C i.val) →ₗ[R] FreeMod i :=
    { toFun := fun y ↦ ι_res i (RestrictScalars.addEquiv R RG (res.C i.val) y)
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun c y ↦ by
        change ι_res i ((algebraMap R RG c) • RestrictScalars.addEquiv R RG (res.C i.val) y) = _
        rw [map_smul, algebraMap_smul RG c]; rfl }
  let embedDeg (i : Fin (bound + 1)) : ResSC R G (res.C i.val) →ₗ[R] CellMod R G B :=
    (embedFree i).comp (ι_toFree i)
  let projDeg (i : Fin (bound + 1)) : CellMod R G B →ₗ[R] ResSC R G (res.C i.val) :=
    { toFun := fun x ↦ (RestrictScalars.addEquiv R RG (res.C i.val)).symm (π_res i (projFree i x))
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun c x ↦ by
        rw [LinearMap.map_smul]
        change (RestrictScalars.addEquiv R RG (res.C i.val)).symm (π_res i (c • projFree i x)) = _
        rw [← algebraMap_smul RG c (projFree i x), map_smul]; rfl }
  have projDeg_embedDeg_self (i : Fin (bound + 1)) (y : ResSC R G (res.C i.val)) :
      projDeg i (embedDeg i y) = y := by
    change (RestrictScalars.addEquiv R RG (res.C i.val)).symm
      (π_res i (projFree i (embedFree i (ι_res i (RestrictScalars.addEquiv R RG _ y))))) = y
    rw [projFree_embedFree_self, hπι]
    exact (RestrictScalars.addEquiv R RG (res.C i.val)).symm_apply_apply y
  have projDeg_embedDeg_ne {i j : Fin (bound + 1)} (hij : j ≠ i)
      (y : ResSC R G (res.C j.val)) : projDeg i (embedDeg j y) = 0 := by
    change (RestrictScalars.addEquiv R RG (res.C i.val)).symm
      (π_res i (projFree i (embedFree j (ι_res j (RestrictScalars.addEquiv R RG _ y))))) = 0
    rw [projFree_embedFree_ne hij, map_zero, map_zero]
  have embedDeg_supp {i : Fin (bound + 1)} (y : ResSC R G (res.C i.val))
      {c : SCell G B} (hc : c ∈ (embedDeg i y).support) : c.1 = i := by
    change c ∈ (embedFree i (ι_res i (RestrictScalars.addEquiv R RG _ y))).support at hc
    generalize ι_res i (RestrictScalars.addEquiv R RG _ y) = w at hc
    induction w using Finsupp.induction_linear with
    | zero => simp at hc
    | add u v h₁ h₂ =>
      rw [map_add] at hc; exact (Finset.mem_union.mp (Finsupp.support_add hc)).elim h₁ h₂
    | single b r => induction r using MonoidAlgebra.induction_linear with
      | zero => simp at hc
      | add r₁ r₂ h₁ h₂ =>
        rw [Finsupp.single_add, map_add] at hc
        exact (Finset.mem_union.mp (Finsupp.support_add hc)).elim h₁ h₂
      | single g a =>
        rw [embedFree_single] at hc; rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hc)]
  have embedDeg_act (i : Fin (bound + 1)) (g : G) (y : ResSC R G (res.C i.val)) :
      embedDeg i (gSmul g y) = (embedDeg i y).mapDomain (actCell g) := by
    change embedFree i (ι_res i (MonoidAlgebra.single g (1 : R) •
      RestrictScalars.addEquiv R RG _ y)) = (embedFree i _).mapDomain (actCell g)
    rw [map_smul, embedFree_act]; rfl
  have projDeg_act (i : Fin (bound + 1)) (g : G) (x : CellMod R G B) :
      projDeg i (x.mapDomain (actCell g)) = gSmul g (projDeg i x) := by
    change (RestrictScalars.addEquiv R RG (res.C i.val)).symm
      (π_res i (projFree i (x.mapDomain (actCell g)))) = _
    rw [projFree_act, map_smul]; rfl
  have projDeg_single_ne {i : Fin (bound + 1)} {c : SCell G B} (hc : c.1 ≠ i) (a : R) :
      projDeg i (single c a) = 0 := by
    change (RestrictScalars.addEquiv R RG (res.C i.val)).symm
      (π_res i (projFree i (single c a))) = 0
    rw [projFree_single, dite_eq_right_iff.mpr fun h ↦ absurd h hc, map_zero, map_zero]
  exact ⟨embedDeg, projDeg, projDeg_embedDeg_self, projDeg_embedDeg_ne, embedDeg_supp,
    embedDeg_act, projDeg_act, projDeg_single_ne⟩

private noncomputable def mkSingleCellData_of {R : Type u} [CommRing R] (G : Type v) [Group G]
    {bound : ℕ} (res : BoundedProjRes (MonoidAlgebra R G) (TrivMod R G) bound)
    (bh : BaseHomotopyData G res) (dc : DegCellData G res) : SingleCellData G res := by
  classical
  let B (i : Fin (bound + 1)) : Type (max u v) := res.C i.val
  let deg : SCell G B → ℕ := fun c ↦ c.1.val
  rcases bh with ⟨dBase, εBase, η, s, hεη, hds0, hdss, hεd0, dBase_comp, dBase_gSmul, εBase_gSmul⟩
  rcases dc with ⟨embedDeg, projDeg, projDeg_embedDeg_self, projDeg_embedDeg_ne, embedDeg_supp,
    embedDeg_act, projDeg_act, projDeg_single_ne⟩
  let projCell : CellMod R G B →ₗ[R] CellMod R G B :=
    ∑ i : Fin (bound + 1), (embedDeg i).comp (projDeg i)
  have projCell_embedDeg (i : Fin (bound + 1)) (y : ResSC R G (res.C i.val)) :
      projCell (embedDeg i y) = embedDeg i y := by
    simp only [projCell, LinearMap.sum_apply, comp_apply]
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [projDeg_embedDeg_ne hji.symm, map_zero])
      (by simp), projDeg_embedDeg_self]
  have projDeg_projCell (i : Fin (bound + 1)) : (projDeg i).comp projCell = projDeg i := by
    ext x; simp only [comp_apply, projCell, LinearMap.sum_apply, map_sum]
    rw [Finset.sum_eq_single i (fun j _ hji ↦ projDeg_embedDeg_ne hji _) (by simp),
      projDeg_embedDeg_self]
  have projCell_sq : projCell.comp projCell = projCell := LinearMap.ext fun x ↦ by
    rw [comp_apply, show projCell x = ∑ i : Fin (bound + 1), embedDeg i (projDeg i x) by
      simp [projCell], map_sum]
    rw [Finset.sum_congr rfl fun i _ ↦ projCell_embedDeg i _]
  have projCell_act (g : G) (c : SCell G B) :
      projCell (single (actCell g c) 1) = (projCell (single c 1)).mapDomain (actCell g) := by
    simp only [projCell, LinearMap.sum_apply, comp_apply, mapDomain_fsum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← Finsupp.mapDomain_single, projDeg_act, embedDeg_act]
  have projCell_supp_deg (c c' : SCell G B)
      (hc' : c' ∈ (projCell (single c 1)).support) : deg c' = deg c := by
    simp only [projCell, LinearMap.sum_apply, comp_apply] at hc'
    rcases mem_supp_sum hc' with ⟨i, _, hi⟩
    have hci : c.1 = i := by
      by_contra hne; rw [projDeg_single_ne hne, map_zero] at hi; simp at hi
    dsimp only [deg]; rw [embedDeg_supp _ hi, hci]
  let singleDiff : CellMod R G B →ₗ[R] CellMod R G B :=
    ∑ i : Fin bound, (embedDeg i.castSucc).comp ((dBase i.val).comp (projDeg i.succ))
  let singleHomotopy : CellMod R G B →ₗ[R] CellMod R G B :=
    ∑ i : Fin bound, (embedDeg i.succ).comp ((s i.val).comp (projDeg i.castSucc))
  let singleEta : CellMod R G B →ₗ[R] CellMod R G B :=
    (embedDeg ⟨0, Nat.zero_lt_succ bound⟩).comp
      (η.comp (εBase.comp (projDeg ⟨0, Nat.zero_lt_succ bound⟩)))
  have singleDiff_actCell (g : G) (c : SCell G B) :
      singleDiff (single (actCell g c) 1) = (singleDiff (single c 1)).mapDomain (actCell g) := by
    simp only [singleDiff, LinearMap.sum_apply, comp_apply, mapDomain_fsum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finsupp.mapDomain_single, projDeg_act, dBase_gSmul, embedDeg_act]
  have singleDiff_supp_deg (c c' : SCell G B)
      (hc' : c' ∈ (singleDiff (single c 1)).support) : deg c' + 1 = deg c := by
    simp only [singleDiff, LinearMap.sum_apply, comp_apply] at hc'
    rcases mem_supp_sum hc' with ⟨i, _, hi⟩
    have hci : c.1 = i.succ := by
      by_contra hne; rw [projDeg_single_ne hne, map_zero, map_zero] at hi; simp at hi
    dsimp only [deg]; rw [embedDeg_supp _ hi, hci]; rfl
  have singleHomotopy_supp_deg (c c' : SCell G B)
      (hc' : c' ∈ (singleHomotopy (single c 1)).support) : deg c' = deg c + 1 := by
    simp only [singleHomotopy, LinearMap.sum_apply, comp_apply] at hc'
    rcases mem_supp_sum hc' with ⟨i, _, hi⟩
    have hci : c.1 = i.castSucc := by
      by_contra hne; rw [projDeg_single_ne hne, map_zero, map_zero] at hi; simp at hi
    dsimp only [deg]; rw [embedDeg_supp _ hi, hci]; rfl
  have projCell_comp_diff : projCell.comp singleDiff = singleDiff := by
    simp only [singleDiff, lm_comp_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← comp_assoc, ← comp_assoc, show projCell.comp (embedDeg i.castSucc) =
      embedDeg i.castSucc from LinearMap.ext fun y ↦ projCell_embedDeg i.castSucc y, comp_assoc]
  have diff_comp_projCell : singleDiff.comp projCell = singleDiff := by
    simp only [singleDiff, lm_sum_comp]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [comp_assoc, comp_assoc, projDeg_projCell]
  have projCell_comp_homotopy : projCell.comp singleHomotopy = singleHomotopy := by
    simp only [singleHomotopy, lm_comp_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← comp_assoc, ← comp_assoc, show projCell.comp (embedDeg i.succ) =
      embedDeg i.succ from LinearMap.ext fun y ↦ projCell_embedDeg i.succ y, comp_assoc]
  have homotopy_comp_projCell : singleHomotopy.comp projCell = singleHomotopy := by
    simp only [singleHomotopy, lm_sum_comp]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [comp_assoc, comp_assoc, projDeg_projCell]
  have projCell_comp_eta : projCell.comp singleEta = singleEta := by
    rw [← comp_assoc]; congr 1
    exact LinearMap.ext fun y ↦ projCell_embedDeg ⟨0, Nat.zero_lt_succ bound⟩ y
  have eta_comp_projCell : singleEta.comp projCell = singleEta := by
    rw [comp_assoc, comp_assoc, comp_assoc, projDeg_projCell]
  have singleDiff_sq : singleDiff.comp singleDiff = 0 := lhom_ext_one fun c ↦ by
    simp only [singleDiff, comp_apply, LinearMap.sum_apply, map_sum, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hij : i.castSucc = j.succ
    · rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
      simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at hij; subst hij
      change embedDeg (⟨j, hj⟩ : Fin bound).castSucc
        (dBase j (projDeg ⟨j + 1, Nat.succ_lt_succ hj⟩
          (embedDeg ⟨j + 1, Nat.succ_lt_succ hj⟩ (dBase (j + 1) _)))) = 0
      rw [projDeg_embedDeg_self]; dsimp only
      rw [← comp_apply (f := dBase j), dBase_comp j, LinearMap.zero_apply, map_zero]
    · rw [projDeg_embedDeg_ne hij, map_zero, map_zero]
  have singleDiff_comp_eta : singleDiff.comp singleEta = 0 := lhom_ext_one fun c ↦ by
    simp only [singleDiff, singleEta, comp_apply, LinearMap.sum_apply, LinearMap.zero_apply]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [projDeg_embedDeg_ne (fun h ↦ Nat.succ_ne_zero i.val (congrArg Fin.val h).symm),
        map_zero, map_zero]
  have singleEta_comp_diff : singleEta.comp singleDiff = 0 := lhom_ext_one fun c ↦ by
    simp only [singleEta, singleDiff, comp_apply, LinearMap.sum_apply, map_sum,
      LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rcases i with ⟨_ | k, hk⟩
    · change embedDeg ⟨0, Nat.zero_lt_succ bound⟩ (η (εBase (projDeg ⟨0, Nat.zero_lt_succ bound⟩
        (embedDeg ⟨0, Nat.zero_lt_succ bound⟩ (dBase 0 (projDeg (⟨0, hk⟩ : Fin bound).succ
          (single c 1))))))) = 0
      rw [projDeg_embedDeg_self]; dsimp only
      rw [← comp_apply (f := εBase), hεd0, LinearMap.zero_apply, map_zero, map_zero]
    · rw [projDeg_embedDeg_ne (fun h ↦
        Nat.succ_ne_zero k (by simpa using (congrArg Fin.val h).symm)),
        map_zero, map_zero, map_zero]
  have single_homotopy_eq :
      singleDiff.comp singleHomotopy + singleHomotopy.comp singleDiff = projCell - singleEta := by
    have hsd_0 (y : ResSC R G (res.C 0)) :
        singleDiff (embedDeg ⟨0, Nat.zero_lt_succ bound⟩ y) = 0 := by
      dsimp only [singleDiff]; rw [LinearMap.sum_apply]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [comp_apply, comp_apply, projDeg_embedDeg_ne
          (fun h ↦ Nat.succ_ne_zero i.val (by simpa using (congrArg Fin.val h).symm)),
          map_zero, map_zero]
    have hsd_succ {k : ℕ} (hk : k < bound) (y : ResSC R G (res.C (k + 1))) :
        singleDiff (embedDeg ⟨k + 1, Nat.succ_lt_succ hk⟩ y) =
          embedDeg ⟨k, Nat.lt_succ_of_lt hk⟩ (dBase k y) := by
      dsimp only [singleDiff]; rw [LinearMap.sum_apply]
      rw [Finset.sum_eq_single ⟨k, hk⟩ (fun i _ hi ↦ by
          rw [comp_apply, comp_apply, projDeg_embedDeg_ne
            (fun h ↦ hi (Fin.ext (by simpa using (congrArg Fin.val h).symm))),
            map_zero, map_zero]) (by simp), comp_apply, comp_apply]
      change embedDeg (⟨k, hk⟩ : Fin bound).castSucc (dBase k (projDeg ⟨k + 1, Nat.succ_lt_succ hk⟩
        (embedDeg ⟨k + 1, Nat.succ_lt_succ hk⟩ y))) = _
      rw [projDeg_embedDeg_self]; rfl
    have hsh_lt {m : ℕ} (hm : m < bound) (y : ResSC R G (res.C m)) :
        singleHomotopy (embedDeg ⟨m, Nat.lt_succ_of_lt hm⟩ y) =
          embedDeg ⟨m + 1, Nat.succ_lt_succ hm⟩ (s m y) := by
      dsimp only [singleHomotopy]; rw [LinearMap.sum_apply]
      rw [Finset.sum_eq_single ⟨m, hm⟩ (fun i _ hi ↦ by
          rw [comp_apply, comp_apply, projDeg_embedDeg_ne
            (fun h ↦ hi (Fin.ext (by simpa using (congrArg Fin.val h).symm))),
            map_zero, map_zero]) (by simp), comp_apply, comp_apply]
      change embedDeg (⟨m, hm⟩ : Fin bound).succ (s m (projDeg ⟨m, Nat.lt_succ_of_lt hm⟩
        (embedDeg ⟨m, Nat.lt_succ_of_lt hm⟩ y))) = _
      rw [projDeg_embedDeg_self]; rfl
    have hsh_ge {m : ℕ} (hm : m < bound + 1) (hm' : ¬ m < bound) (y : ResSC R G (res.C m)) :
        singleHomotopy (embedDeg ⟨m, hm⟩ y) = 0 := by
      dsimp only [singleHomotopy]; rw [LinearMap.sum_apply]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [comp_apply, comp_apply, projDeg_embedDeg_ne
          (fun h ↦ hm' (by have := congrArg Fin.val h; simp at this; omega)),
          map_zero, map_zero]
    refine lhom_ext_one fun c ↦ ?_; rcases c with ⟨⟨k, hk⟩, ⟨g, b⟩⟩
    have hproj_eq : projCell (single ⟨⟨k, hk⟩, (g, b)⟩ 1) =
        embedDeg ⟨k, hk⟩ (projDeg ⟨k, hk⟩ (single ⟨⟨k, hk⟩, (g, b)⟩ 1)) := by
      simp only [projCell, LinearMap.sum_apply, comp_apply]
      rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin (bound + 1))
        (fun i _ hi ↦ by rw [projDeg_single_ne hi.symm, map_zero])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
    have hLHS : (singleDiff.comp singleHomotopy + singleHomotopy.comp singleDiff)
        (single ⟨⟨k, hk⟩, (g, b)⟩ 1) = (singleDiff.comp singleHomotopy +
          singleHomotopy.comp singleDiff) (projCell (single ⟨⟨k, hk⟩, (g, b)⟩ 1)) := by
      simp only [LinearMap.add_apply, ← comp_apply (f := singleDiff.comp singleHomotopy),
        ← comp_apply (f := singleHomotopy.comp singleDiff)]
      rw [comp_assoc, homotopy_comp_projCell, comp_assoc, diff_comp_projCell]
    have hRHS : (projCell - singleEta) (single ⟨⟨k, hk⟩, (g, b)⟩ 1) =
        (projCell - singleEta) (projCell (single ⟨⟨k, hk⟩, (g, b)⟩ 1)) := by
      simp only [LinearMap.sub_apply, ← comp_apply (f := projCell), ← comp_apply (f := singleEta)]
      rw [projCell_sq, eta_comp_projCell]
    rw [hLHS, hRHS, hproj_eq]
    generalize projDeg ⟨k, hk⟩ (single ⟨⟨k, hk⟩, (g, b)⟩ 1) = x
    simp only [LinearMap.add_apply, LinearMap.sub_apply, comp_apply]
    rcases k with _ | k
    · rw [hsd_0, map_zero, add_zero, projCell_embedDeg,
        show singleEta (embedDeg ⟨0, hk⟩ x) = embedDeg ⟨0, hk⟩ (η (εBase x)) by
          dsimp only [singleEta, comp_apply]; rw [projDeg_embedDeg_self]]
      by_cases hb0 : 0 < bound
      · rw [hsh_lt hb0, hsd_succ hb0, ← map_sub]; congr 1
        have hfx := LinearMap.congr_fun hds0 x
        exact eq_sub_of_add_eq (by simpa [LinearMap.add_apply, comp_apply] using hfx)
      · have hsub1 : Subsingleton (ResSC R G (res.C 1)) := res.hSub 1 (by omega)
        have hd0s : dBase 0 (s 0 x) = 0 := by rw [Subsingleton.elim (s 0 x) 0, map_zero]
        have hid : η (εBase x) = x := by
          simpa [LinearMap.add_apply, comp_apply, hd0s] using LinearMap.congr_fun hds0 x
        rw [hsh_ge hk hb0, map_zero, hid, sub_self]
    · have hk_lt : k < bound := Nat.lt_of_succ_lt_succ hk
      rw [hsd_succ hk_lt, hsh_lt hk_lt, projCell_embedDeg,
        show singleEta (embedDeg ⟨k + 1, hk⟩ x) = 0 by
          dsimp only [singleEta, comp_apply]
          rw [projDeg_embedDeg_ne (fun h ↦
            Nat.succ_ne_zero k (by simpa using (congrArg Fin.val h).symm)),
            map_zero, map_zero, map_zero],
        sub_zero]
      by_cases hklt : k + 1 < bound
      · rw [hsh_lt hklt, hsd_succ hklt, ← map_add]; congr 1; exact LinearMap.congr_fun (hdss k) x
      · have hsub : Subsingleton (ResSC R G (res.C (k + 2))) := res.hSub (k + 2) (by omega)
        have hs0 : s (k + 1) x = 0 := Subsingleton.elim _ 0
        have hid : s k (dBase k x) = x := by
          simpa [LinearMap.add_apply, comp_apply, hs0] using LinearMap.congr_fun (hdss k) x
        rw [hsh_ge hk hklt, map_zero, zero_add, hid]
  have singleEta_supp_deg (c c' : SCell G B)
      (hc' : c' ∈ (singleEta (single c 1)).support) : deg c' = deg c := by
    have hc'0 : c'.1 = ⟨0, Nat.zero_lt_succ bound⟩ := embedDeg_supp _ hc'
    have hc0 : c.1 = ⟨0, Nat.zero_lt_succ bound⟩ := by
      by_contra hne; dsimp only [singleEta, comp_apply] at hc'
      rw [projDeg_single_ne hne, map_zero, map_zero, map_zero] at hc'; simp at hc'
    dsimp only [deg]; rw [hc'0, hc0]
  have singleEta_sq : singleEta.comp singleEta = singleEta := by
    dsimp only [singleEta]; ext x; simp only [comp_apply]
    rw [projDeg_embedDeg_self, ← comp_apply (f := εBase), hεη, LinearMap.id_apply]
  let εSingle : CellMod R G B →ₗ[R] R := (TrivMod.equivBase (R := R) (G := G)).toLinearMap.comp
    (εBase.comp (projDeg ⟨0, Nat.zero_lt_succ bound⟩))
  have εSingle_act (g : G) (c : SCell G B) :
      εSingle (single (actCell g c) 1) = εSingle (single c 1) := by
    dsimp only [εSingle]; simp only [comp_apply, LinearEquiv.coe_coe]
    rw [← Finsupp.mapDomain_single, projDeg_act]; exact εBase_gSmul g _
  have εSingle_diff (c : SCell G B) : εSingle (singleDiff (single c 1)) = 0 := by
    dsimp only [εSingle, singleDiff, comp_apply]
    rw [LinearMap.sum_apply, map_sum, map_sum, map_sum]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [comp_apply]
    rcases i with ⟨_ | k, hk⟩
    · change TrivMod.val (εBase (projDeg ⟨0, Nat.zero_lt_succ bound⟩
        (embedDeg ⟨0, Nat.zero_lt_succ bound⟩
          (dBase 0 (projDeg (⟨0, hk⟩ : Fin bound).succ (single c 1)))))) = 0
      rw [projDeg_embedDeg_self, ← comp_apply, hεd0, LinearMap.zero_apply]; rfl
    · rw [projDeg_embedDeg_ne (fun h ↦
        Nat.succ_ne_zero k (by simpa using (congrArg Fin.val h).symm)), map_zero, map_zero]
  have εSingle_pos_deg (c : SCell G B) (hc : 0 < c.1.val) : εSingle (single c 1) = 0 := by
    dsimp only [εSingle, comp_apply]
    rw [projDeg_single_ne (fun h ↦ hc.ne' (congrArg Fin.val h)), map_zero, map_zero]
  let ηEmb : TrivMod R G →ₗ[R] CellMod R G B := (embedDeg ⟨0, Nat.zero_lt_succ bound⟩).comp η
  let u₀ : CellMod R G B := ηEmb (TrivMod.of (G := G) (1 : R))
  have u₀_proj : projCell u₀ = u₀ := projCell_embedDeg ⟨0, Nat.zero_lt_succ bound⟩ _
  have u₀_ε : εSingle u₀ = 1 := by
    change (εBase (projDeg ⟨0, Nat.zero_lt_succ bound⟩
      (embedDeg ⟨0, Nat.zero_lt_succ bound⟩ (η.toFun (TrivMod.of (G := G) (1 : R)))))).val = 1
    rw [projDeg_embedDeg_self]
    exact congrArg TrivMod.val (LinearMap.congr_fun hεη (TrivMod.of (G := G) (1 : R)))
  have u₀_supp : ∀ c ∈ u₀.support, c.1 = ⟨0, Nat.zero_lt_succ bound⟩ :=
    fun _ hc ↦ embedDeg_supp (η.toFun (TrivMod.of (G := G) (1 : R))) hc
  have singleEta_proj_eq (c : SCell G B) :
      singleEta (projCell (single c 1)) = εSingle (single c 1) • u₀ := by
    have h_eta := LinearMap.congr_fun eta_comp_projCell (single c 1)
    simp only [comp_apply] at h_eta; rw [h_eta]
    change ηEmb (εBase (projDeg ⟨0, Nat.zero_lt_succ bound⟩ (single c 1))) =
      εSingle (single c 1) • ηEmb (TrivMod.of (G := G) (1 : R))
    rw [show εBase (projDeg ⟨0, Nat.zero_lt_succ bound⟩ (single c 1)) =
      εSingle (single c 1) • TrivMod.of (G := G) (1 : R) from
      TrivMod.ext (mul_one (εSingle (single c 1))).symm, ηEmb.map_smul]
  exact ⟨projCell, singleDiff, singleHomotopy, singleEta, εSingle, u₀, projCell_sq, projCell_act,
    projCell_supp_deg, singleDiff_actCell, singleDiff_supp_deg, singleHomotopy_supp_deg,
    singleEta_supp_deg, projCell_comp_diff, diff_comp_projCell, projCell_comp_homotopy,
    homotopy_comp_projCell, projCell_comp_eta, eta_comp_projCell, singleDiff_sq,
    singleDiff_comp_eta, singleEta_comp_diff, singleEta_sq, single_homotopy_eq,
    εSingle_act, εSingle_diff, εSingle_pos_deg, u₀_proj, u₀_ε, u₀_supp, singleEta_proj_eq⟩

private theorem sum_pair_antisymm {M : Type*} [AddCommMonoid M] (m : ℕ) (f : Fin m → Fin m → M)
    (hdiag : ∀ j, f j j = 0) (hoff : ∀ j k, k < j → f j k + f k j = 0) :
    ∑ j : Fin m, ∑ k : Fin m, f j k = 0 := by
  have hsplit (j k : Fin m) :
      f j k = (if k < j then f j k else 0) + (if j < k then f j k else 0) := by
    rcases lt_trichotomy j k with hlt | rfl | hgt
    exacts [by simp [hlt.not_gt, hlt], by simp [hdiag j], by simp [hgt, hgt.not_gt]]
  rw [Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ hsplit j k]
  simp_rw [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun j k ↦ if j < k then f j k else 0)]
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
  split_ifs with hkj; exacts [hoff j k hkj, zero_add 0]

private theorem exists_bounded_proj_res_aux {R : Type u} [CommRing R] {E : Type v} [Group E]
    (hE_tf : IsMulTorsionFree E) (G : Subgroup E) [G.FiniteIndex] {bound : ℕ}
    (res : BoundedProjRes (MonoidAlgebra R G) (TrivMod R G) bound)
    (cd : CosetData G) (sc : SingleCellData G res) :
    Nonempty (BoundedProjRes (MonoidAlgebra R E) (TrivMod R E) (G.index * bound)) := by
  classical
  let RE := MonoidAlgebra R E; let B (i : Fin (bound + 1)) : Type (max u v) := res.C i.val
  let deg : SCell G B → ℕ := fun c ↦ c.1.val
  let projCell := sc.projCell; let singleDiff := sc.singleDiff
  let singleHomotopy := sc.singleHomotopy; let singleEta := sc.singleEta
  let εSingle := sc.εSingle; let u₀ := sc.u₀
  have projCell_sq := sc.projCell_sq; have projCell_act := sc.projCell_act
  have projCell_supp_deg := sc.projCell_supp_deg; have singleEta_supp_deg := sc.singleEta_supp_deg
  have singleDiff_supp_deg := sc.singleDiff_supp_deg; have singleEta_sq := sc.singleEta_sq
  have singleHomotopy_supp_deg := sc.singleHomotopy_supp_deg
  have projCell_comp_diff := sc.projCell_comp_diff; have diff_comp_projCell := sc.diff_comp_projCell
  have projCell_comp_eta := sc.projCell_comp_eta; have eta_comp_projCell := sc.eta_comp_projCell
  let actTuple (e : E) (σ : Fin cd.m → SCell G B) : Fin cd.m → SCell G B :=
    fun k ↦ actCell (cosetElem cd e ((cosetShift cd e)⁻¹ k)) (σ ((cosetShift cd e)⁻¹ k))
  have actTuple_one (σ : Fin cd.m → SCell G B) : actTuple 1 σ = σ := funext fun k ↦ by
    dsimp only [actTuple]
    rw [cosetShift_one cd, inv_one, Equiv.Perm.coe_one, id_eq, (coset_one cd k).2, actCell_one]
  have actTuple_mul (e₁ e₂ : E) (σ : Fin cd.m → SCell G B) :
      actTuple (e₁ * e₂) σ = actTuple e₁ (actTuple e₂ σ) := funext fun k ↦ by
    dsimp only [actTuple]; rw [cosetShift_mul, mul_inv_rev, Equiv.Perm.coe_mul, Function.comp_apply]
    simp only [(coset_mul cd _ _ _).2, actCell_mul]
    rw [show cosetIdx cd e₂ ((cosetShift cd e₂)⁻¹ ((cosetShift cd e₁)⁻¹ k)) =
      (cosetShift cd e₁)⁻¹ k from Equiv.apply_symm_apply (cosetShift cd e₂) _]
  have actTuple_inv_mul (e : E) (σ : Fin cd.m → SCell G B) :
      actTuple e⁻¹ (actTuple e σ) = σ := by rw [← actTuple_mul, inv_mul_cancel, actTuple_one]
  have totalDeg_actTuple (e : E) (σ : Fin cd.m → SCell G B) :
      totalDeg deg (actTuple e σ) = totalDeg deg σ :=
    Equiv.sum_comp (cosetShift cd e)⁻¹ (fun j : Fin cd.m ↦ deg (σ j))
  have totalDeg_le (σ : Fin cd.m → SCell G B) : totalDeg deg σ ≤ cd.m * bound :=
    (Finset.sum_le_sum fun j _ ↦ Nat.lt_succ_iff.mp (σ j).1.isLt).trans (by simp [mul_comm])
  have actTuple_free {e : E} {σ : Fin cd.m → SCell G B} (hfix : actTuple e σ = σ) : e = 1 := by
    have hpow : ∀ k, actTuple (e ^ k) σ = (actTuple e)^[k] σ := fun k ↦ by
      induction k with
      | zero => simp [actTuple_one]
      | succ k ih => rw [pow_succ', actTuple_mul, ih, Function.iterate_succ_apply']
    let π := cosetShift cd e; let N := orderOf π; have hN_pos : 0 < N := orderOf_pos π
    have hπN : cosetShift cd (e ^ N) = 1 := by
      have : ∀ k, cosetShift cd (e ^ k) = π ^ k := fun k ↦ by
        induction k with
        | zero => simp [cosetShift_one]
        | succ k ih => rw [pow_succ', cosetShift_mul, ih, pow_succ']
      rw [this N]; exact pow_orderOf_eq_one π
    have heN_mem : e ^ N ∈ G := by
      have hidx : cosetIdx cd (e ^ N) ⟨0, cd.hm_pos⟩ = ⟨0, cd.hm_pos⟩ :=
        DFunLike.congr_fun hπN ⟨0, cd.hm_pos⟩
      have heq := coset_eq cd (e ^ N) ⟨0, cd.hm_pos⟩
      rw [hidx, cd.hsec0, mul_one, one_mul] at heq
      rw [heq]; exact (cosetElem cd (e ^ N) ⟨0, cd.hm_pos⟩).2
    let gN : G := ⟨e ^ N, heN_mem⟩
    have hfixN : actTuple (e ^ N) σ = σ := (hpow N).trans (Function.IsFixedPt.iterate hfix N)
    have h0 := congrFun hfixN ⟨0, cd.hm_pos⟩
    have hshift0 : (cosetShift cd (e ^ N))⁻¹ ⟨0, cd.hm_pos⟩ = ⟨0, cd.hm_pos⟩ := by
      rw [hπN, inv_one]; rfl
    rw [show actTuple (e ^ N) σ ⟨0, cd.hm_pos⟩ =
      actCell (cosetElem cd (gN : E) ⟨0, cd.hm_pos⟩) (σ ⟨0, cd.hm_pos⟩) by
      dsimp only [actTuple]; rw [hshift0], (coset_of_mem_G cd gN).2] at h0
    have h0' : (gN : E) * (σ ⟨0, cd.hm_pos⟩).2.1 = (σ ⟨0, cd.hm_pos⟩).2.1 := by
      simpa [actCell] using congrArg (fun x : SCell G B ↦ x.2.1) h0
    have heN1 : e ^ N = 1 := mul_right_cancel (h0'.trans (one_mul _).symm)
    by_contra hne
    exact isMulTorsionFree_iff_not_isOfFinOrder.mp hE_tf hne
      (isOfFinOrder_iff_pow_eq_one.mpr ⟨N, hN_pos, heN1⟩)
  let actEnd (e : E) : Module.End R (TupleMod R G B cd.m) :=
    linearCombination R fun σ ↦
      koszulSign (cosetShift cd e) (fun j ↦ deg (σ j)) • single (actTuple e σ) 1
  have actEnd_single (e : E) (σ : Fin cd.m → SCell G B) (a : R) :
      actEnd e (single σ a) =
        single (actTuple e σ) (koszulSign (cosetShift cd e) (fun j ↦ deg (σ j)) • a) := by
    dsimp only [actEnd]
    rw [Finsupp.linearCombination_single, smul_comm, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.smul_single]
  let actMulHom : E →* Module.End R (TupleMod R G B cd.m) :=
    { toFun := actEnd
      map_one' := lhom_ext_one fun σ ↦ by
        simp [one_apply_eq_self, actEnd_single, actTuple_one, cosetShift_one, koszulSign_one]
      map_mul' := fun e₁ e₂ ↦ lhom_ext_one fun σ ↦ by
        simp only [mul_apply_eq_comp, actEnd_single, actTuple_mul, cosetShift_mul, koszulSign_mul]
        rw [show (fun j : Fin cd.m ↦ deg (actTuple e₂ σ j)) =
          fun j ↦ deg (σ ((cosetShift cd e₂)⁻¹ j)) from
            funext fun _ ↦ congrArg Fin.val (actCell_fst _ _), mul_smul] }
  have hlsmul (r : R) (z : TupleMod R G B cd.m) :
      (Algebra.lsmul R R (TupleMod R G B cd.m)).toRingHom r z = r • z := rfl
  have hcomm (r : R) (e : E) :
      Commute ((Algebra.lsmul R R (TupleMod R G B cd.m)).toRingHom r) (actMulHom e) :=
    LinearMap.ext fun y ↦ by rw [mul_apply_eq_comp, mul_apply_eq_comp, hlsmul, hlsmul, map_smul]
  let actRingHom : RE →+* Module.End R (TupleMod R G B cd.m) :=
    MonoidAlgebra.liftNCRingHom (Algebra.lsmul R R (TupleMod R G B cd.m)).toRingHom actMulHom hcomm
  have actRingHom_single (e : E) (a : R) (y : TupleMod R G B cd.m) :
      actRingHom (MonoidAlgebra.single e a) y = a • actEnd e y := by
    dsimp only [actRingHom]
    rw [MonoidAlgebra.liftNCRingHom_single, mul_apply_eq_comp, hlsmul]; rfl
  let instModTM : Module RE (TupleMod R G B cd.m) :=
    Module.compHom (TupleMod R G B cd.m) actRingHom
  have hsingle_smul (e : E) (b : R) (σ : Fin cd.m → SCell G B) (a : R) :
      MonoidAlgebra.single e b • (single σ a : TupleMod R G B cd.m) =
        single (actTuple e σ)
          (b * (koszulSign (cosetShift cd e) (fun j ↦ deg (σ j)) • a)) := by
    change actRingHom (MonoidAlgebra.single e b) (single σ a) = _
    rw [actRingHom_single, actEnd_single, Finsupp.smul_single]; rfl
  let projAll : TupleMod R G B cd.m →ₗ[R] TupleMod R G B cd.m := compOps (fun _ ↦ projCell) cd.m
  have projAll_pureTensor (f : Fin cd.m → CellMod R G B) :
      projAll (pureTensor f) = pureTensor (fun j ↦ projCell (f j)) := by
    simp only [projAll, compOps_pureTensor]; congr 1; funext j; simp [j.isLt]
  have projAll_sq : projAll.comp projAll = projAll := lhom_ext_one fun σ ↦ by
    rw [comp_apply, show single σ (1 : R) = pureTensor (fun j ↦ single (σ j) 1) by
        rw [pureTensor_single, Finset.prod_const_one], projAll_pureTensor, projAll_pureTensor]
    congr 1; funext j; exact LinearMap.congr_fun projCell_sq (single (σ j) 1)
  have hcomm_projCell_act (e : E) : projAll.comp (actEnd e) = (actEnd e).comp projAll := by
    let π := cosetShift cd e; let gE := cosetElem cd e; refine lhom_ext_one fun σ ↦ ?_
    rw [comp_apply, actEnd_single, show koszulSign π (fun j ↦ deg (σ j)) • (1 : R) =
      (koszulSign π (fun j ↦ deg (σ j)) : ℤ) • (1 : R) from rfl,
      show single (actTuple e σ) (koszulSign π (fun j ↦ deg (σ j)) • (1 : R)) =
        koszulSign π (fun j ↦ deg (σ j)) • single (actTuple e σ) 1 by simp [Finsupp.smul_single],
      map_zsmul, comp_apply, show single σ (1 : R) = pureTensor (fun j ↦ single (σ j) 1) by
        rw [pureTensor_single, Finset.prod_const_one],
      show single (actTuple e σ) (1 : R) = pureTensor (fun k ↦ single (actTuple e σ k) 1) by
        rw [pureTensor_single, Finset.prod_const_one], projAll_pureTensor, projAll_pureTensor]
    let f : Fin cd.m → CellMod R G B := fun j ↦ projCell (single (σ j) 1)
    have hf_deg : ∀ j c', c' ∈ (f j).support → deg c' = deg (σ j) := fun j c' hc' ↦
      projCell_supp_deg (σ j) c' hc'
    have hact_pt : actEnd e (pureTensor f) =
        koszulSign π (fun j ↦ deg (σ j)) • (pureTensor f).mapDomain (actTuple e) := by
      have hsum_pt : pureTensor f = ∑ τ ∈ (pureTensor f).support, single τ (pureTensor f τ) :=
        (Finsupp.sum_single _).symm
      conv_lhs => rw [hsum_pt, map_sum]
      conv_rhs => rw [hsum_pt, mapDomain_fsum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun τ hτ ↦ ?_
      have hτ_deg : (fun j ↦ deg (τ j)) = fun j ↦ deg (σ j) := funext fun j ↦ by
        have hm := hτ; rw [Finsupp.mem_support_iff, pureTensor_apply] at hm
        have hne0 : f j (τ j) ≠ 0 := fun hz ↦ hm (Finset.prod_eq_zero (Finset.mem_univ j) hz)
        exact hf_deg j (τ j) (Finsupp.mem_support_iff.mpr hne0)
      rw [actEnd_single, hτ_deg, Finsupp.mapDomain_single, Finsupp.smul_single]
    rw [hact_pt]; congr 1
    have hact_f : ∀ k, projCell (single (actTuple e σ k) 1) =
        (f (π⁻¹ k)).mapDomain (actCell (gE (π⁻¹ k))) := fun k ↦ by
      rw [show actTuple e σ k = actCell (gE (π⁻¹ k)) (σ (π⁻¹ k)) from rfl, projCell_act]
    simp_rw [hact_f]; ext ρ
    have hinj_act : Function.Injective (actTuple e) := fun τ₁ τ₂ h ↦ by
      simpa [actTuple_inv_mul] using congrArg (actTuple e⁻¹) h
    have hsurj_act : Function.Surjective (actTuple e) := fun τ ↦
      ⟨actTuple e⁻¹ τ, by rw [← actTuple_mul, mul_inv_cancel, actTuple_one]⟩
    obtain ⟨τ, rfl⟩ := hsurj_act ρ
    rw [mapDom_eq (actTuple e) hinj_act, pureTensor_apply, pureTensor_apply]
    have hprod_idx : ∏ k : Fin cd.m,
        ((f (π⁻¹ k)).mapDomain (actCell (gE (π⁻¹ k)))) (actTuple e τ k) =
        ∏ k : Fin cd.m, f (π⁻¹ k) (τ (π⁻¹ k)) := by
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      change ((f (π⁻¹ k)).mapDomain (actCell (gE (π⁻¹ k))))
          (actCell (gE (π⁻¹ k)) (τ (π⁻¹ k))) = _
      exact mapDom_eq (actCell (gE (π⁻¹ k))) (fun c₁ c₂ h ↦ by
        simpa [actCell_inv_mul] using congrArg (actCell (gE (π⁻¹ k))⁻¹) h) _ _
    rw [hprod_idx]; exact (Equiv.prod_comp π⁻¹ (fun j ↦ f j (τ j)))
  let projAllLin : TupleMod R G B cd.m →ₗ[RE] TupleMod R G B cd.m :=
    { toFun := projAll, map_add' := map_add projAll
      map_smul' := fun r x ↦ by
        induction r using MonoidAlgebra.induction_linear with
        | zero => simp
        | add _ _ h₁ h₂ => simp only [add_smul, map_add, RingHom.id_apply] at h₁ h₂ ⊢; rw [h₁, h₂]
        | single e b =>
          simp only [RingHom.id_apply]
          change projAll (actRingHom (MonoidAlgebra.single e b) x) =
            actRingHom (MonoidAlgebra.single e b) (projAll x)
          rw [actRingHom_single, actRingHom_single, map_smul, ← comp_apply,
            hcomm_projCell_act, comp_apply] }
  let FreeQSub (n : ℕ) : Submodule RE (TupleMod R G B cd.m) :=
    { carrier := { x | ∀ σ ∈ x.support, totalDeg deg σ = n }
      zero_mem' := fun _ h ↦ by simp at h
      add_mem' := fun hx hy σ hσ ↦ (Finset.mem_union.mp (Finsupp.support_add hσ)).elim
        (hx σ) (hy σ)
      smul_mem' := fun r x hx ↦ by
        induction r using MonoidAlgebra.induction_linear with
        | zero => rw [zero_smul]; intro _ h; simp at h
        | add _ _ h₁ h₂ =>
          rw [add_smul]; intro σ hσ
          exact (Finset.mem_union.mp (Finsupp.support_add hσ)).elim (h₁ σ) (h₂ σ)
        | single e b =>
          intro τ hτ; rw [← Finsupp.sum_single x, Finsupp.sum, Finset.smul_sum] at hτ
          rcases mem_supp_sum hτ with ⟨σ, hσ, hτσ⟩; rw [hsingle_smul] at hτσ
          rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hτσ),
            totalDeg_actTuple, hx σ hσ] }
  have hFreeQ_proj (n : ℕ) : Module.Projective RE (FreeQSub n) := by
    let BOrb := { σ : Fin cd.m → SCell G B // totalDeg deg σ = n }
    let actB (e : E) (σ : BOrb) : BOrb := ⟨actTuple e σ.1, by rw [totalDeg_actTuple, σ.2]⟩
    let rRel : Setoid BOrb :=
      { r := fun σ τ ↦ ∃ e : E, actB e τ = σ
        iseqv :=
          { refl := fun σ ↦ ⟨1, Subtype.ext (actTuple_one σ.1)⟩
            symm := fun ⟨e, he⟩ ↦ ⟨e⁻¹, Subtype.ext (he ▸ actTuple_inv_mul e _)⟩
            trans := fun ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ ↦ ⟨e₁ * e₂, Subtype.ext (by
              rw [← h₁, ← h₂]; exact actTuple_mul e₁ e₂ _)⟩ } }
    let O := Quotient rRel; let rep : O → BOrb := Quotient.out
    let ks (o : O) (e : E) : ℤ := koszulSign (cosetShift cd e) (fun j ↦ deg ((rep o).1 j))
    let Φ : (O →₀ RE) →ₗ[RE] FreeQSub n := linearCombination RE fun o ↦
      ⟨single (rep o).1 1, fun _ hτ ↦ by
        rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hτ), (rep o).2]⟩
    have hΦs (o : O) (e : E) (b : R) : (Φ (Finsupp.single o (MonoidAlgebra.single e b))).1 =
        single (actTuple e (rep o).1) (ks o e • b) := by
      simp only [Φ, Finsupp.linearCombination_single]
      change actRingHom (MonoidAlgebra.single e b) (single (rep o).1 1) = _
      rw [actRingHom_single, actEnd_single, Finsupp.smul_single, smul_eq_mul, mul_smul_comm,
        mul_one]
    have horb : ∀ σ : BOrb, ∃! oe : O × E, actB oe.2 (rep oe.1) = σ := fun σ ↦ by
      let o : O := Quotient.mk rRel σ
      rcases Quotient.exact (Quotient.out_eq o).symm with ⟨e, he⟩
      refine ⟨(o, e), he, ?_⟩; rintro ⟨o', e'⟩ he'
      have ho : o' = o := by
        rw [← Quotient.out_eq o']
        exact Quotient.sound ⟨e'⁻¹, Subtype.ext (he' ▸ actTuple_inv_mul e' _)⟩
      subst ho; dsimp only at he'
      have hfix : actTuple (e⁻¹ * e') (rep o).1 = (rep o).1 := by
        rw [actTuple_mul, show actTuple e' (rep o).1 = actTuple e (rep o).1 from
          (congrArg Subtype.val he').trans (congrArg Subtype.val he).symm, actTuple_inv_mul]
      exact Prod.ext rfl (inv_mul_eq_one.mp (actTuple_free hfix)).symm
    let orbOf (σ : BOrb) : O × E := Classical.choose (horb σ).exists
    have horb_eq (σ : BOrb) : actB (orbOf σ).2 (rep (orbOf σ).1) = σ :=
      Classical.choose_spec (horb σ).exists
    let Ψ0 : TupleMod R G B cd.m →ₗ[R] (O →₀ RE) :=
      linearCombination R fun σ ↦ if h : totalDeg deg σ = n then
        let oe := orbOf ⟨σ, h⟩
        Finsupp.single oe.1 (ks oe.1 oe.2 • MonoidAlgebra.single oe.2 (1 : R))
      else 0
    have hΨΦ (g : O →₀ RE) : Ψ0 (Φ g).1 = g := by
      refine Finsupp.induction_linear g (by simp) (fun _ _ h₁ h₂ ↦ by
        rw [map_add, Submodule.coe_add, map_add, h₁, h₂]) fun o r ↦ ?_
      induction r using MonoidAlgebra.induction_linear with
      | zero => simp
      | add _ _ h₁ h₂ => rw [Finsupp.single_add, map_add, Submodule.coe_add, map_add, h₁, h₂]
      | single e b =>
        rw [hΦs]
        have hdeg : totalDeg deg (actTuple e (rep o).1) = n := by
          rw [totalDeg_actTuple, (rep o).2]
        have hoe : orbOf ⟨actTuple e (rep o).1, hdeg⟩ = (o, e) :=
          (horb ⟨actTuple e (rep o).1, hdeg⟩).unique (horb_eq _) rfl
        simp only [Ψ0, Finsupp.linearCombination_single, hdeg, ↓reduceDIte, hoe,
          Finsupp.smul_single]
        rw [smul_assoc, smul_comm (ks o e) b, ← mul_smul, koszulSign_sq, one_smul,
          MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    have hΦΨ (x : FreeQSub n) : Φ (Ψ0 x.1) = x := by
      refine Subtype.ext ?_
      have hsum : x.1 = ∑ σ ∈ x.1.support, single σ (x.1 σ) := (Finsupp.sum_single x.1).symm
      conv_lhs => rw [hsum, map_sum, map_sum, Submodule.coe_sum]
      refine (Finset.sum_congr rfl fun σ hσ ↦ ?_).trans hsum.symm
      have hdeg := x.2 σ hσ; let oe := orbOf ⟨σ, hdeg⟩
      simp only [Ψ0, Finsupp.linearCombination_single, hdeg, ↓reduceDIte, Finsupp.smul_single]
      rw [MonoidAlgebra.smul_single, MonoidAlgebra.smul_single, smul_eq_mul, mul_smul_comm,
        mul_one, hΦs, ← mul_smul, koszulSign_sq, one_smul,
        show actTuple oe.2 (rep oe.1).1 = σ from congrArg Subtype.val (horb_eq ⟨σ, hdeg⟩)]
    exact Module.Projective.of_equiv (LinearEquiv.ofBijective Φ
      ⟨fun g₁ g₂ h ↦ by rw [← hΨΦ g₁, ← hΨΦ g₂, h], fun x ↦ ⟨Ψ0 x.1, hΦΨ x⟩⟩)
  have hprojAll_deg : ∀ (n : ℕ) (x : FreeQSub n), projAllLin x.1 ∈ FreeQSub n := fun n x τ hτ ↦ by
    rw [← Finsupp.sum_single x.1, Finsupp.sum, map_sum] at hτ
    rcases mem_supp_sum hτ with ⟨σ, hσ, h1⟩
    change τ ∈ (projAll (single σ (x.1 σ))).support at h1
    rw [show single σ (x.1 σ) = x.1 σ • single σ 1 by simp [Finsupp.smul_single],
      map_smul] at h1
    have h1' := Finsupp.support_smul h1
    rw [show single σ (1 : R) = pureTensor (fun j ↦ single (σ j) 1) by
        rw [pureTensor_single, Finset.prod_const_one],
      projAll_pureTensor] at h1'
    have hmem : ∀ j : Fin cd.m, τ j ∈ (projCell (single (σ j) 1)).support :=
      mem_support_pureTensor h1'
    have hdeg_j : ∀ j : Fin cd.m, deg (τ j) = deg (σ j) := fun j ↦
      projCell_supp_deg (σ j) (τ j) (hmem j)
    change totalDeg deg τ = n
    rw [totalDeg_eq_sum, Finset.sum_congr rfl fun j _ ↦ hdeg_j j]; exact x.2 σ hσ
  let QSub (n : ℕ) : Submodule RE (TupleMod R G B cd.m) :=
    { carrier := { x | (∀ σ ∈ x.support, totalDeg deg σ = n) ∧ projAll x = x }
      zero_mem' := ⟨fun _ h ↦ by simp at h, map_zero projAll⟩
      add_mem' := fun hx hy ↦
        ⟨fun σ hσ ↦ (Finset.mem_union.mp (Finsupp.support_add hσ)).elim (hx.1 σ) (hy.1 σ),
         by rw [map_add, hx.2, hy.2]⟩
      smul_mem' := fun r x hx ↦
        ⟨(FreeQSub n).smul_mem r hx.1,
         by change projAllLin (r • x) = r • x; rw [map_smul]; exact congrArg (r • ·) hx.2⟩ }
  have hQ_sub (n : ℕ) (hn : G.index * bound < n) : Subsingleton (QSub n) := by
    have hz (x : QSub n) (σ) : x.1 σ = 0 := by
      by_contra h; have := x.2.1 σ (Finsupp.mem_support_iff.mpr h)
      have := totalDeg_le σ; rw [← cd.hm_eq] at hn; omega
    exact ⟨fun x y ↦ Subtype.ext (Finsupp.ext fun σ ↦ by rw [hz x, hz y])⟩
  have hQ_proj (n : ℕ) : Module.Projective RE (QSub n) := by
    let incl : QSub n →ₗ[RE] FreeQSub n := ⟨⟨fun x ↦ ⟨x.1, x.2.1⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    let ret : FreeQSub n →ₗ[RE] QSub n :=
      { toFun := fun x ↦ ⟨projAllLin x.1, hprojAll_deg n x, LinearMap.congr_fun projAll_sq x.1⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add projAllLin _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul projAllLin _ _) }
    have : Module.Projective RE (FreeQSub n) := hFreeQ_proj n
    exact Module.Projective.of_split incl ret
      (LinearMap.ext fun x ↦ Subtype.ext (by dsimp only [ret, incl, projAllLin]; exact x.2.2))
  let dP := singleDiff; let sP := singleHomotopy
  let dTot : TupleMod R G B cd.m →ₗ[R] TupleMod R G B cd.m :=
    ∑ k : Fin cd.m, signSlotOp deg k dP
  have hdTot_projAll : projAll.comp dTot = dTot.comp projAll := by
    simp only [dTot, lm_comp_sum, lm_sum_comp]
    exact Finset.sum_congr rfl fun k _ ↦
      compOps_comm_signSlotOp deg projCell dP projCell_supp_deg
        (projCell_comp_diff.trans diff_comp_projCell.symm) cd.m k
  have hdTot_act (e : E) : dTot.comp (actEnd e) = (actEnd e).comp dTot := by
    let π := cosetShift cd e; let gE := cosetElem cd e
    refine lhom_ext_one fun σ ↦ ?_
    simp only [comp_apply, actEnd_single, one_smul, dTot, LinearMap.sum_apply, signSlotOp_single,
      smul_assoc, map_sum, map_zsmul]
    rw [← Equiv.sum_comp π]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hact_j : actTuple e σ (π j) = actCell (gE j) (σ j) := by
      dsimp only [actTuple, π, gE]; rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    rw [hact_j, sc.singleDiff_actCell]
    generalize hf : dP (single (σ j) 1) = f
    have hdeg : ∀ c' ∈ f.support, deg c' + 1 = deg (σ j) := fun c' hc' ↦
      singleDiff_supp_deg (σ j) c' (hf ▸ hc')
    have hsum : f = ∑ c' ∈ f.support, single c' (f c') := (Finsupp.sum_single f).symm
    conv_lhs => rw [hsum]
    conv_rhs => rw [hsum]
    simp only [mapDomain_fsum, Finset.smul_sum, map_sum]
    refine Finset.sum_congr rfl fun c' hc' ↦ ?_
    have hcdeg := hdeg c' hc'
    rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
      Finsupp.smul_single, Finsupp.smul_single, actEnd_single, Finsupp.smul_single]
    have hupd : update (actTuple e σ) (π j) (actCell (gE j) c') =
        actTuple e (update σ j c') := funext fun l ↦ by
      by_cases hl : l = π j
      · subst hl; rw [Function.update_self]; dsimp only [actTuple, π, gE]
        rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply, Function.update_self]
      · have hl' : (cosetShift cd e)⁻¹ l ≠ j := fun h ↦
          hl (by rw [← h, Equiv.Perm.inv_def, Equiv.apply_symm_apply])
        rw [Function.update_of_ne hl]; dsimp only [actTuple]; rw [Function.update_of_ne hl']
    rw [hupd]; congr 1
    have hkos : koszulSign π (fun i ↦ deg (update σ j c' i)) * prefixSign deg j σ =
        koszulSign π (fun i ↦ deg (σ i)) * prefixSign deg (π j) (actTuple e σ) := by
      rw [show (fun i ↦ deg (update σ j c' i)) =
          update (fun i ↦ deg (σ i)) j (deg (σ j) - 1) from funext fun i ↦ by
            by_cases hi : i = j; · subst hi; simp; omega
            · simp [Function.update_of_ne hi]]
      exact koszulSign_update_sub_one π (fun i ↦ deg (σ i)) j (by omega)
    rw [← mul_smul, ← mul_smul, mul_comm (prefixSign deg (π j) _),
      show koszulSign (cosetShift cd e) (fun j ↦ deg (σ j)) * prefixSign deg (π j) (actTuple e σ) =
        koszulSign (cosetShift cd e) (fun i ↦ deg (update σ j c' i)) * prefixSign deg j σ from
        hkos.symm,
      mul_comm]
  let dTotLin : TupleMod R G B cd.m →ₗ[RE] TupleMod R G B cd.m :=
    { toFun := dTot, map_add' := map_add dTot
      map_smul' := fun r x ↦ by
        induction r using MonoidAlgebra.induction_linear with
        | zero => simp
        | add _ _ h₁ h₂ => simp only [add_smul, map_add, RingHom.id_apply] at h₁ h₂ ⊢; rw [h₁, h₂]
        | single e b =>
          simp only [RingHom.id_apply]
          change dTot (actRingHom (MonoidAlgebra.single e b) x) =
            actRingHom (MonoidAlgebra.single e b) (dTot x)
          rw [actRingHom_single, actRingHom_single, map_smul, ← comp_apply, hdTot_act,
            comp_apply] }
  let dQ (n : ℕ) : QSub (n + 1) →ₗ[RE] QSub n := dTotLin.restrict fun x hx ↦ by
    refine ⟨fun τ hτ ↦ ?_, ?_⟩
    · change τ ∈ (dTot x).support at hτ
      have hxsum : x = ∑ σ ∈ x.support, single σ (x σ) := (Finsupp.sum_single x).symm
      rw [hxsum, map_sum] at hτ
      rcases mem_supp_sum hτ with ⟨σ, hσ, h1⟩; rw [LinearMap.sum_apply] at h1
      rcases mem_supp_sum h1 with ⟨k, _, h2⟩
      rw [signSlotOp_single] at h2
      rcases Finset.mem_image.mp (Finsupp.mapDomain_support (Finsupp.support_smul h2))
        with ⟨c', hc', rfl⟩
      have := singleDiff_supp_deg (σ k) c' hc'
      have := totalDeg_update deg σ k c'; have := hx.1 σ hσ; dsimp only [deg] at *; omega
    · change projAll (dTot x) = dTot x
      rw [← comp_apply, hdTot_projAll, comp_apply, hx.2]
  let evalTuple : TupleMod R G B cd.m →ₗ[R] R :=
    linearCombination R fun σ ↦ ∏ j : Fin cd.m, εSingle (single (σ j) 1)
  have evalTuple_single (σ : Fin cd.m → SCell G B) (a : R) :
      evalTuple (single σ a) = a * ∏ j : Fin cd.m, εSingle (single (σ j) 1) := by
    simp [evalTuple, Finsupp.linearCombination_single]
  have evalTuple_pureTensor (f : Fin cd.m → CellMod R G B) :
      evalTuple (pureTensor f) = ∏ j : Fin cd.m, εSingle (f j) := by
    rw [pureTensor_eq_sum, map_sum]; simp_rw [evalTuple_single]
    have hfac : ∀ j : Fin cd.m, εSingle (f j) =
        ∑ c ∈ (f j).support, f j c * εSingle (single c 1) := fun j ↦ by
      conv_lhs => rw [← Finsupp.sum_single (f j), Finsupp.sum, map_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [show single c (f j c) = f j c • single c 1 by simp [Finsupp.smul_single], map_smul,
        smul_eq_mul]
    have hsum_prod : (∏ j : Fin cd.m, ∑ c ∈ (f j).support, f j c * εSingle (single c 1)) =
        ∑ σ ∈ Fintype.piFinset (fun j ↦ (f j).support),
          ∏ j : Fin cd.m, f j (σ j) * εSingle (single (σ j) 1) := by
      simp_rw [← Finset.sum_coe_sort ((f _).support)]; rw [Fintype.prod_sum]
      exact Finset.sum_bij (fun p _ j ↦ (p j).1)
        (fun p _ ↦ Fintype.mem_piFinset.mpr fun j ↦ (p j).2)
        (fun _ _ _ _ h ↦ funext fun j ↦ Subtype.ext (congrFun h j))
        (fun σ hσ ↦ ⟨fun j ↦ ⟨σ j, Fintype.mem_piFinset.mp hσ j⟩, Finset.mem_univ _, rfl⟩)
        fun _ _ ↦ rfl
    rw [Finset.sum_congr rfl fun σ _ ↦ by rw [← Finset.prod_mul_distrib]]
    simp_rw [hfac, hsum_prod]
  let εQ : QSub 0 →ₗ[RE] TrivMod R E :=
    { toFun := fun x ↦ TrivMod.of (evalTuple x.1)
      map_add' := fun _ _ ↦ TrivMod.ext (map_add evalTuple _ _)
      map_smul' := fun r x ↦ by
        induction r using MonoidAlgebra.induction_linear with
        | zero =>
          rw [zero_smul, RingHom.id_apply, zero_smul]; exact TrivMod.ext (map_zero evalTuple)
        | add _ _ h₁ h₂ =>
          rw [add_smul, RingHom.id_apply, add_smul]
          exact TrivMod.ext ((map_add evalTuple _ _).trans
            (congrArg₂ (· + ·) (congrArg TrivMod.val h₁) (congrArg TrivMod.val h₂)))
        | single e b =>
          apply TrivMod.ext; dsimp only [RE] at *
          rw [RingHom.id_apply, TrivMod.of_val, TrivMod.smul_val,
            PaperLib.MonoidAlgebra.augmentationHom_single]
          change evalTuple (MonoidAlgebra.single e b • x.1) = b * evalTuple x.1
          conv_lhs => rw [← Finsupp.sum_single x.1, Finsupp.sum, Finset.smul_sum, map_sum]
          conv_rhs => rw [← Finsupp.sum_single x.1, Finsupp.sum, map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ hσ ↦ ?_
          have hdeg0 : ∀ j : Fin cd.m, deg (σ j) = 0 := fun j ↦
            (Finset.sum_eq_zero_iff.mp (x.2.1 σ hσ)) j (Finset.mem_univ j)
          rw [hsingle_smul, koszulSign_zero _ _ hdeg0, one_smul, evalTuple_single,
            evalTuple_single, mul_assoc]; congr 2
          rw [← Equiv.prod_comp (cosetShift cd e) (fun k ↦ εSingle (single (actTuple e σ k) 1))]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [show actTuple e σ (cosetShift cd e j) = actCell (cosetElem cd e j) (σ j) by
            dsimp only [actTuple]; rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply],
            sc.εSingle_act] }
  let x₀ : TupleMod R G B cd.m := pureTensor (fun _ ↦ u₀)
  have hx₀_supp : ∀ σ ∈ x₀.support, totalDeg deg σ = 0 := fun σ hσ ↦ Finset.sum_eq_zero fun j _ ↦
    congrArg Fin.val (sc.u₀_supp _ (mem_support_pureTensor hσ j))
  have hx₀_proj : projAll x₀ = x₀ := by
    dsimp only [x₀]; rw [projAll_pureTensor]; simp_rw [show projCell u₀ = u₀ from sc.u₀_proj]
  have hx₀_ε : evalTuple x₀ = 1 := by
    dsimp only [x₀]; rw [evalTuple_pureTensor, Finset.prod_eq_one fun _ _ ↦ sc.u₀_ε]
  let sQ0 (a : TrivMod R E) : QSub 0 :=
    ⟨a.val • x₀, ⟨fun σ hσ ↦ hx₀_supp σ (Finsupp.support_smul hσ), by rw [map_smul, hx₀_proj]⟩⟩
  have hεQ_surj : Function.Surjective εQ := fun a ↦ ⟨sQ0 a, TrivMod.ext <| by
    change evalTuple (a.val • x₀) = a.val; rw [map_smul, hx₀_ε, smul_eq_mul, mul_one]⟩
  let prefixEta (k : ℕ) : TupleMod R G B cd.m →ₗ[R] TupleMod R G B cd.m :=
    (compOps (fun _ ↦ singleEta) k).comp projAll
  have prefixEta_zero : prefixEta 0 = projAll := by
    dsimp only [prefixEta]; rw [compOps_zero, id_comp]
  have prefixEta_succ (k : Fin cd.m) :
      (slotOp k singleEta).comp (prefixEta k.val) = prefixEta (k.val + 1) := by
    dsimp only [prefixEta]; rw [compOps_succ_of_lt _ k.isLt, Fin.eta, ← comp_assoc]
  have signSlotOp_comm_eta (T : CellMod R G B →ₗ[R] CellMod R G B)
      (hT_proj : projCell.comp T = T.comp projCell) (m' : ℕ) (j : Fin cd.m) (hmj : m' ≤ j.val) :
      (signSlotOp deg j T).comp (prefixEta m') = (prefixEta m').comp (signSlotOp deg j T) := by
    dsimp only [prefixEta, projAll]
    rw [← comp_assoc, ← compOps_comm_signSlotOp_of_le deg singleEta T singleEta_supp_deg hmj,
      comp_assoc, comp_assoc,
      (compOps_comm_signSlotOp deg projCell T projCell_supp_deg hT_proj cd.m j).symm]
  have prefixEta_idem_left {j : Fin cd.m} {k : ℕ} (hjk : j.val < k) :
      (slotOp j singleEta).comp (prefixEta k) = prefixEta k := by
    dsimp only [prefixEta]; rw [← comp_assoc, compOps_const_idem singleEta singleEta_sq j k hjk]
  have prefixEta_idem_right {j : Fin cd.m} {k : ℕ} (hjk : j.val < k) :
      (prefixEta k).comp (slotOp j singleEta) = prefixEta k := by
    dsimp only [prefixEta, projAll]
    rw [comp_assoc, compOps_comm_slotOp (fun _ : Fin cd.m ↦ projCell) singleEta
        (fun _ ↦ projCell_comp_eta.trans eta_comp_projCell.symm) cd.m j,
      ← comp_assoc, compOps_comm_slotOp (fun _ ↦ singleEta) singleEta (fun _ ↦ rfl) k j,
      compOps_const_idem singleEta singleEta_sq j k hjk]
  have slotOp_projCell_prefixEta (k : Fin cd.m) :
      (slotOp k projCell).comp (prefixEta k.val) = prefixEta k.val := by
    dsimp only [prefixEta, projAll]
    rw [← comp_assoc, (compOps_comm_slotOp (fun _ ↦ singleEta) projCell
        (fun _ ↦ eta_comp_projCell.trans projCell_comp_eta.symm) k.val k).symm,
      comp_assoc, compOps_const_idem projCell projCell_sq k cd.m k.isLt]
  let sTot : TupleMod R G B cd.m →ₗ[R] TupleMod R G B cd.m :=
    ∑ k : Fin cd.m, (signSlotOp deg k sP).comp (prefixEta k.val)
  have hsTot_projAll_left : projAll.comp sTot = sTot := by
    have hproj_comm (m' : ℕ) : projAll.comp (prefixEta m') = prefixEta m' := by
      induction m' with
      | zero => rw [prefixEta_zero, projAll_sq]
      | succ m' ih =>
        dsimp only [prefixEta]
        by_cases hm' : m' < cd.m
        · rw [compOps_succ_of_lt _ hm']; dsimp only [projAll]
          rw [← comp_assoc, ← comp_assoc, compOps_comm_slotOp (fun _ : Fin cd.m ↦ projCell)
              singleEta (fun _ ↦ projCell_comp_eta.trans eta_comp_projCell.symm) cd.m ⟨m', hm'⟩,
            comp_assoc]
          exact congrArg (LinearMap.comp _) ih
        · rw [compOps_succ_of_le _ (Nat.le_of_not_lt hm')]; exact ih
    simp only [sTot, lm_comp_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [projAll]
    rw [← comp_assoc, compOps_comm_signSlotOp deg projCell sP projCell_supp_deg
      (sc.projCell_comp_homotopy.trans sc.homotopy_comp_projCell.symm) cd.m k,
      comp_assoc, hproj_comm]
  have hdTot_sq : dTot.comp dTot = 0 := by
    simp only [dTot, lm_comp_sum, lm_sum_comp]
    refine sum_pair_antisymm cd.m _
      (fun j ↦ by rw [signSlotOp_comp_self, sc.singleDiff_sq, slotOp_zero])
      (fun j k hkj ↦ (add_comm _ _).trans (signSlotOp_anticomm deg dP dP
        (fun c c' hc' ↦ Or.inr (singleDiff_supp_deg c c' hc')) hkj))
  have hhom_id : dTot.comp sTot + sTot.comp dTot = projAll - prefixEta cd.m := by
    have hsum_eq : dTot.comp sTot + sTot.comp dTot = ∑ k : Fin cd.m, ∑ j : Fin cd.m,
        ((signSlotOp deg j dP).comp ((signSlotOp deg k sP).comp (prefixEta k.val)) +
         ((signSlotOp deg k sP).comp (prefixEta k.val)).comp (signSlotOp deg j dP)) := by
      simp only [dTot, sTot, lm_comp_sum, lm_sum_comp]
      conv_lhs => arg 2; rw [Finset.sum_comm]
      simp_rw [← Finset.sum_add_distrib]
    rw [hsum_eq]
    have hterm : ∀ k : Fin cd.m, ∑ j : Fin cd.m,
        ((signSlotOp deg j dP).comp ((signSlotOp deg k sP).comp (prefixEta k.val)) +
         ((signSlotOp deg k sP).comp (prefixEta k.val)).comp (signSlotOp deg j dP)) =
        prefixEta k.val - prefixEta (k.val + 1) := fun k ↦ by
      rw [Finset.sum_eq_single k]
      · have h1 : (signSlotOp deg k dP).comp ((signSlotOp deg k sP).comp (prefixEta k.val)) =
            (slotOp k (dP.comp sP)).comp (prefixEta k.val) := by
          rw [← comp_assoc, signSlotOp_comp_self]
        have h2 : ((signSlotOp deg k sP).comp (prefixEta k.val)).comp (signSlotOp deg k dP) =
            (slotOp k (sP.comp dP)).comp (prefixEta k.val) := by
          rw [comp_assoc, ← signSlotOp_comm_eta dP
              (projCell_comp_diff.trans diff_comp_projCell.symm) k.val k le_rfl,
            ← comp_assoc, signSlotOp_comp_self]
        rw [h1, h2, ← LinearMap.add_comp, ← slotOp_add, sc.single_homotopy_eq, slotOp_sub,
          LinearMap.sub_comp, slotOp_projCell_prefixEta, prefixEta_succ]
      · intro j _ hjk; rcases lt_or_gt_of_ne hjk with hlt | hgt
        · have heq := eq_neg_of_add_eq_zero_right (signSlotOp_anticomm deg sP dP
            (fun c c' hc' ↦ Or.inr (singleDiff_supp_deg c c' hc')) hlt)
          have ht1 : (signSlotOp deg j dP).comp
              ((signSlotOp deg k sP).comp (prefixEta k.val)) = 0 := by
            have hz : (signSlotOp deg j dP).comp
                ((slotOp j singleEta).comp (prefixEta k.val)) = 0 := by
              rw [← comp_assoc, signSlotOp_comp_slotOp_zero deg j sc.singleDiff_comp_eta,
                LinearMap.zero_comp]
            rw [← comp_assoc, heq, LinearMap.neg_comp, comp_assoc, ← prefixEta_idem_left hlt, hz,
              LinearMap.comp_zero, neg_zero]
          have ht2 : ((signSlotOp deg k sP).comp (prefixEta k.val)).comp
              (signSlotOp deg j dP) = 0 := by
            rw [comp_assoc, ← prefixEta_idem_right hlt, comp_assoc,
              slotOp_comp_signSlotOp_zero deg j sc.singleEta_comp_diff,
              LinearMap.comp_zero, LinearMap.comp_zero]
          rw [ht1, ht2, zero_add]
        · have hcomm := signSlotOp_comm_eta dP
            (projCell_comp_diff.trans diff_comp_projCell.symm) k.val j hgt.le
          have hanti := signSlotOp_anticomm deg dP sP
            (fun c c' hc' ↦ Or.inl (singleHomotopy_supp_deg c c' hc')) hgt
          rw [← comp_assoc, show ((signSlotOp deg k sP).comp (prefixEta k.val)).comp
              (signSlotOp deg j dP) = ((signSlotOp deg k sP).comp (signSlotOp deg j dP)).comp
              (prefixEta k.val) by rw [comp_assoc, ← hcomm, ← comp_assoc],
            ← LinearMap.add_comp, hanti, LinearMap.zero_comp]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    simp_rw [hterm]
    have htel (n : ℕ) (hn : n ≤ cd.m) :
        (∑ k : Fin cd.m, if k.val < n then prefixEta k.val - prefixEta (k.val + 1) else 0) =
          projAll - prefixEta n := by
      induction n with
      | zero => simp [prefixEta_zero]
      | succ n ih =>
        have hstep (k : Fin cd.m) :
            (if k.val < n + 1 then prefixEta k.val - prefixEta (k.val + 1) else 0) =
            (if k.val < n then prefixEta k.val - prefixEta (k.val + 1) else 0) +
            (if k = ⟨n, hn⟩ then prefixEta n - prefixEta (n + 1) else 0) := by
          by_cases hk1 : k = ⟨n, hn⟩
          · subst hk1; simp
          · have hk2 : k.val ≠ n := fun h ↦ hk1 (Fin.ext h)
            have hlt : k.val < n + 1 ↔ k.val < n := by omega
            simp only [hk1, ↓reduceIte, add_zero, hlt]
        simp_rw [hstep, Finset.sum_add_distrib, ih (Nat.le_of_lt hn),
          Finset.sum_ite_eq']; simp [sub_add_sub_cancel]
    simpa using htel cd.m le_rfl
  have hprefixEta_full (x : TupleMod R G B cd.m) : prefixEta cd.m x = evalTuple x • x₀ := by
    have hlin : prefixEta cd.m =
        (LinearMap.toSpanSingleton R (TupleMod R G B cd.m) x₀).comp evalTuple := by
      refine lhom_ext_one fun σ ↦ ?_
      rw [comp_apply, comp_apply, LinearMap.toSpanSingleton_apply, evalTuple_single, one_mul,
        show single σ (1 : R) = pureTensor (fun j ↦ single (σ j) 1) by
          rw [pureTensor_single, Finset.prod_const_one],
        show (compOps (fun _ ↦ singleEta) cd.m) (projAll (pureTensor (fun j ↦ single (σ j) 1))) =
          pureTensor (fun j ↦ singleEta (projCell (single (σ j) 1))) by
          rw [projAll_pureTensor, compOps_pureTensor]; congr 1; funext j; simp [j.isLt]]
      simp_rw [show ∀ c, singleEta (projCell (single c 1)) = εSingle (single c 1) • u₀ from
        sc.singleEta_proj_eq]
      ext τ; simp only [x₀, pureTensor_apply, Finsupp.smul_apply, smul_eq_mul,
        Finset.prod_mul_distrib]
    exact LinearMap.congr_fun hlin x
  have hsTot_deg : ∀ (n : ℕ) (x : QSub n), sTot x.1 ∈ QSub (n + 1) := fun n x ↦ by
    refine ⟨fun τ hτ ↦ ?_, by rw [← comp_apply, hsTot_projAll_left]⟩
    rw [← Finsupp.sum_single x.1, Finsupp.sum, map_sum] at hτ
    rcases mem_supp_sum hτ with ⟨σ, hσ, h1⟩; dsimp only [sTot] at h1; rw [LinearMap.sum_apply] at h1
    rcases mem_supp_sum h1 with ⟨k, _, h2⟩; rw [comp_apply] at h2; dsimp only [prefixEta] at h2
    rw [comp_apply, show single σ (x.1 σ) = x.1 σ • single σ 1 by simp [Finsupp.smul_single],
      map_smul, map_smul, map_smul] at h2
    have h2' := Finsupp.support_smul h2
    rw [show single σ (1 : R) = pureTensor (fun j ↦ single (σ j) 1) by
          rw [pureTensor_single, Finset.prod_const_one],
        projAll_pureTensor, compOps_pureTensor] at h2'
    set f : Fin cd.m → CellMod R G B := fun j ↦
      if j.val < k.val then singleEta (projCell (single (σ j) 1)) else projCell (single (σ j) 1)
    have hf_deg : ∀ j c', c' ∈ (f j).support → deg c' = deg (σ j) := fun j c' hc' ↦ by
      dsimp only [f] at hc'; split_ifs at hc'
      · rw [← comp_apply, eta_comp_projCell] at hc'; exact singleEta_supp_deg (σ j) c' hc'
      · exact projCell_supp_deg (σ j) c' hc'
    rw [pureTensor_eq_sum, map_sum] at h2'
    rcases mem_supp_sum h2' with ⟨ρ, hρ, h3⟩; rw [signSlotOp_single] at h3
    rcases Finset.mem_image.mp (Finsupp.mapDomain_support (Finsupp.support_smul h3))
      with ⟨c', hc', rfl⟩
    have hρ_mem := Fintype.mem_piFinset.mp hρ
    have hρ_deg : ∀ j, deg (ρ j) = deg (σ j) := fun j ↦ hf_deg j (ρ j) (hρ_mem j)
    have hc'deg := singleHomotopy_supp_deg (ρ k) c' hc'
    have htot_ρ : totalDeg deg ρ = n := by
      rw [totalDeg_eq_sum, Finset.sum_congr rfl fun j _ ↦ hρ_deg j]; exact x.2.1 σ hσ
    have htot_upd := totalDeg_update deg ρ k c'; dsimp only [deg] at *; omega
  have heval_dTot (x : TupleMod R G B cd.m) : evalTuple (dTot x) = 0 := by
    have hlin : evalTuple.comp dTot = 0 := by
      refine lhom_ext_one fun σ ↦ ?_
      rw [comp_apply, LinearMap.zero_apply]; dsimp only [dTot]; rw [LinearMap.sum_apply, map_sum]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [signSlotOp_single, map_smul]; generalize hf : dP (single (σ k) 1) = f
      have hsum : f = ∑ c' ∈ f.support, single c' (f c') := (Finsupp.sum_single f).symm
      have hε : evalTuple (f.mapDomain (update σ k)) = 0 := by
        rw [hsum, mapDomain_fsum, map_sum]; simp_rw [Finsupp.mapDomain_single, evalTuple_single]
        have hfac (c' : SCell G B) : (∏ j : Fin cd.m, εSingle (single (update σ k c' j) 1)) =
            εSingle (single c' 1) * ∏ j ∈ Finset.univ.erase k, εSingle (single (σ j) 1) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), Function.update_self]
          congr 1; exact Finset.prod_congr rfl fun j hj ↦ by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        simp_rw [hfac, ← mul_assoc, ← Finset.sum_mul]
        have hε_f : εSingle f = 0 := by rw [← hf]; exact sc.εSingle_diff (σ k)
        have hsum_ε : ∑ c' ∈ f.support, f c' * εSingle (single c' 1) = εSingle f := by
          conv_rhs => rw [hsum, map_sum]
          refine Finset.sum_congr rfl fun c' _ ↦ ?_
          rw [show single c' (f c') = f c' • single c' 1 by simp [Finsupp.smul_single], map_smul,
            smul_eq_mul]
        rw [hsum_ε, hε_f, zero_mul]
      rw [hε, smul_zero]
    exact LinearMap.congr_fun hlin x
  have hexQ0 : LinearMap.range (dQ 0) = LinearMap.ker εQ := by
    ext x; simp only [LinearMap.mem_range, LinearMap.mem_ker]; constructor
    · rintro ⟨y, rfl⟩; exact TrivMod.ext (heval_dTot y.1)
    · intro hx; have heval_x : evalTuple x.1 = 0 := congrArg TrivMod.val hx
      have hd_x : dTot x.1 = 0 := by
        rw [← Finsupp.sum_single x.1, Finsupp.sum, map_sum]; refine Finset.sum_eq_zero fun σ hσ ↦ ?_
        rw [show single σ (x.1 σ) = x.1 σ • single σ 1 by simp [Finsupp.smul_single], map_smul]
        dsimp only [dTot]
        rw [LinearMap.sum_apply, Finset.sum_eq_zero fun k _ ↦ ?_, smul_zero]
        rw [signSlotOp_single]
        have hdeg0 : deg (σ k) = 0 := (Finset.sum_eq_zero_iff.mp (x.2.1 σ hσ)) k (Finset.mem_univ k)
        have hd_zero : dP (single (σ k) 1) = 0 := by
          ext c'; by_contra hc'
          have := singleDiff_supp_deg (σ k) c' (Finsupp.mem_support_iff.mpr hc')
          dsimp only [deg] at hdeg0; omega
        rw [hd_zero, Finsupp.mapDomain_zero, smul_zero]
      exact ⟨⟨sTot x.1, hsTot_deg 0 x⟩, Subtype.ext <| by
        change dTot (sTot x.1) = x.1
        simpa [hd_x, x.2.2, hprefixEta_full, heval_x] using LinearMap.congr_fun hhom_id x.1⟩
  have hexQs (n : ℕ) : LinearMap.range (dQ (n + 1)) = LinearMap.ker (dQ n) := by
    ext x; simp only [LinearMap.mem_range, LinearMap.mem_ker]; constructor
    · rintro ⟨y, rfl⟩; exact Subtype.ext (LinearMap.congr_fun hdTot_sq y.1)
    · intro hx; have hd_x : dTot x.1 = 0 := congrArg Subtype.val hx
      have heval_x : evalTuple x.1 = 0 := by
        rw [← Finsupp.sum_single x.1, Finsupp.sum, map_sum]; refine Finset.sum_eq_zero fun σ hσ ↦ ?_
        rw [show single σ (x.1 σ) = x.1 σ • single σ 1 by simp [Finsupp.smul_single], map_smul,
          evalTuple_single, one_mul]
        have htot : totalDeg deg σ = n + 1 := x.2.1 σ hσ
        obtain ⟨j, hj⟩ : ∃ j : Fin cd.m, 0 < deg (σ j) := by
          by_contra hall; push Not at hall
          have hz : totalDeg deg σ = 0 := Finset.sum_eq_zero fun j _ ↦ by have := hall j; omega
          omega
        rw [Finset.prod_eq_zero (Finset.mem_univ j) (sc.εSingle_pos_deg (σ j) hj), smul_zero]
      exact ⟨⟨sTot x.1, hsTot_deg (n + 1) x⟩, Subtype.ext <| by
        change dTot (sTot x.1) = x.1
        simpa [hd_x, x.2.2, hprefixEta_full, heval_x] using LinearMap.congr_fun hhom_id x.1⟩
  exact ⟨@BoundedProjRes.mk RE _ (TrivMod R E) _ _ (G.index * bound) (fun n ↦ QSub n)
    (fun _ ↦ inferInstance) (fun _ ↦ inferInstance) hQ_proj dQ εQ hεQ_surj hexQ0 hexQs hQ_sub⟩

/-- **Serre's tensor-induction theorem**: if `E` is a torsion-free group, `G ≤ E` is a subgroup
of finite index, and the trivial `R[G]`-module `TrivMod R G` admits a bounded projective
`R[G]`-resolution of length `bound`, then `TrivMod R E` admits a bounded projective
`R[E]`-resolution of length `G.index * bound`. -/
public theorem exists_bounded_proj_res {R : Type u} [CommRing R] {E : Type v} [Group E]
    (hE_tf : IsMulTorsionFree E) (G : Subgroup E) [G.FiniteIndex] {bound : ℕ}
    (res : BoundedProjRes (MonoidAlgebra R G) (TrivMod R G) bound) :
    Nonempty (BoundedProjRes (MonoidAlgebra R E) (TrivMod R E) (G.index * bound)) :=
  exists_bounded_proj_res_aux hE_tf G res (mkCosetData G)
    (mkSingleCellData_of G res (mkBaseHomotopyData G res) (mkDegCellData G res))

end SerreProof

section NonVacuity
@[reducible] private def nonVacC (R : Type) : ℕ → Type | 0 | 1 => R | _ + 2 => PUnit
private instance (R : Type) [AddCommGroup R] : ∀ n, AddCommGroup (nonVacC R n)
  | 0 | 1 => inferInstanceAs (AddCommGroup R) | _ + 2 => inferInstanceAs (AddCommGroup PUnit)
private instance (R : Type) [Ring R] : ∀ n, Module R (nonVacC R n)
  | 0 | 1 => inferInstanceAs (Module R R) | _ + 2 => inferInstanceAs (Module R PUnit)
private instance (R : Type) [Ring R] : ∀ n, Module.Projective R (nonVacC R n)
  | 0 | 1 => inferInstanceAs (Module.Projective R R)
  | _ + 2 => inferInstanceAs (Module.Projective R PUnit)

private example :
    ∃ (G : Subgroup (Multiplicative ℤ)), G.FiniteIndex ∧ IsMulTorsionFree (Multiplicative ℤ) ∧
      Nonempty (BoundedProjRes (MonoidAlgebra ℤ G) (TrivMod ℤ G) 1) ∧
      Nonempty (BoundedProjRes (MonoidAlgebra ℤ (Multiplicative ℤ))
        (TrivMod ℤ (Multiplicative ℤ)) (G.index * 1)) := by
  let G : Subgroup (Multiplicative ℤ) := ⊤
  have htf : IsMulTorsionFree (Multiplicative ℤ) :=
    isMulTorsionFree_iff_not_isOfFinOrder.mpr fun {x} hx ⟨n, hn, hp⟩ ↦
      (mul_eq_zero.mp (by simpa [zsmul_eq_mul] using congrArg Multiplicative.toAdd hp)).elim
        (fun h0 ↦ hn.ne' (Int.natCast_eq_zero.mp h0))
        (fun h0 ↦ hx (Equiv.injective Multiplicative.toAdd (h0.trans rfl)))
  let R := MonoidAlgebra ℤ G; let t : G := ⟨Multiplicative.ofAdd 1, trivial⟩
  let w : R := MonoidAlgebra.single t (1 : ℤ) - 1
  let aug := PaperLib.MonoidAlgebra.augmentationHom ℤ G
  have hex0 (x : R) : (∃ y : R, w * y = x) ↔ aug x = 0 := by
    have hpow (s : G) (hs : ∃ u : R, w * u = MonoidAlgebra.single s (1 : ℤ) - 1) (m : ℕ) :
        ∃ u : R, w * u = MonoidAlgebra.single (s ^ m) (1 : ℤ) - 1 := by
      induction m with
      | zero => exact ⟨0, by rw [pow_zero, ← MonoidAlgebra.one_def, sub_self, mul_zero]⟩
      | succ m ih =>
        obtain ⟨q, hq⟩ := ih; obtain ⟨u, hu⟩ := hs
        refine ⟨u * MonoidAlgebra.single (s ^ m) (1 : ℤ) + q, ?_⟩
        rw [mul_add, ← mul_assoc, hu, hq, sub_mul, one_mul, MonoidAlgebra.single_mul_single,
          one_mul, pow_succ']; ring
    have hti1 : ∃ u : R, w * u = MonoidAlgebra.single t⁻¹ (1 : ℤ) - 1 :=
      ⟨-MonoidAlgebra.single t⁻¹ (1 : ℤ), by
        dsimp only [w]; rw [mul_neg, sub_mul, one_mul, MonoidAlgebra.single_mul_single,
          mul_inv_cancel, one_mul, ← MonoidAlgebra.one_def]; ring⟩
    have hgen (g : G) : ∃ u : R, w * u = MonoidAlgebra.single g (1 : ℤ) - 1 := by
      rcases le_or_gt 0 (Multiplicative.toAdd g.1) with hk0 | hk0
      · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hk0
        rw [show g = t ^ m from Subtype.ext (Multiplicative.toAdd.injective (by simp [t, hm]))]
        exact hpow t ⟨1, mul_one _⟩ m
      · obtain ⟨m, hm⟩ : ∃ m : ℕ, Multiplicative.toAdd g.1 = -(m : ℤ) :=
          ⟨(-Multiplicative.toAdd g.1).toNat, by omega⟩
        rw [show g = t⁻¹ ^ m from Subtype.ext (Multiplicative.toAdd.injective (by simp [t, hm]))]
        exact hpow t⁻¹ hti1 m
    have hmem (x : R) : ∃ y : R, w * y = x - aug x • (1 : R) := by
      induction x using MonoidAlgebra.induction_linear with
      | zero => exact ⟨0, by simp⟩
      | add _ _ h₁ h₂ => obtain ⟨y₁, h₁⟩ := h₁; obtain ⟨y₂, h₂⟩ := h₂
                         exact ⟨y₁ + y₂, by rw [mul_add, h₁, h₂, map_add, add_smul]; abel⟩
      | single g a =>
        obtain ⟨u, hu⟩ := hgen g; refine ⟨a • u, ?_⟩; dsimp only [aug]
        rw [mul_smul_comm, hu, PaperLib.MonoidAlgebra.augmentationHom_single, smul_sub,
          MonoidAlgebra.smul_single]; simp
    refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun hx ↦ by simpa [hx] using hmem x⟩
    rw [← hy, map_mul, show aug w = 0 by simp [w, aug, MonoidAlgebra.augmentationHom_single],
      zero_mul]
  have hd0_inj (y : R) (hy : w * y = 0) : y = 0 := by
    by_contra hy0
    let S : Finset ℤ := y.coeff.support.image (fun g : G ↦ Multiplicative.toAdd g.1)
    have hS : S.Nonempty :=
      (Finsupp.support_nonempty_iff.mpr fun h ↦ hy0 (MonoidAlgebra.coeff_injective h)).image _
    obtain ⟨gm, hgm_supp, hgm_eq⟩ := Finset.mem_image.mp (S.max'_mem hS)
    have hmul (x : R) (h : G) : (MonoidAlgebra.single t (1 : ℤ) * x).coeff (t * h) = x.coeff h := by
      induction x using MonoidAlgebra.induction_linear with
      | zero => simp | add _ _ h₁ h₂ => rw [mul_add]; simp [h₁, h₂]
      | single _ _ => rw [MonoidAlgebra.single_mul_single, one_mul]; simp [Finsupp.single_apply]
    have hnot : t * gm ∉ y.coeff.support := fun hmem ↦ by
      have := S.le_max' _ (Finset.mem_image_of_mem _ hmem)
      have : Multiplicative.toAdd (t * gm).1 = S.max' hS + 1 := by simp [t, toAdd_mul, hgm_eq]; ring
      omega
    exact absurd (by
      rw [← hmul y gm, show MonoidAlgebra.single t (1 : ℤ) * y = y from
        sub_eq_zero.mp (by simpa [w, sub_mul, one_mul] using hy)] : y.coeff gm = y.coeff (t * gm))
      (by rw [Finsupp.notMem_support_iff.mp hnot]; exact Finsupp.mem_support_iff.mp hgm_supp)
  let res1 : BoundedProjRes R (TrivMod ℤ G) 1 :=
    { C := nonVacC R
      dC := fun n ↦ match n with
        | 0 => { toFun := fun x ↦ (w * x : R), map_add' := fun x y ↦ mul_add w x y,
                 map_smul' := fun r x ↦ mul_left_comm w r x }
        | _ + 1 => 0
      εC := { toFun := fun x ↦ TrivMod.of (aug x),
              map_add' := fun x y ↦ TrivMod.ext (map_add aug x y),
              map_smul' := fun r x ↦ TrivMod.ext (map_mul aug r x) }
      hεC_surj := fun a ↦ ⟨MonoidAlgebra.single 1 a.val, TrivMod.ext
        (by simp [aug, PaperLib.MonoidAlgebra.augmentationHom_single])⟩
      hexC0 := Submodule.ext fun x ↦ (hex0 x).trans
        ⟨fun h ↦ mem_ker.mpr (TrivMod.ext h), fun h ↦ congrArg TrivMod.val (mem_ker.mp h)⟩
      hexCs := fun n ↦ match n with
        | 0 => by rw [LinearMap.range_zero, eq_comm, Submodule.eq_bot_iff]
                  exact fun x hx ↦ hd0_inj x (mem_ker.mp hx)
        | _ + 1 => Submodule.ext fun x ↦ ⟨fun _ ↦ mem_ker.mpr rfl,
          fun _ ↦ ⟨0, Subsingleton.elim (α := PUnit) _ x⟩⟩
      hSub := fun n hn ↦ match n, hn with
        | 0, h | 1, h => by omega | _ + 2, _ => inferInstanceAs (Subsingleton PUnit) }
  exact ⟨G, inferInstance, htf, ⟨res1⟩, exists_bounded_proj_res htf G res1⟩
end NonVacuity
end PaperLib.GroupTheory.Cohomology
