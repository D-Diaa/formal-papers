module

public import PaperLib.AlgebraicGeometry.DegenerationsUnobstructedFano.SmoothFano
public import PaperLib.AlgebraicGeometry.ProjectiveSpace.Charts
public import PaperLib.AlgebraicGeometry.Threefold.Basic

import PaperLib.AlgebraicGeometry.ProjectiveSpace.PuncturedCone
import Mathlib.RingTheory.Kaehler.Polynomial
import TauCeti.AlgebraicGeometry.Modules.AffineRestriction
import TauCeti.AlgebraicGeometry.Modules.Differentials.Restriction
import TauCeti.AlgebraicGeometry.Modules.Differentials.Spec
import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Affine
import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Restriction
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Quasicoherent
import TauCeti.LinearAlgebra.ExteriorPower.Basis
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison

/-!
# Canonical Sheaf of Projective Space

This module computes the canonical sheaf `ω_{ℙ^d_k / k}` for all `d : ℕ` over an arbitrary field
`k` directly by gluing standard chart top differential forms
`(-1)^i • d(X_0 / X_i) ∧ ⋯ ∧ d(X_d / X_i)` on `D₊(X_i)`:

* `AlgebraicGeometry.projectiveSpaceMvCanonicalIso`:
  `𝒪_{ℙ(Fin (d + 1); k)}(-(d + 1)) ≅ ω_{ℙ(Fin (d + 1); k) / k}`.
* `AlgebraicGeometry.projectiveSpaceSymCanonicalIso`:
  `𝒪_{Proj Sym(k^{d+1})}(-(d + 1)) ≅ ω_{Proj Sym(k^{d+1}) / k}`.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace HomogeneousLocalization
open AlgebraicGeometry TauCeti.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace AlgebraicGeometry

/-! ### 1. Cyclic Permutations and Alternating-Map Helpers -/

section Combinatorics

private def cycleShift (d a : ℕ) : ∀ (k : ℕ), a + k < d → Equiv.Perm (Fin d)
  | 0, _ => 1
  | k + 1, h =>
      cycleShift d a k (by omega) *
        Equiv.swap ⟨a + k, by omega⟩ ⟨a + k + 1, by omega⟩

private lemma sign_cycleShift (d a : ℕ) :
    ∀ (k : ℕ) (h : a + k < d),
      Equiv.Perm.sign (cycleShift d a k h) = (-1 : ℤˣ) ^ k
  | 0, _ => by simp [cycleShift]
  | k + 1, h => by
      have hne : (⟨a + k, by omega⟩ : Fin d) ≠ ⟨a + k + 1, by omega⟩ := by
        intro heq
        have := congrArg Fin.val heq
        dsimp only at this
        omega
      rw [cycleShift, map_mul, sign_cycleShift d a k (by omega), Equiv.Perm.sign_swap hne,
        pow_succ]

private lemma cycleShift_apply_lt (d a : ℕ) :
    ∀ (k : ℕ) (h : a + k < d) (r : Fin d), r.val < a → cycleShift d a k h r = r
  | 0, _, _, _ => by simp [cycleShift]
  | k + 1, h, r, hr => by
      rw [cycleShift, Equiv.Perm.mul_apply]
      have h1 : r ≠ ⟨a + k, by omega⟩ := by
        intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
      have h2 : r ≠ ⟨a + k + 1, by omega⟩ := by
        intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      exact cycleShift_apply_lt d a k (by omega) r hr

private lemma cycleShift_apply_gt (d a : ℕ) :
    ∀ (k : ℕ) (h : a + k < d) (r : Fin d), a + k < r.val → cycleShift d a k h r = r
  | 0, _, _, _ => by simp [cycleShift]
  | k + 1, h, r, hr => by
      rw [cycleShift, Equiv.Perm.mul_apply]
      have h1 : r ≠ ⟨a + k, by omega⟩ := by
        intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
      have h2 : r ≠ ⟨a + k + 1, by omega⟩ := by
        intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      exact cycleShift_apply_gt d a k (by omega) r (by omega)

private lemma cycleShift_apply_between (d a : ℕ) :
    ∀ (k : ℕ) (h : a + k < d) (r : Fin d),
      a ≤ r.val → r.val < a + k → (cycleShift d a k h r).val = r.val + 1
  | 0, _, _, h1, h2 => by omega
  | k + 1, h, r, h1, h2 => by
      rw [cycleShift, Equiv.Perm.mul_apply]
      by_cases hrk : r.val = a + k
      · have heq : r = ⟨a + k, by omega⟩ := Fin.ext hrk
        rw [heq, Equiv.swap_apply_left]
        have hgt := cycleShift_apply_gt d a k (by omega) ⟨a + k + 1, by omega⟩
          (by dsimp only; omega)
        rw [hgt]
      · have hne1 : r ≠ ⟨a + k, by omega⟩ := fun heq ↦ hrk (congrArg Fin.val heq)
        have hne2 : r ≠ ⟨a + k + 1, by omega⟩ := by
          intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        exact cycleShift_apply_between d a k (by omega) r h1 (by omega)

private lemma cycleShift_apply_end (d a : ℕ) :
    ∀ (k : ℕ) (h : a + k < d),
      (cycleShift d a k h ⟨a + k, h⟩).val = a
  | 0, _ => by simp [cycleShift]
  | k + 1, h => by
      have heq : (⟨a + (k + 1), h⟩ : Fin d) = ⟨a + k + 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [cycleShift, Equiv.Perm.mul_apply, heq, Equiv.swap_apply_right]
      exact cycleShift_apply_end d a k (by omega)

private lemma succAbove_cycleShift_eq {d : ℕ} {i j : Fin (d + 1)} (hij : i < j)
    (r : Fin d) (hr : r ≠ ⟨j.val - 1, by omega⟩) :
    j.succAbove (cycleShift d i.val (j.val - 1 - i.val) (by omega) r) = i.succAbove r := by
  have hi_lt : i.val < j.val := hij
  have hk : i.val + (j.val - 1 - i.val) = j.val - 1 := by omega
  set σ := cycleShift d i.val (j.val - 1 - i.val) (by omega)
  apply Fin.ext
  by_cases hlt : r.val < i.val
  · have hσ : σ r = r := cycleShift_apply_lt d i.val _ (by omega) r hlt
    rw [hσ]
    have h1 : r.castSucc < i := hlt
    have h2 : r.castSucc < j := lt_trans hlt hi_lt
    simp [Fin.succAbove_of_castSucc_lt, h1, h2]
  · by_cases hmid : r.val < j.val - 1
    · have hσ : (σ r).val = r.val + 1 :=
        cycleShift_apply_between d i.val _ (by omega) r (by omega) (by omega)
      have h1 : i ≤ r.castSucc := Nat.le_of_not_lt hlt
      have h2 : (σ r).castSucc < j := by
        change (σ r).val < j.val
        omega
      rw [Fin.succAbove_of_le_castSucc i r h1, Fin.succAbove_of_castSucc_lt j (σ r) h2]
      simpa using hσ
    · have hgt : j.val - 1 < r.val := by
        have hne : r.val ≠ j.val - 1 := fun heq ↦ hr (Fin.ext heq)
        omega
      have hσ : σ r = r := cycleShift_apply_gt d i.val _ (by omega) r (by omega)
      rw [hσ]
      have h1 : i ≤ r.castSucc := Nat.le_of_not_lt hlt
      have h2 : j ≤ r.castSucc := by
        change j.val ≤ r.val
        omega
      simp [Fin.succAbove_of_le_castSucc, h1, h2]

private lemma succAbove_cycleShift_end {d : ℕ} {i j : Fin (d + 1)} (hij : i < j) :
    j.succAbove (cycleShift d i.val (j.val - 1 - i.val) (by omega)
      ⟨j.val - 1, by omega⟩) = i := by
  have hi_lt : i.val < j.val := hij
  have heq : (⟨j.val - 1, by omega⟩ : Fin d) = ⟨i.val + (j.val - 1 - i.val), by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  have hval : (cycleShift d i.val (j.val - 1 - i.val) (by omega)
      ⟨j.val - 1, by omega⟩).val = i.val := by
    rw [heq]
    exact cycleShift_apply_end d i.val (j.val - 1 - i.val) (by omega)
  have hlt : (cycleShift d i.val (j.val - 1 - i.val) (by omega)
      ⟨j.val - 1, by omega⟩).castSucc < j := by
    change (cycleShift d i.val (j.val - 1 - i.val) (by omega)
      ⟨j.val - 1, by omega⟩).val < j.val
    omega
  apply Fin.ext
  rw [Fin.succAbove_of_castSucc_lt j _ hlt]
  simpa using hval

private lemma alternating_add_smul_finset {R M N : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] {d : ℕ}
    (f : AlternatingMap R M N (Fin d)) (r₀ : Fin d) (v : Fin d → M) (c : Fin d → R) :
    ∀ (S : Finset (Fin d)), r₀ ∉ S →
      f (fun r ↦ if r ∈ S then v r + c r • v r₀ else v r) = f v := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    simp
  | @insert a s ha ih =>
    intro hr₀
    have ha_ne : a ≠ r₀ := fun h ↦ hr₀ (h ▸ Finset.mem_insert_self a s)
    have hr₀s : r₀ ∉ s := fun h ↦ hr₀ (Finset.mem_insert_of_mem h)
    let w : Fin d → M := fun r ↦ if r ∈ s then v r + c r • v r₀ else v r
    have hw_a : w a = v a := by simp [w, ha]
    have hw_r0 : w r₀ = v r₀ := by simp [w, hr₀s]
    have hfun : (fun r ↦ if r ∈ insert a s then v r + c r • v r₀ else v r) =
        Function.update w a (w a + c a • w r₀) := by
      funext r
      by_cases hra : r = a
      · subst hra
        simp [hw_a, hw_r0]
      · simp [w, hra]
    rw [hfun, f.map_update_add, f.map_update_smul, Function.update_eq_self]
    have hzero : f (Function.update w a (w r₀)) = 0 := by
      refine f.map_eq_zero_of_eq _ (i := a) (j := r₀) ?_ ha_ne
      rw [Function.update_self, Function.update_of_ne ha_ne.symm]
    rw [hzero, smul_zero, add_zero]
    exact ih hr₀s

private lemma alternating_add_smul_eq {R M N : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] {d : ℕ}
    (f : AlternatingMap R M N (Fin d)) (r₀ : Fin d) (v : Fin d → M) (c : Fin d → R) :
    f (fun r ↦ if r = r₀ then v r₀ else v r + c r • v r₀) = f v := by
  classical
  have hfun : (fun r ↦ if r = r₀ then v r₀ else v r + c r • v r₀) =
      (fun r ↦ if r ∈ Finset.univ.erase r₀ then v r + c r • v r₀ else v r) := by
    funext r
    by_cases hr : r = r₀ <;> simp [hr]
  rw [hfun]
  exact alternating_add_smul_finset f r₀ v c (Finset.univ.erase r₀) (Finset.notMem_erase r₀ _)

end Combinatorics

/-! ### 2. Sheaf Wedge Product -/

section SheafWedge

/-- Typed wrapper for `(SheafOfModules.exteriorPower X.sheaf d).obj M` as an object of
`X.Modules`, shielding `rw` from `X.Modules` vs `SheafOfModules (ringCatSheaf X.sheaf)`
implicit-transparency mismatches. -/
private def extSheaf (X : Scheme.{u}) (M : X.Modules) (d : ℕ) : X.Modules :=
  (SheafOfModules.exteriorPower X.sheaf d).obj M

private def sheafWedgeMap (X : Scheme.{u}) (M : X.Modules) (d : ℕ) (U : X.Opens) :
    (PresheafOfModulesOfCommRing.obj (R := X.presheaf) M.val (op U)).exteriorPower d ⟶
      (extSheaf X M d).val.obj (op U) :=
  ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
      ((PresheafOfModulesOfCommRing.exteriorPower (R := X.presheaf) d).obj M.val)).app (op U) ≫
    (SheafOfModules.exteriorPowerIso (R := X.sheaf) d M).inv.val.app (op U)

private def sheafWedge (X : Scheme.{u}) (M : X.Modules) (d : ℕ) (U : X.Opens) :
    AlternatingMap Γ(X, U) Γ(M, U) Γ(extSheaf X M d, U) (Fin d) :=
  let L : ((PresheafOfModulesOfCommRing.obj (R := X.presheaf) M.val (op U)).exteriorPower d :
      Type u) →ₗ[Γ(X, U)] Γ(extSheaf X M d, U) :=
    (sheafWedgeMap X M d U).hom
  L.compAlternatingMap
    (ModuleCat.exteriorPower.mk
      (M := PresheafOfModulesOfCommRing.obj (R := X.presheaf) M.val (op U)))

private lemma sheafWedge_apply (X : Scheme.{u}) (M : X.Modules) (d : ℕ) (U : X.Opens)
    (ω : Fin d → Γ(M, U)) :
    sheafWedge X M d U ω =
      (SheafOfModules.exteriorPowerIso (R := X.sheaf) d M).inv.val.app (op U)
        (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
            ((PresheafOfModulesOfCommRing.exteriorPower (R := X.presheaf) d).obj M.val)).app
          (op U)
          (ModuleCat.exteriorPower.mk
            (M := PresheafOfModulesOfCommRing.obj (R := X.presheaf) M.val (op U)) ω)) := by
  dsimp only [sheafWedge, sheafWedgeMap, LinearMap.compAlternatingMap_apply]
  exact ModuleCat.comp_apply _ _ _

private lemma sheafWedge_map (X : Scheme.{u}) (M : X.Modules) (d : ℕ) {U V : X.Opens}
    (i : V ⟶ U) (ω : Fin d → Γ(M, U)) :
    (extSheaf X M d).presheaf.map i.op (sheafWedge X M d U ω) =
      sheafWedge X M d V (fun r ↦ M.presheaf.map i.op (ω r)) := by
  let Pext := (PresheafOfModulesOfCommRing.exteriorPower (R := X.presheaf) d).obj M.val
  let η := (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app Pext
  let e := (SheafOfModules.exteriorPowerIso (R := X.sheaf) d M).inv.val
  let m0 := ModuleCat.exteriorPower.mk
    (M := PresheafOfModulesOfCommRing.obj (R := X.presheaf) M.val (op U)) ω
  have h1 : (extSheaf X M d).presheaf.map i.op (e.app (op U) (η.app (op U) m0)) =
      e.app (op V) (((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj Pext).val.map
        i.op (η.app (op U) m0)) :=
    (ConcreteCategory.congr_hom (e.naturality i.op) (η.app (op U) m0)).symm
  have h2 : ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj Pext).val.map i.op
      (η.app (op U) m0) = η.app (op V) (Pext.map i.op m0) :=
    (ConcreteCategory.congr_hom (η.naturality i.op) m0).symm
  have h3 := PresheafOfModulesOfCommRing.exteriorPowerObjMap_mk
    (R := X.presheaf) M.val d i.op ω
  rw [sheafWedge_apply, sheafWedge_apply]
  exact h1.trans ((congrArg (e.app (op V)) h2).trans
    (congrArg (fun z ↦ e.app (op V) (η.app (op V) z)) h3))

end SheafWedge

/-! ### 3. Coordinate Sections and Chart Top Differential Forms -/

section ChartForms

variable (k : Type u) [Field k] (d : ℕ)

private abbrev 𝒜mv := MvPolynomial.homogeneousSubmodule (Fin (d + 1)) k

private abbrev Pmv := coordProjectiveSpace k (Fin (d + 1))

private abbrev Umv (i : Fin (d + 1)) : (Pmv k d).Opens := coordBasicOpen k (Fin (d + 1)) i

private abbrev Ωmv : (Pmv k d).Modules := (Pmv k d).relativeDifferentials k

private abbrev Λmv : (Pmv k d).Modules := extSheaf (Pmv k d) (Ωmv k d) d

private def Omv : (Pmv k d).Modules := Proj.twistingSheaf (𝒜mv k d) (-(d + 1 : ℤ))

private def coordAway (i a : Fin (d + 1)) : Away (𝒜mv k d) (MvPolynomial.X i) :=
  Away.mk (𝒜mv k d) (X_mem_homogeneousSubmodule_one k (Fin (d + 1)) i) 1 (MvPolynomial.X a)
    (by rw [one_smul]; exact X_mem_homogeneousSubmodule_one k (Fin (d + 1)) a)

private def coordSec (i a : Fin (d + 1)) : Γ(Pmv k d, Umv k d i) :=
  Proj.awayToSection (𝒜mv k d) (MvPolynomial.X i) (coordAway k d i a)

private lemma coordSec_val_apply (i a : Fin (d + 1)) (x : ProjectiveSpectrum.top (𝒜mv k d))
    (hx : x ∈ Proj.basicOpen (𝒜mv k d) (MvPolynomial.X i)) :
    ((Proj.awayToSection (𝒜mv k d) (MvPolynomial.X i) (coordAway k d i a)).1 ⟨x, hx⟩).val =
      Localization.mk (MvPolynomial.X a) ⟨MvPolynomial.X i, hx⟩ := by
  have h := Proj.val_awayToSection_mk_apply (𝒜 := 𝒜mv k d)
    (X_mem_homogeneousSubmodule_one k (Fin (d + 1)) i) 1 (MvPolynomial.X a)
    (by rw [one_smul]; exact X_mem_homogeneousSubmodule_one k (Fin (d + 1)) a) ⟨x, hx⟩
  refine h.trans (Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq ?_))
  simp

private lemma coordSec_overlap_mul (i j : Fin (d + 1)) :
    (Pmv k d).presheaf.map (homOfLE (inf_le_left : Umv k d i ⊓ Umv k d j ≤ Umv k d i)).op
        (coordSec k d i j) *
      (Pmv k d).presheaf.map (homOfLE (inf_le_right : Umv k d i ⊓ Umv k d j ≤ Umv k d j)).op
        (coordSec k d j i) = 1 := by
  refine Subtype.ext (funext fun x ↦ HomogeneousLocalization.val_injective _ ?_)
  erw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_one]
  have h1 := coordSec_val_apply k d i j x.1 x.2.1
  have h2 := coordSec_val_apply k d j i x.1 x.2.2
  refine (congrArg₂ (· * ·) h1 h2).trans ?_
  rw [Localization.mk_mul, ← Localization.mk_one]
  refine Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq ?_)
  simp only [Submonoid.coe_mul, OneMemClass.coe_one]
  ring

private lemma coordSec_overlap_eq (i j a : Fin (d + 1)) :
    (Pmv k d).presheaf.map (homOfLE (inf_le_left : Umv k d i ⊓ Umv k d j ≤ Umv k d i)).op
        (coordSec k d i a) =
      (Pmv k d).presheaf.map (homOfLE (inf_le_left : Umv k d i ⊓ Umv k d j ≤ Umv k d i)).op
          (coordSec k d i j) *
        (Pmv k d).presheaf.map (homOfLE (inf_le_right : Umv k d i ⊓ Umv k d j ≤ Umv k d j)).op
          (coordSec k d j a) := by
  refine Subtype.ext (funext fun x ↦ HomogeneousLocalization.val_injective _ ?_)
  erw [HomogeneousLocalization.val_mul]
  have h0 := coordSec_val_apply k d i a x.1 x.2.1
  have h1 := coordSec_val_apply k d i j x.1 x.2.1
  have h2 := coordSec_val_apply k d j a x.1 x.2.2
  refine h0.trans ((Eq.trans ?_ (congrArg₂ (· * ·) h1 h2).symm))
  rw [Localization.mk_mul]
  refine Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq ?_)
  simp only [Submonoid.coe_mul]
  ring

private lemma d_eq_neg_sq_smul {X : Scheme.{u}} [X.Over (Spec (.of k))] {W : X.Opens}
    {u v : Γ(X, W)} (huv : u * v = 1) :
    ((X.universalDerivation k).d u) = -(u ^ 2) • ((X.universalDerivation k).d v) := by
  have h0 : ((X.universalDerivation k).d (u * v)) = 0 := by
    rw [huv, (X.universalDerivation k).d_one]
  rw [(X.universalDerivation k).d_mul] at h0
  have h1 : v • (X.universalDerivation k).d u = -(u • (X.universalDerivation k).d v) :=
    eq_neg_of_add_eq_zero_right h0
  have h2 := congrArg (u • ·) h1
  rw [smul_smul, huv, one_smul, smul_neg, smul_smul, ← sq, ← neg_smul] at h2
  exact h2

private lemma alternating_overlap_formula {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {d : ℕ} {i j : Fin (d + 1)} (hij : i < j)
    (f : AlternatingMap R M N (Fin d)) (u : R) (r₀ : Fin d)
    (σ : Equiv.Perm (Fin d))
    (hσ : Equiv.Perm.sign σ = (-1 : ℤˣ) ^ (j.val - 1 - i.val))
    (a : Fin d → R) (b v : Fin d → M)
    (hb : ∀ r, b r = if r = r₀ then (-(u ^ 2)) • v (σ r₀)
      else u • v (σ r) + a r • ((-(u ^ 2)) • v (σ r₀))) :
    ((-1 : ℤ) ^ i.val) • f b = u ^ (d + 1) • ((-1 : ℤ) ^ j.val) • f v := by
  let c : Fin d → R := fun r ↦ if r = r₀ then -(u ^ 2) else u
  let w : Fin d → M := fun r ↦ c r • v (σ r)
  have hstep1 : b = fun r ↦ if r = r₀ then w r₀ else w r + a r • w r₀ := by
    funext r
    rw [hb r]
    by_cases hr : r = r₀ <;> simp [w, c, hr]
  have hstep2 : f b = f w := by
    rw [hstep1]
    exact alternating_add_smul_eq f r₀ w a
  have hprod : (∏ r : Fin d, c r) = -(u ^ (d + 1)) := by
    have hmul := Finset.mul_prod_erase Finset.univ c (Finset.mem_univ r₀)
    rw [← hmul]
    have hcr0 : c r₀ = -(u ^ 2) := by simp [c]
    have herase : ∏ x ∈ Finset.univ.erase r₀, c x = u ^ (d - 1) := by
      have heq : ∀ x ∈ Finset.univ.erase r₀, c x = u := fun x hx ↦ by
        simp [c, Finset.ne_of_mem_erase hx]
      rw [Finset.prod_congr rfl heq, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    rw [hcr0, herase, neg_mul, ← pow_add]
    congr 1
    have hd1 : 1 ≤ d := by
      have : i.val < j.val := hij
      omega
    rw [show 2 + (d - 1) = d + 1 by omega]
  have hstep3 : f w = (-(u ^ (d + 1))) • f (fun r ↦ v (σ r)) := by
    change f (fun r ↦ c r • v (σ r)) = _
    rw [f.map_smul_univ, hprod]
  have hstep4 : f (fun r ↦ v (σ r)) = Equiv.Perm.sign σ • f v := f.map_perm v σ
  rw [hstep2, hstep3, hstep4, hσ]
  have hsign : ((-1 : ℤ) ^ i.val) * (-(((-1 : ℤ) ^ (j.val - 1 - i.val)))) = (-1 : ℤ) ^ j.val := by
    have hi_lt : i.val < j.val := hij
    have hj_eq : j.val = i.val + (j.val - 1 - i.val) + 1 := by omega
    conv_rhs => rw [hj_eq, pow_succ, pow_add]
    ring
  have hcoe : (((-1 : ℤˣ) ^ (j.val - 1 - i.val) : ℤˣ) : ℤ) = (-1 : ℤ) ^ (j.val - 1 - i.val) := by
    simp
  rw [Units.smul_def, hcoe, neg_smul, smul_comm (u ^ (d + 1)), ← neg_zsmul, ← mul_zsmul,
    hsign, smul_comm]

private def chartForm (i : Fin (d + 1)) : Γ(Λmv k d, Umv k d i) :=
  ((-1 : ℤ) ^ i.val) •
    sheafWedge (Pmv k d) (Ωmv k d) d (Umv k d i)
      (fun r ↦ ((Pmv k d).universalDerivation k).d (coordSec k d i (i.succAbove r)))

private lemma chartForm_overlap_lt {i j : Fin (d + 1)} (hij : i < j) :
    (Λmv k d).presheaf.map (homOfLE (inf_le_left : Umv k d i ⊓ Umv k d j ≤ Umv k d i)).op
        (chartForm k d i) =
      ((Pmv k d).presheaf.map (homOfLE (inf_le_left : Umv k d i ⊓ Umv k d j ≤ Umv k d i)).op
          (coordSec k d i j)) ^ (d + 1) •
        (Λmv k d).presheaf.map (homOfLE (inf_le_right : Umv k d i ⊓ Umv k d j ≤ Umv k d j)).op
          (chartForm k d j) := by
  let W := Umv k d i ⊓ Umv k d j
  let resL : W ⟶ Umv k d i := homOfLE inf_le_left
  let resR : W ⟶ Umv k d j := homOfLE inf_le_right
  let u : Γ(Pmv k d, W) := (Pmv k d).presheaf.map resL.op (coordSec k d i j)
  let v : Γ(Pmv k d, W) := (Pmv k d).presheaf.map resR.op (coordSec k d j i)
  have huv : u * v = 1 := coordSec_overlap_mul k d i j
  let s : Fin (d + 1) → Γ(Pmv k d, W) :=
    fun a ↦ (Pmv k d).presheaf.map resR.op (coordSec k d j a)
  let t : Fin (d + 1) → Γ(Pmv k d, W) :=
    fun a ↦ (Pmv k d).presheaf.map resL.op (coordSec k d i a)
  have ht_eq : ∀ a, t a = u * s a := fun a ↦ coordSec_overlap_eq k d i j a
  have htu : t j = u := rfl
  have hsv : s i = v := rfl
  let r₀ : Fin d := ⟨j.val - 1, by omega⟩
  have hi_r0 : i.succAbove r₀ = j := by
    apply Fin.ext
    have hle : i ≤ r₀.castSucc := by
      change i.val ≤ j.val - 1
      have : i.val < j.val := hij
      omega
    rw [Fin.succAbove_of_le_castSucc i r₀ hle]
    change j.val - 1 + 1 = j.val
    have : i.val < j.val := hij
    omega
  let σ : Equiv.Perm (Fin d) := cycleShift d i.val (j.val - 1 - i.val) (by omega)
  let f := sheafWedge (Pmv k d) (Ωmv k d) d W
  let δ := (Pmv k d).universalDerivation k
  have hdu : δ.d u = -(u ^ 2) • δ.d v := d_eq_neg_sq_smul k huv
  have hL : (Λmv k d).presheaf.map resL.op (chartForm k d i) =
      ((-1 : ℤ) ^ i.val) • f (fun r ↦ δ.d (t (i.succAbove r))) :=
    (map_zsmul ((Λmv k d).presheaf.map resL.op).hom _ _).trans <|
      congrArg (((-1 : ℤ) ^ i.val) • ·) <|
        (sheafWedge_map (Pmv k d) (Ωmv k d) d resL _).trans <|
          congrArg f (funext fun r ↦ (δ.d_map resL.op (coordSec k d i (i.succAbove r))).symm)
  have hR : (Λmv k d).presheaf.map resR.op (chartForm k d j) =
      ((-1 : ℤ) ^ j.val) • f (fun r ↦ δ.d (s (j.succAbove r))) :=
    (map_zsmul ((Λmv k d).presheaf.map resR.op).hom _ _).trans <|
      congrArg (((-1 : ℤ) ^ j.val) • ·) <|
        (sheafWedge_map (Pmv k d) (Ωmv k d) d resR _).trans <|
          congrArg f (funext fun r ↦ (δ.d_map resR.op (coordSec k d j (j.succAbove r))).symm)
  have hσ_end : j.succAbove (σ r₀) = i := succAbove_cycleShift_end hij
  have hb : ∀ r : Fin d, δ.d (t (i.succAbove r)) =
      if r = r₀ then (-(u ^ 2)) • δ.d (s (j.succAbove (σ r₀)))
      else u • δ.d (s (j.succAbove (σ r))) +
        s (j.succAbove (σ r)) • ((-(u ^ 2)) • δ.d (s (j.succAbove (σ r₀)))) := by
    intro r
    by_cases hr : r = r₀
    · subst hr
      simp only [↓reduceIte, hi_r0, htu, hσ_end, hsv, hdu]
    · have hsuc : j.succAbove (σ r) = i.succAbove r := succAbove_cycleShift_eq hij r hr
      simp only [hr, ↓reduceIte, hσ_end, hsv, ← hdu, ← hsuc, ht_eq]
      exact δ.d_mul u (s (j.succAbove (σ r)))
  have halg := alternating_overlap_formula hij f u r₀ σ
    (sign_cycleShift d i.val (j.val - 1 - i.val) (by omega))
    (fun r ↦ s (j.succAbove (σ r))) (fun r ↦ δ.d (t (i.succAbove r)))
    (fun r ↦ δ.d (s (j.succAbove r))) hb
  exact hL.trans (halg.trans (congrArg (u ^ (d + 1) • ·) hR.symm))

private lemma chartForm_overlap (i j : Fin (d + 1)) :
    (Λmv k d).presheaf.map (homOfLE (inf_le_left : Umv k d i ⊓ Umv k d j ≤ Umv k d i)).op
        (chartForm k d i) =
      ((Pmv k d).presheaf.map (homOfLE (inf_le_left : Umv k d i ⊓ Umv k d j ≤ Umv k d i)).op
          (coordSec k d i j)) ^ (d + 1) •
        (Λmv k d).presheaf.map (homOfLE (inf_le_right : Umv k d i ⊓ Umv k d j ≤ Umv k d j)).op
          (chartForm k d j) := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact chartForm_overlap_lt k d hij
  · have h1 : (Pmv k d).presheaf.map
        (homOfLE (inf_le_left : Umv k d i ⊓ Umv k d i ≤ Umv k d i)).op (coordSec k d i i) = 1 := by
      refine Subtype.ext (funext fun x ↦ HomogeneousLocalization.val_injective _ ?_)
      erw [HomogeneousLocalization.val_one]
      have h0 := coordSec_val_apply k d i i x.1 x.2.1
      refine h0.trans ?_
      rw [← Localization.mk_one]
      exact Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq (by simp))
    rw [h1, one_pow, one_smul]
  · have hlt := chartForm_overlap_lt k d hji
    let e : Umv k d i ⊓ Umv k d j ≅ Umv k d j ⊓ Umv k d i :=
      eqToIso (inf_comm (Umv k d i) (Umv k d j))
    have hres := congrArg ((Λmv k d).presheaf.map e.hom.op) hlt
    rw [Scheme.Modules.map_smul, map_pow] at hres
    have hL : (Λmv k d).presheaf.map e.hom.op
        ((Λmv k d).presheaf.map (homOfLE inf_le_left).op (chartForm k d j)) =
        (Λmv k d).presheaf.map (homOfLE (inf_le_right : Umv k d i ⊓ Umv k d j ≤ Umv k d j)).op
          (chartForm k d j) := by
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl
    have hR : (Λmv k d).presheaf.map e.hom.op
        ((Λmv k d).presheaf.map (homOfLE inf_le_right).op (chartForm k d i)) =
        (Λmv k d).presheaf.map (homOfLE (inf_le_left : Umv k d i ⊓ Umv k d j ≤ Umv k d i)).op
          (chartForm k d i) := by
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl
    have hu : (Pmv k d).presheaf.map e.hom.op
        ((Pmv k d).presheaf.map (homOfLE inf_le_left).op (coordSec k d j i)) =
        (Pmv k d).presheaf.map (homOfLE (inf_le_right : Umv k d i ⊓ Umv k d j ≤ Umv k d j)).op
          (coordSec k d j i) := by
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl
    rw [hL, hR, hu] at hres
    have hmul := congrArg
      (((Pmv k d).presheaf.map (homOfLE (inf_le_left : Umv k d i ⊓ Umv k d j ≤ Umv k d i)).op
        (coordSec k d i j)) ^ (d + 1) • ·) hres
    rw [smul_smul, ← mul_pow, coordSec_overlap_mul k d i j, one_pow, one_smul] at hmul
    exact hmul.symm

end ChartForms

/-! ### 4. Gluing the Canonical Morphism `𝒪(-(d + 1)) ⟶ ⋀^d Ω^1` -/

section Gluing

variable (k : Type u) [Field k] (d : ℕ)

/-- Typed wrapper for `Proj.twistingSheaf.chartGenerator` on `(Pmv k d).Opens`. -/
private def chartGen (i : Fin (d + 1)) (V : (Pmv k d).Opens) (hV : V ≤ Umv k d i) :
    Γ(Omv k d, V) :=
  Proj.twistingSheaf.chartGenerator (𝒜 := 𝒜mv k d) (-(d + 1 : ℤ)) (MvPolynomial.X i)
    (X_mem_homogeneousSubmodule_one k (Fin (d + 1)) i) V hV

private lemma chartGen_res (i : Fin (d + 1)) {U V : (Pmv k d).Opens} (f : V ⟶ U)
    (hU : U ≤ Umv k d i) :
    (Omv k d).presheaf.map f.op (chartGen k d i U hU) =
      chartGen k d i V (f.le.trans hU) :=
  Proj.twistingSheaf.res_chartGenerator (𝒜 := 𝒜mv k d) (-(d + 1 : ℤ)) (MvPolynomial.X i)
    (X_mem_homogeneousSubmodule_one k (Fin (d + 1)) i) U hU f

/-- Typed wrapper for `Proj.twistingSheaf.chartSectionsLinearEquiv` on `(Pmv k d).Opens`. -/
private def chartEquiv (i : Fin (d + 1)) (V : (Pmv k d).Opens) (hV : V ≤ Umv k d i) :
    Γ(Pmv k d, V) ≃ₗ[Γ(Pmv k d, V)] Γ(Omv k d, V) :=
  Proj.twistingSheaf.chartSectionsLinearEquiv (𝒜 := 𝒜mv k d) (-(d + 1 : ℤ)) (MvPolynomial.X i)
    (X_mem_homogeneousSubmodule_one k (Fin (d + 1)) i) V hV

private lemma chartEquiv_apply (i : Fin (d + 1)) (V : (Pmv k d).Opens) (hV : V ≤ Umv k d i)
    (a : Γ(Pmv k d, V)) :
    chartEquiv k d i V hV a = a • chartGen k d i V hV :=
  Proj.twistingSheaf.chartSectionsLinearEquiv_apply (𝒜 := 𝒜mv k d) (-(d + 1 : ℤ)) (MvPolynomial.X i)
    (X_mem_homogeneousSubmodule_one k (Fin (d + 1)) i) V hV a

private lemma chartGenerator_overlap (i j : Fin (d + 1)) :
    (Omv k d).presheaf.map (homOfLE (inf_le_left : Umv k d i ⊓ Umv k d j ≤ Umv k d i)).op
        (chartGen k d i (Umv k d i) le_rfl) =
      ((Pmv k d).presheaf.map (homOfLE (inf_le_left : Umv k d i ⊓ Umv k d j ≤ Umv k d i)).op
          (coordSec k d i j)) ^ (d + 1) •
        (Omv k d).presheaf.map (homOfLE (inf_le_right : Umv k d i ⊓ Umv k d j ≤ Umv k d j)).op
          (chartGen k d j (Umv k d j) le_rfl) := by
  rw [chartGen_res, chartGen_res]
  refine Proj.twistingSheaf.ext (U := Proj.basicOpen (𝒜mv k d) (MvPolynomial.X i) ⊓
      Proj.basicOpen (𝒜mv k d) (MvPolynomial.X j)) fun x ↦ ?_
  have h1 := Proj.twistingSheaf.chartGenerator_apply (𝒜 := 𝒜mv k d) (-(d + 1 : ℤ))
    (MvPolynomial.X i) (X_mem_homogeneousSubmodule_one k (Fin (d + 1)) i)
    (Proj.basicOpen (𝒜mv k d) (MvPolynomial.X i) ⊓ Proj.basicOpen (𝒜mv k d) (MvPolynomial.X j))
    inf_le_left x
  have h2 := Proj.twistingSheaf.chartGenerator_apply (𝒜 := 𝒜mv k d) (-(d + 1 : ℤ))
    (MvPolynomial.X j) (X_mem_homogeneousSubmodule_one k (Fin (d + 1)) j)
    (Proj.basicOpen (𝒜mv k d) (MvPolynomial.X i) ⊓ Proj.basicOpen (𝒜mv k d) (MvPolynomial.X j))
    inf_le_right x
  have hc : (((Proj.awayToSection (𝒜mv k d) (MvPolynomial.X i) (coordAway k d i j)).1
      ⟨x.1, x.2.1⟩) ^ (d + 1)).val =
      Localization.mk (MvPolynomial.X j) ⟨MvPolynomial.X i, x.2.1⟩ ^ (d + 1) :=
    (HomogeneousLocalization.val_pow _ (d + 1)).trans
      (congrArg (· ^ (d + 1)) (coordSec_val_apply k d i j x.1 x.2.1))
  refine h1.trans (Eq.trans ?_ (congrArg₂ (· * ·) hc h2).symm)
  rw [Localization.mk_pow, Localization.mk_mul]
  refine Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq ?_)
  have hn : (-(-(d + 1 : ℤ))).toNat = d + 1 := by omega
  have h0 : (-(d + 1 : ℤ)).toNat = 0 := by omega
  simp only [Submonoid.coe_mul, SubmonoidClass.coe_pow, hn, h0, pow_zero]
  ring

private def localCoord (V : (Pmv k d).Opens) (i : Fin (d + 1))
    (s : Γ(Omv k d, V)) : Γ(Pmv k d, V ⊓ Umv k d i) :=
  (chartEquiv k d i (V ⊓ Umv k d i) inf_le_right).symm
    ((Omv k d).presheaf.map (homOfLE inf_le_left).op s)

private lemma localCoord_smul_gen (V : (Pmv k d).Opens) (i : Fin (d + 1))
    (s : Γ(Omv k d, V)) :
    localCoord k d V i s • chartGen k d i (V ⊓ Umv k d i) inf_le_right =
      (Omv k d).presheaf.map (homOfLE inf_le_left).op s := by
  rw [← chartEquiv_apply]
  exact (chartEquiv k d i (V ⊓ Umv k d i) inf_le_right).apply_symm_apply _

private def localSection (V : (Pmv k d).Opens) (i : Fin (d + 1))
    (s : Γ(Omv k d, V)) : Γ(Λmv k d, V ⊓ Umv k d i) :=
  localCoord k d V i s •
    (Λmv k d).presheaf.map (homOfLE inf_le_right).op (chartForm k d i)

private lemma localSection_compatible (V : (Pmv k d).Opens) (s : Γ(Omv k d, V))
    (i j : Fin (d + 1)) :
    (Λmv k d).presheaf.map (homOfLE (inf_le_left : (V ⊓ Umv k d i) ⊓ (V ⊓ Umv k d j) ≤
        V ⊓ Umv k d i)).op (localSection k d V i s) =
      (Λmv k d).presheaf.map (homOfLE (inf_le_right : (V ⊓ Umv k d i) ⊓ (V ⊓ Umv k d j) ≤
          V ⊓ Umv k d j)).op (localSection k d V j s) := by
  let W := (V ⊓ Umv k d i) ⊓ (V ⊓ Umv k d j)
  have hWi : W ≤ Umv k d i := inf_le_left.trans inf_le_right
  have hWj : W ≤ Umv k d j := inf_le_right.trans inf_le_right
  have hWij : W ≤ Umv k d i ⊓ Umv k d j := le_inf hWi hWj
  let u : Γ(Pmv k d, W) := (Pmv k d).presheaf.map (homOfLE hWi).op (coordSec k d i j)
  let ai : Γ(Pmv k d, W) :=
    (Pmv k d).presheaf.map (homOfLE (inf_le_left : W ≤ V ⊓ Umv k d i)).op (localCoord k d V i s)
  let aj : Γ(Pmv k d, W) :=
    (Pmv k d).presheaf.map (homOfLE (inf_le_right : W ≤ V ⊓ Umv k d j)).op (localCoord k d V j s)
  have hai_aj : aj = ai * u ^ (d + 1) := by
    have heq : (Omv k d).presheaf.map (homOfLE (inf_le_left : W ≤ V ⊓ Umv k d i)).op
          ((Omv k d).presheaf.map (homOfLE (inf_le_left : V ⊓ Umv k d i ≤ V)).op s) =
        (Omv k d).presheaf.map (homOfLE (inf_le_right : W ≤ V ⊓ Umv k d j)).op
          ((Omv k d).presheaf.map (homOfLE (inf_le_left : V ⊓ Umv k d j ≤ V)).op s) := by
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp,
        ← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl
    rw [← localCoord_smul_gen k d V i s, ← localCoord_smul_gen k d V j s,
      Scheme.Modules.map_smul, Scheme.Modules.map_smul,
      chartGen_res, chartGen_res] at heq
    have hgen := congrArg ((Omv k d).presheaf.map (homOfLE hWij).op)
      (chartGenerator_overlap k d i j)
    rw [Scheme.Modules.map_smul, map_pow] at hgen
    have hgenL : (Omv k d).presheaf.map (homOfLE hWij).op
        ((Omv k d).presheaf.map (homOfLE (inf_le_left : Umv k d i ⊓ Umv k d j ≤ Umv k d i)).op
          (chartGen k d i (Umv k d i) le_rfl)) =
        chartGen k d i W hWi := by
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      exact chartGen_res k d i (homOfLE hWi) le_rfl
    have hgenR : (Omv k d).presheaf.map (homOfLE hWij).op
        ((Omv k d).presheaf.map (homOfLE (inf_le_right : Umv k d i ⊓ Umv k d j ≤ Umv k d j)).op
          (chartGen k d j (Umv k d j) le_rfl)) =
        chartGen k d j W hWj := by
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      exact chartGen_res k d j (homOfLE hWj) le_rfl
    have hu_eq : (Pmv k d).presheaf.map (homOfLE hWij).op
        ((Pmv k d).presheaf.map (homOfLE (inf_le_left : Umv k d i ⊓ Umv k d j ≤ Umv k d i)).op
          (coordSec k d i j)) = u := by
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl
    rw [hgenL, hgenR, hu_eq] at hgen
    rw [hgen, smul_smul] at heq
    apply (chartEquiv k d j W hWj).injective
    rw [chartEquiv_apply, chartEquiv_apply]
    exact heq.symm
  have hform := congrArg ((Λmv k d).presheaf.map (homOfLE hWij).op)
    (chartForm_overlap k d i j)
  rw [Scheme.Modules.map_smul, map_pow] at hform
  have hformL : (Λmv k d).presheaf.map (homOfLE hWij).op
      ((Λmv k d).presheaf.map (homOfLE (inf_le_left : Umv k d i ⊓ Umv k d j ≤ Umv k d i)).op
        (chartForm k d i)) =
      (Λmv k d).presheaf.map (homOfLE (inf_le_left : W ≤ V ⊓ Umv k d i)).op
        ((Λmv k d).presheaf.map (homOfLE (inf_le_right : V ⊓ Umv k d i ≤ Umv k d i)).op
          (chartForm k d i)) := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp,
      ← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl
  have hformR : (Λmv k d).presheaf.map (homOfLE hWij).op
      ((Λmv k d).presheaf.map (homOfLE (inf_le_right : Umv k d i ⊓ Umv k d j ≤ Umv k d j)).op
        (chartForm k d j)) =
      (Λmv k d).presheaf.map (homOfLE (inf_le_right : W ≤ V ⊓ Umv k d j)).op
        ((Λmv k d).presheaf.map (homOfLE (inf_le_right : V ⊓ Umv k d j ≤ Umv k d j)).op
          (chartForm k d j)) := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp,
      ← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl
  have hu_eq : (Pmv k d).presheaf.map (homOfLE hWij).op
      ((Pmv k d).presheaf.map (homOfLE (inf_le_left : Umv k d i ⊓ Umv k d j ≤ Umv k d i)).op
        (coordSec k d i j)) = u := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl
  rw [hformL, hformR, hu_eq] at hform
  dsimp only [localSection]
  rw [Scheme.Modules.map_smul, Scheme.Modules.map_smul, hform, smul_smul]
  change (ai * u ^ (d + 1)) • _ = aj • _
  rw [hai_aj]

private lemma iSup_inf_Umv (V : (Pmv k d).Opens) :
    ⨆ i : Fin (d + 1), V ⊓ Umv k d i = V := by
  rw [← inf_iSup_eq, iSup_coordBasicOpen, inf_top_eq]

private abbrev ΛmvSheaf : TopCat.Sheaf AddCommGrpCat (Pmv k d) :=
  ⟨(Λmv k d).presheaf, (Λmv k d).isSheaf⟩

private def canonicalAppFun (V : (Pmv k d).Opens) (s : Γ(Omv k d, V)) : Γ(Λmv k d, V) :=
  (TopCat.Sheaf.existsUnique_gluing' (ΛmvSheaf k d)
      (fun i : Fin (d + 1) ↦ V ⊓ Umv k d i) V
      (fun _ ↦ homOfLE inf_le_left) (by rw [iSup_inf_Umv])
      (localSection k d V · s) (localSection_compatible k d V s)).choose

private lemma canonicalAppFun_res (V : (Pmv k d).Opens) (s : Γ(Omv k d, V)) (i : Fin (d + 1)) :
    (Λmv k d).presheaf.map (homOfLE (inf_le_left : V ⊓ Umv k d i ≤ V)).op
        (canonicalAppFun k d V s) =
      localSection k d V i s :=
  (TopCat.Sheaf.existsUnique_gluing' (ΛmvSheaf k d)
      (fun i : Fin (d + 1) ↦ V ⊓ Umv k d i) V
      (fun _ ↦ homOfLE inf_le_left) (by rw [iSup_inf_Umv])
      (localSection k d V · s) (localSection_compatible k d V s)).choose_spec.1 i

private lemma canonicalAppFun_ext {V : (Pmv k d).Opens} {x y : Γ(Λmv k d, V)}
    (h : ∀ i : Fin (d + 1),
      (Λmv k d).presheaf.map (homOfLE (inf_le_left : V ⊓ Umv k d i ≤ V)).op x =
      (Λmv k d).presheaf.map (homOfLE (inf_le_left : V ⊓ Umv k d i ≤ V)).op y) :
    x = y :=
  TopCat.Sheaf.eq_of_locally_eq' (ΛmvSheaf k d)
    (fun i : Fin (d + 1) ↦ V ⊓ Umv k d i) V (fun _ ↦ homOfLE inf_le_left)
    (by rw [iSup_inf_Umv]) x y h

private lemma localCoord_add (V : (Pmv k d).Opens) (i : Fin (d + 1))
    (s t : Γ(Omv k d, V)) :
    localCoord k d V i (s + t) = localCoord k d V i s + localCoord k d V i t := by
  dsimp only [localCoord]
  rw [map_add, map_add]

private lemma localCoord_smul (V : (Pmv k d).Opens) (i : Fin (d + 1))
    (r : Γ(Pmv k d, V)) (s : Γ(Omv k d, V)) :
    localCoord k d V i (r • s) =
      (Pmv k d).presheaf.map (homOfLE inf_le_left).op r * localCoord k d V i s := by
  dsimp only [localCoord]
  rw [Scheme.Modules.map_smul, map_smul, smul_eq_mul]

private lemma localCoord_res {U V : (Pmv k d).Opens} (f : V ⟶ U) (i : Fin (d + 1))
    (s : Γ(Omv k d, U)) :
    localCoord k d V i ((Omv k d).presheaf.map f.op s) =
      (Pmv k d).presheaf.map (homOfLE (inf_le_inf_right (Umv k d i) f.le)).op
        (localCoord k d U i s) := by
  apply (chartEquiv k d i (V ⊓ Umv k d i) inf_le_right).injective
  rw [chartEquiv_apply, chartEquiv_apply, localCoord_smul_gen]
  have hres := congrArg ((Omv k d).presheaf.map (homOfLE (inf_le_inf_right (Umv k d i) f.le)).op)
    (localCoord_smul_gen k d U i s)
  rw [Scheme.Modules.map_smul, chartGen_res] at hres
  rw [hres]
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp,
    ← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl

private lemma canonicalAppFun_zero (V : (Pmv k d).Opens) :
    canonicalAppFun k d V 0 = 0 := by
  refine canonicalAppFun_ext k d fun i ↦ ?_
  rw [map_zero, canonicalAppFun_res]
  dsimp only [localSection]
  have h0 : localCoord k d V i 0 = 0 := by
    apply (chartEquiv k d i (V ⊓ Umv k d i) inf_le_right).injective
    rw [chartEquiv_apply, localCoord_smul_gen, map_zero, map_zero]
  rw [h0, zero_smul]

private lemma canonicalAppFun_add (V : (Pmv k d).Opens) (s t : Γ(Omv k d, V)) :
    canonicalAppFun k d V (s + t) = canonicalAppFun k d V s + canonicalAppFun k d V t := by
  refine canonicalAppFun_ext k d fun i ↦ ?_
  rw [map_add, canonicalAppFun_res, canonicalAppFun_res, canonicalAppFun_res]
  dsimp only [localSection]
  rw [localCoord_add, add_smul]

private lemma canonicalAppFun_nat {U V : (Pmv k d).Opens} (f : V ⟶ U) (s : Γ(Omv k d, U)) :
    canonicalAppFun k d V ((Omv k d).presheaf.map f.op s) =
      (Λmv k d).presheaf.map f.op (canonicalAppFun k d U s) := by
  refine canonicalAppFun_ext k d fun i ↦ ?_
  rw [canonicalAppFun_res]
  have hcomp : (Λmv k d).presheaf.map (homOfLE inf_le_left).op
      ((Λmv k d).presheaf.map f.op (canonicalAppFun k d U s)) =
      (Λmv k d).presheaf.map (homOfLE (inf_le_inf_right (Umv k d i) f.le)).op
        ((Λmv k d).presheaf.map (homOfLE inf_le_left).op (canonicalAppFun k d U s)) := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp,
      ← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl
  rw [hcomp, canonicalAppFun_res]
  dsimp only [localSection]
  rw [Scheme.Modules.map_smul, localCoord_res k d f i s]
  congr 1
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl

private def canonicalMap : Omv k d ⟶ Λmv k d where
  val := PresheafOfModules.homMk
    { app := fun V ↦ AddCommGrpCat.ofHom
        { toFun := fun s ↦ canonicalAppFun k d V.unop s
          map_zero' := canonicalAppFun_zero k d V.unop
          map_add' := fun s t ↦ canonicalAppFun_add k d V.unop s t }
      naturality := fun {_ _} f ↦ AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun s ↦
        canonicalAppFun_nat k d f.unop s }
    (fun V r s ↦ canonicalAppFun_ext k d fun i ↦ by
      let r' : Γ(Pmv k d, V.unop) := r
      let s' : Γ(Omv k d, V.unop) := s
      change (Λmv k d).presheaf.map (homOfLE inf_le_left).op
          (canonicalAppFun k d V.unop (r' • s')) =
        (Λmv k d).presheaf.map (homOfLE inf_le_left).op (r' • canonicalAppFun k d V.unop s')
      rw [Scheme.Modules.map_smul, canonicalAppFun_res, canonicalAppFun_res]
      dsimp only [localSection]
      rw [localCoord_smul, mul_smul])

private lemma canonicalMap_app_chart (i : Fin (d + 1)) (a : Γ(Pmv k d, Umv k d i)) :
    (canonicalMap k d).app (Umv k d i) (a • chartGen k d i (Umv k d i) le_rfl) =
      a • chartForm k d i := by
  have h0 : (canonicalMap k d).app (Umv k d i) (a • chartGen k d i (Umv k d i) le_rfl) =
      canonicalAppFun k d (Umv k d i) (a • chartGen k d i (Umv k d i) le_rfl) := rfl
  rw [h0]
  refine canonicalAppFun_ext k d fun j ↦ ?_
  rw [canonicalAppFun_res, Scheme.Modules.map_smul]
  dsimp only [localSection]
  have h1 := localSection_compatible k d (Umv k d i)
    (a • chartGen k d i (Umv k d i) le_rfl) i j
  have hcoord : localCoord k d (Umv k d i) i (a • chartGen k d i (Umv k d i) le_rfl) =
      (Pmv k d).presheaf.map (homOfLE inf_le_left).op a := by
    apply (chartEquiv k d i (Umv k d i ⊓ Umv k d i) inf_le_right).injective
    rw [chartEquiv_apply, chartEquiv_apply, localCoord_smul_gen,
      Scheme.Modules.map_smul, chartGen_res]
  let e : Umv k d i ⊓ Umv k d j ≅ (Umv k d i ⊓ Umv k d i) ⊓ (Umv k d i ⊓ Umv k d j) :=
    eqToIso (by simp)
  have h2 := congrArg ((Λmv k d).presheaf.map e.hom.op) h1
  dsimp only [localSection] at h2
  rw [hcoord, Scheme.Modules.map_smul, Scheme.Modules.map_smul,
    Scheme.Modules.map_smul, Scheme.Modules.map_smul] at h2
  have hL1 : (Pmv k d).presheaf.map e.hom.op
      ((Pmv k d).presheaf.map (homOfLE inf_le_left).op
        ((Pmv k d).presheaf.map (homOfLE inf_le_left).op a)) =
      (Pmv k d).presheaf.map (homOfLE inf_le_left).op a := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp,
      ← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl
  have hL2 : (Λmv k d).presheaf.map e.hom.op
      ((Λmv k d).presheaf.map (homOfLE inf_le_left).op
        ((Λmv k d).presheaf.map (homOfLE inf_le_right).op (chartForm k d i))) =
      (Λmv k d).presheaf.map (homOfLE inf_le_left).op (chartForm k d i) := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp,
      ← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl
  have hR1 : (Pmv k d).presheaf.map e.hom.op
      ((Pmv k d).presheaf.map (homOfLE inf_le_right).op
        (localCoord k d (Umv k d i) j (a • chartGen k d i (Umv k d i) le_rfl))) =
      localCoord k d (Umv k d i) j (a • chartGen k d i (Umv k d i) le_rfl) := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    exact ConcreteCategory.congr_hom ((Pmv k d).presheaf.map_id _) _
  have hR2 : (Λmv k d).presheaf.map e.hom.op
      ((Λmv k d).presheaf.map (homOfLE inf_le_right).op
        ((Λmv k d).presheaf.map (homOfLE inf_le_right).op (chartForm k d j))) =
      (Λmv k d).presheaf.map (homOfLE inf_le_right).op (chartForm k d j) := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp,
      ← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl
  rw [hL1, hL2, hR1, hR2] at h2
  exact h2.symm

end Gluing

/-! ### 5. Local Triviality Check on Standard Charts -/

section ChartBijectivity

variable (k : Type u) [Field k] (d : ℕ)

/-- `coordProjectiveSpace k (Fin (d + 1))` is smooth of relative dimension `d` over `Spec k`. -/
instance instSmoothOfRelativeDimensionCoordProjectiveSpace :
    SmoothOfRelativeDimension d (coordProjectiveSpace k (Fin (d + 1)) ↘ Spec (.of k)) := by
  rw [← comp_over (coordProjectiveSpaceFinIsoProjectiveSpace k d).hom (Spec (.of k))]
  simpa using (inferInstance : SmoothOfRelativeDimension (0 + d)
    ((coordProjectiveSpaceFinIsoProjectiveSpace k d).hom ≫
      (projectiveSpace k d ↘ Spec (.of k))))

/-- `Proj Sym(k^{d+1})` is smooth of relative dimension `d` over `Spec k`. -/
instance instSmoothOfRelativeDimensionProjSym :
    SmoothOfRelativeDimension d
      (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (d + 1) → k)) ↘
        Spec (.of k)) := by
  rw [← comp_over (coordProjectiveSpaceFinIsoProjSymmetricAlgebra k d).inv (Spec (.of k))]
  simpa using (inferInstance : SmoothOfRelativeDimension (0 + d)
    ((coordProjectiveSpaceFinIsoProjSymmetricAlgebra k d).inv ≫
      (coordProjectiveSpace k (Fin (d + 1)) ↘ Spec (.of k))))

private def chartImm (i : Fin (d + 1)) :
    Spec (.of (MvPolynomial (Fin d) k)) ⟶ Pmv k d :=
  Spec.map (CommRingCat.ofHom (coordChartAwayAlgEquiv k d i).toRingHom) ≫
    coordAwayι k (Fin (d + 1)) i

private instance instIsOpenImmersionChartImm (i : Fin (d + 1)) :
    IsOpenImmersion (chartImm k d i) := by
  have heq : chartImm k d i = (coordBasicOpenIsoSpec k d i).inv ≫ (Umv k d i).ι :=
    (coordBasicOpenIsoSpec_inv_ι k d i).symm
  rw [heq]
  infer_instance

private instance instIsOverChartImm (i : Fin (d + 1)) :
    (chartImm k d i).IsOver (Spec (.of k)) where
  comp_over := by
    rw [chartImm, Category.assoc, over_coordProjectiveSpace, coordAwayι_toSpec,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    change Spec.map (CommRingCat.ofHom _) = Spec.map (CommRingCat.ofHom (algebraMap k _))
    congr 2
    exact RingHom.ext fun c ↦ (coordChartAwayAlgEquiv k d i).commutes c

private lemma image_chartImm_top (i : Fin (d + 1)) :
    chartImm k d i ''ᵁ ⊤ = Umv k d i := by
  rw [Scheme.Hom.image_top_eq_opensRange]
  have heq : chartImm k d i = (coordBasicOpenIsoSpec k d i).inv ≫ (Umv k d i).ι :=
    (coordBasicOpenIsoSpec_inv_ι k d i).symm
  ext x
  change x ∈ Set.range (chartImm k d i).base ↔ x ∈ Umv k d i
  rw [heq, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
  have hsurj : Function.Surjective (coordBasicOpenIsoSpec k d i).inv.base :=
    (Scheme.Hom.homeomorph (coordBasicOpenIsoSpec k d i).inv).surjective
  rw [hsurj.range_eq, Set.image_univ]
  exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.2, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩

private lemma chartImm_appIso_coordSec (i : Fin (d + 1)) (r : Fin d) :
    ((chartImm k d i).appIso ⊤).hom
        ((Pmv k d).presheaf.map (eqToHom (image_chartImm_top k d i)).op
          (coordSec k d i (i.succAbove r))) =
      (Scheme.ΓSpecIso (.of (MvPolynomial (Fin d) k))).inv (MvPolynomial.X r) := by
  let UA := Proj.basicOpen (𝒜mv k d) (MvPolynomial.X i)
  let fA := Proj.awayι (𝒜mv k d) (MvPolynomial.X i)
    (X_mem_homogeneousSubmodule_one k (Fin (d + 1)) i) Nat.one_pos
  let eA := Proj.basicOpenIsoSpec (𝒜mv k d) (MvPolynomial.X i)
    (X_mem_homogeneousSubmodule_one k (Fin (d + 1)) i) Nat.one_pos
  have haway : ∀ (h : ⊤ ≤ fA ⁻¹ᵁ UA),
      Proj.awayToSection (𝒜mv k d) (MvPolynomial.X i) ≫ fA.appLE UA ⊤ h =
      (Scheme.ΓSpecIso _).inv := by
    intro h
    have hcompι : eA.hom ≫ fA = UA.ι := by
      dsimp only [eA, fA, UA]
      rw [← Proj.basicOpenIsoSpec_inv_ι, Iso.hom_inv_id_assoc]
    have htopU : ⊤ ≤ UA.ι ⁻¹ᵁ UA := by simp
    have htopE : ⊤ ≤ eA.hom ⁻¹ᵁ ⊤ := by simp
    have h1 : UA.ι.appLE UA ⊤ htopU = fA.appLE UA ⊤ h ≫ eA.hom.appLE ⊤ ⊤ htopE := by
      have h2 := Scheme.Hom.appLE_comp_appLE eA.hom fA UA ⊤ ⊤ h htopE
      have hcongr : ∀ {g₁ g₂ : UA.toScheme ⟶ Pmv k d} (_ : g₁ = g₂)
          (he₁ : ⊤ ≤ g₁ ⁻¹ᵁ UA) (he₂ : ⊤ ≤ g₂ ⁻¹ᵁ UA),
          g₁.appLE UA ⊤ he₁ = g₂.appLE UA ⊤ he₂ := by
        rintro g _ rfl _ _; rfl
      exact (hcongr hcompι.symm htopU _).trans h2.symm
    have h3 : eA.hom.appLE ⊤ ⊤ htopE =
        (Scheme.ΓSpecIso _).hom ≫ Proj.awayToSection (𝒜mv k d) (MvPolynomial.X i) ≫
          UA.topIso.inv := by
      change eA.hom.appLE ⊤ (eA.hom ⁻¹ᵁ ⊤) le_rfl = _
      rw [Scheme.Hom.appLE_eq_app, Proj.basicOpenIsoSpec_hom, Proj.basicOpenToSpec_app_top]
    have h4 : UA.ι.appLE UA ⊤ htopU = UA.topIso.inv := rfl
    rw [h3, h4] at h1
    have h5 : Proj.awayToSection (𝒜mv k d) (MvPolynomial.X i) ≫ fA.appLE UA ⊤ h ≫
        (Scheme.ΓSpecIso _).hom ≫ Proj.awayToSection (𝒜mv k d) (MvPolynomial.X i) =
        Proj.awayToSection (𝒜mv k d) (MvPolynomial.X i) := by
      rw [← cancel_mono UA.topIso.inv]
      simpa only [Category.assoc] using
        congrArg (Proj.awayToSection (𝒜mv k d) (MvPolynomial.X i) ≫ ·) h1.symm
    have _ : IsIso (Proj.awayToSection (𝒜mv k d) (MvPolynomial.X i)) := by
      have h := (Proj.basicOpenIsoAway (𝒜mv k d) (MvPolynomial.X i)
        (X_mem_homogeneousSubmodule_one k (Fin (d + 1)) i) Nat.one_pos).isIso_hom
      rwa [Proj.basicOpenIsoAway_hom] at h
    have h6 : (Proj.awayToSection (𝒜mv k d) (MvPolynomial.X i) ≫ fA.appLE UA ⊤ h ≫
        (Scheme.ΓSpecIso _).hom) ≫ Proj.awayToSection (𝒜mv k d) (MvPolynomial.X i) =
        𝟙 _ ≫ Proj.awayToSection (𝒜mv k d) (MvPolynomial.X i) := by
      simpa only [Category.assoc, Category.id_comp] using h5
    rw [cancel_mono] at h6
    have h6' : (Proj.awayToSection (𝒜mv k d) (MvPolynomial.X i) ≫ fA.appLE UA ⊤ h) ≫
        (Scheme.ΓSpecIso _).hom = 𝟙 _ := by
      simpa only [Category.assoc] using h6
    exact (Iso.eq_comp_inv _).mpr (by simpa only [Category.id_comp] using h6')
  have hpre : ⊤ ≤ (chartImm k d i) ⁻¹ᵁ Umv k d i := by
    rw [← image_chartImm_top k d i]
    exact (Scheme.Hom.preimage_image_eq _ _).ge
  have hpreA : ⊤ ≤ (coordAwayι k (Fin (d + 1)) i) ⁻¹ᵁ Umv k d i := by
    change ⊤ ≤ (coordAwayι k (Fin (d + 1)) i) ⁻¹ᵁ coordBasicOpen k (Fin (d + 1)) i
    rw [← opensRange_coordAwayι k (Fin (d + 1)) i]
    exact (Scheme.Hom.preimage_opensRange _).ge
  have htopS : ⊤ ≤ (Spec.map (CommRingCat.ofHom (coordChartAwayAlgEquiv k d i).toRingHom)) ⁻¹ᵁ ⊤ :=
    by simp
  have h1 : ((chartImm k d i).appIso ⊤).hom
      ((Pmv k d).presheaf.map (eqToHom (image_chartImm_top k d i)).op
        (coordSec k d i (i.succAbove r))) =
      (chartImm k d i).appLE (Umv k d i) ⊤ hpre (coordSec k d i (i.succAbove r)) := by
    rw [Scheme.Hom.appIso_hom', ← CommRingCat.comp_apply ((Pmv k d).presheaf.map _),
      Scheme.Hom.map_appLE']
  rw [h1]
  have hcomp : (chartImm k d i).appLE (Umv k d i) ⊤ hpre =
      (coordAwayι k (Fin (d + 1)) i).appLE (Umv k d i) ⊤ hpreA ≫
        (Spec.map (CommRingCat.ofHom (coordChartAwayAlgEquiv k d i).toRingHom)).appLE ⊤ ⊤ htopS :=
    (Scheme.Hom.appLE_comp_appLE _ _ _ ⊤ ⊤ hpreA htopS).symm
  have haway' : Proj.awayToSection (𝒜mv k d) (MvPolynomial.X i) ≫
      (coordAwayι k (Fin (d + 1)) i).appLE (Umv k d i) ⊤ hpreA =
      (Scheme.ΓSpecIso _).inv :=
    haway hpreA
  have hspecApp :
      (Spec.map (CommRingCat.ofHom (coordChartAwayAlgEquiv k d i).toRingHom)).appLE ⊤ ⊤ htopS =
      (Spec.map (CommRingCat.ofHom (coordChartAwayAlgEquiv k d i).toRingHom)).appTop := by
    change (Spec.map _).appLE ⊤ ((Spec.map _) ⁻¹ᵁ ⊤) le_rfl = _
    rw [Scheme.Hom.appLE_eq_app, ← Scheme.Hom.appTop]
  rw [hcomp, CommRingCat.comp_apply]
  have hstep : (coordAwayι k (Fin (d + 1)) i).appLE (Umv k d i) ⊤ hpreA
      (coordSec k d i (i.succAbove r)) =
      (Scheme.ΓSpecIso _).inv (coordAway k d i (i.succAbove r)) := by
    have hc := ConcreteCategory.congr_hom haway' (coordAway k d i (i.succAbove r))
    exact (ConcreteCategory.comp_apply _ _ _).symm.trans hc
  rw [hstep, hspecApp, ← CommRingCat.comp_apply,
    ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
  congr 1
  change coordChartAwayAlgEquiv k d i (coordAway k d i (i.succAbove r)) = MvPolynomial.X r
  dsimp only [coordAway]
  rw [← coordChartAwayAlgEquiv_symm_X k d i r]
  exact (coordChartAwayAlgEquiv k d i).apply_symm_apply (MvPolynomial.X r)

private def chartDetIso (i : Fin (d + 1)) :
    (Λmv k d).restrict (chartImm k d i) ≅
      tilde ((ModuleCat.of (CommRingCat.of (MvPolynomial (Fin d) k))
        Ω[CommRingCat.of (MvPolynomial (Fin d) k)⁄k]).exteriorPower d) :=
  let A : CommRingCat.{u} := .of (MvPolynomial (Fin d) k)
  let e1 : (Λmv k d).restrict (chartImm k d i) ≅
      (SheafOfModules.exteriorPower (Spec A).sheaf d).obj ((Ωmv k d).restrict (chartImm k d i)) :=
    (restrictExteriorPowerIso (chartImm k d i) d).symm.app (Ωmv k d)
  let e2 : (SheafOfModules.exteriorPower (Spec A).sheaf d).obj
        ((Ωmv k d).restrict (chartImm k d i)) ≅
      (SheafOfModules.exteriorPower (Spec A).sheaf d).obj (tilde (ModuleCat.of A Ω[A⁄k])) :=
    (SheafOfModules.exteriorPower (Spec A).sheaf d).mapIso
      (relativeDifferentialsRestrictIso k (chartImm k d i) ≪≫
        relativeDifferentialsSpecIso k A)
  let e3 : (SheafOfModules.exteriorPower (Spec A).sheaf d).obj (tilde (ModuleCat.of A Ω[A⁄k])) ≅
      tilde ((ModuleCat.of A Ω[A⁄k]).exteriorPower d) :=
    (tildeExteriorPowerIso d (ModuleCat.of A Ω[A⁄k])).symm
  e1 ≪≫ e2 ≪≫ e3

private lemma chartDetIso_step2 (i : Fin (d + 1)) :
    let A : CommRingCat.{u} := .of (MvPolynomial (Fin d) k)
    let j := chartImm k d i
    let hj : j ''ᵁ ⊤ = Umv k d i := image_chartImm_top k d i
    let ω : Fin d → Γ(Ωmv k d, j ''ᵁ ⊤) := fun r ↦
      ((Pmv k d).universalDerivation k).d
        ((Pmv k d).presheaf.map (eqToHom hj).op (coordSec k d i (i.succAbove r)))
    ((restrictExteriorPowerIso j d).inv.app (Ωmv k d)).val.app (op ⊤)
        (sheafWedge (Pmv k d) (Ωmv k d) d (j ''ᵁ ⊤) ω) =
      sheafWedge (Spec A) ((Ωmv k d).restrict j) d ⊤ ω := by
  intro A j hj ω
  have hhom := SheafOfModules.pushforwardExteriorPowerComparison_app_val_app_mk
    (Scheme.Modules.restrictRingCatSheafHom j) d (Ωmv k d) (op ⊤) ω
  have hinv := congrArg
    (((restrictExteriorPowerIso j d).inv.app (Ωmv k d)).val.app (op ⊤)) hhom
  rw [← restrictExteriorPowerIso_hom_app] at hinv
  have hid := ConcreteCategory.congr_hom
    (congrArg (fun α ↦ α.val.app (op ⊤))
      ((restrictExteriorPowerIso j d).hom_inv_id_app (Ωmv k d)))
    (sheafWedge (Spec A) ((Ωmv k d).restrict j) d ⊤ ω)
  change ((restrictExteriorPowerIso j d).inv.app (Ωmv k d)).val.app (op ⊤)
      (((restrictExteriorPowerIso j d).hom.app (Ωmv k d)).val.app (op ⊤) _) = _ at hid
  exact hinv.symm.trans hid

private lemma chartDetIso_step3 (i : Fin (d + 1)) :
    let A : CommRingCat.{u} := .of (MvPolynomial (Fin d) k)
    let j := chartImm k d i
    let hj : j ''ᵁ ⊤ = Umv k d i := image_chartImm_top k d i
    let ω : Fin d → Γ((Ωmv k d).restrict j, ⊤) := fun r ↦
      ((Pmv k d).universalDerivation k).d
        ((Pmv k d).presheaf.map (eqToHom hj).op (coordSec k d i (i.succAbove r)))
    ((SheafOfModules.exteriorPower (Spec A).sheaf d).map
        ((relativeDifferentialsRestrictIso k j).hom ≫
          (relativeDifferentialsSpecIso k A).hom)).val.app (op ⊤)
      (sheafWedge (Spec A) ((Ωmv k d).restrict j) d ⊤ ω) =
    sheafWedge (Spec A) (tilde (ModuleCat.of A Ω[A⁄k])) d ⊤
      (fun r ↦ tilde.toOpen (ModuleCat.of A Ω[A⁄k]) ⊤
        (KaehlerDifferential.mvPolynomialBasis k (Fin d) r)) := by
  intro A j hj ω
  let φ : (Ωmv k d).restrict j ⟶ tilde (ModuleCat.of A Ω[A⁄k]) :=
    (relativeDifferentialsRestrictIso k j).hom ≫ (relativeDifferentialsSpecIso k A).hom
  have hmap := SheafOfModules.exteriorPower_map_val_app_mk (R := (Spec A).sheaf) d φ (op ⊤) ω
  have h1 : ((SheafOfModules.exteriorPower (Spec A).sheaf d).map φ).val.app (op ⊤)
      (sheafWedge (Spec A) ((Ωmv k d).restrict j) d ⊤ ω) =
      sheafWedge (Spec A) (tilde (ModuleCat.of A Ω[A⁄k])) d ⊤
        (fun r ↦ φ.val.app (op ⊤) (ω r)) :=
    (congrArg (((SheafOfModules.exteriorPower (Spec A).sheaf d).map φ).val.app (op ⊤))
      (sheafWedge_apply (Spec A) ((Ωmv k d).restrict j) d ⊤ ω)).trans
      (hmap.trans (sheafWedge_apply (Spec A) (tilde (ModuleCat.of A Ω[A⁄k])) d ⊤
        (fun r ↦ φ.val.app (op ⊤) (ω r))).symm)
  refine h1.trans (congrArg (sheafWedge (Spec A) (tilde (ModuleCat.of A Ω[A⁄k])) d ⊤) ?_)
  funext r
  have hcomp : φ.val.app (op ⊤) (ω r) =
      (relativeDifferentialsSpecIso k A).hom.app ⊤
        ((relativeDifferentialsRestrictIso k j).hom.app ⊤ (ω r)) :=
    ConcreteCategory.congr_hom
      (Scheme.Modules.Hom.comp_app (U := ⊤) (relativeDifferentialsRestrictIso k j).hom
        (relativeDifferentialsSpecIso k A).hom) (ω r)
  rw [hcomp, relativeDifferentialsRestrictIso_hom_app_d, chartImm_appIso_coordSec k d i r]
  have htop : ((Spec A).presheaf.map
      (homOfLE (le_top : (⊤ : (Spec A).Opens) ≤ ⊤)).op).hom
      ((Scheme.ΓSpecIso A).inv.hom (MvPolynomial.X r)) =
      (Scheme.ΓSpecIso A).inv (MvPolynomial.X r) := by
    simp
  rw [← htop]
  simp only [KaehlerDifferential.mvPolynomialBasis_apply]
  exact relativeDifferentialsSpecIso_hom_app_d k A ⊤ (MvPolynomial.X r)

private lemma chartDetIso_baseForm (i : Fin (d + 1)) :
    (chartDetIso k d i).hom.val.app (op ⊤)
        ((Λmv k d).presheaf.map (eqToHom (image_chartImm_top k d i)).op
          (sheafWedge (Pmv k d) (Ωmv k d) d (Umv k d i)
            (fun r ↦ ((Pmv k d).universalDerivation k).d
              (coordSec k d i (i.succAbove r))))) =
      tilde.toOpen
        ((ModuleCat.of (CommRingCat.of (MvPolynomial (Fin d) k))
          Ω[CommRingCat.of (MvPolynomial (Fin d) k)⁄k]).exteriorPower d) ⊤
        (ModuleCat.exteriorPower.mk
          (M := ModuleCat.of (CommRingCat.of (MvPolynomial (Fin d) k))
            Ω[CommRingCat.of (MvPolynomial (Fin d) k)⁄k])
          ⇑(KaehlerDifferential.mvPolynomialBasis k (Fin d))) := by
  let A : CommRingCat.{u} := .of (MvPolynomial (Fin d) k)
  let j := chartImm k d i
  have hj : j ''ᵁ ⊤ = Umv k d i := image_chartImm_top k d i
  let b := KaehlerDifferential.mvPolynomialBasis k (Fin d)
  let ω : Fin d → Γ(Ωmv k d, j ''ᵁ ⊤) := fun r ↦
    ((Pmv k d).universalDerivation k).d
      ((Pmv k d).presheaf.map (eqToHom hj).op (coordSec k d i (i.succAbove r)))
  have hstep1 : (Λmv k d).presheaf.map (eqToHom hj).op
        (sheafWedge (Pmv k d) (Ωmv k d) d (Umv k d i)
          (fun r ↦ ((Pmv k d).universalDerivation k).d (coordSec k d i (i.succAbove r)))) =
      sheafWedge (Pmv k d) (Ωmv k d) d (j ''ᵁ ⊤) ω :=
    (sheafWedge_map (Pmv k d) (Ωmv k d) d (eqToHom hj) _).trans <|
      congrArg (sheafWedge (Pmv k d) (Ωmv k d) d (j ''ᵁ ⊤))
        (funext fun r ↦ (((Pmv k d).universalDerivation k).d_map (eqToHom hj).op _).symm)
  rw [hstep1]
  change (tildeExteriorPowerIso d (ModuleCat.of A Ω[A⁄k])).inv.val.app (op ⊤)
      (((SheafOfModules.exteriorPower (Spec A).sheaf d).map
          ((relativeDifferentialsRestrictIso k j).hom ≫
            (relativeDifferentialsSpecIso k A).hom)).val.app (op ⊤)
        (((restrictExteriorPowerIso j d).inv.app (Ωmv k d)).val.app (op ⊤)
          (sheafWedge (Pmv k d) (Ωmv k d) d (j ''ᵁ ⊤) ω))) = _
  rw [chartDetIso_step2 k d i, chartDetIso_step3 k d i]
  exact tildeExteriorPowerIso_inv_toOpen_mk d (ModuleCat.of A Ω[A⁄k]) ⊤ ⇑b

private lemma bijective_canonicalMap_app_chart (i : Fin (d + 1)) :
    Function.Bijective ((canonicalMap k d).app (Umv k d i)) := by
  let A : CommRingCat.{u} := .of (MvPolynomial (Fin d) k)
  let E : ModuleCat.{u} A := (ModuleCat.of A Ω[A⁄k]).exteriorPower d
  let j := chartImm k d i
  have hj : j ''ᵁ ⊤ = Umv k d i := image_chartImm_top k d i
  let resTop : Γ(Λmv k d, Umv k d i) → Γ((Λmv k d).restrict j, ⊤) :=
    (Λmv k d).presheaf.map (eqToHom hj).op ≫ ((Λmv k d).restrictAppIso j ⊤).inv
  have hresTop_bij : Function.Bijective resTop := by
    have _ : IsIso ((Λmv k d).presheaf.map (eqToHom hj).op ≫
        ((Λmv k d).restrictAppIso j ⊤).inv) := inferInstance
    exact ConcreteCategory.bijective_of_isIso _
  let eTop : Γ((Λmv k d).restrict j, ⊤) → Γ(tilde E, ⊤) :=
    (chartDetIso k d i).hom.app ⊤
  have heTop_bij : Function.Bijective eTop := by
    refine Function.bijective_iff_has_inverse.mpr ⟨(chartDetIso k d i).inv.app ⊤, ?_, ?_⟩
    · intro x
      exact ConcreteCategory.congr_hom
        (congrArg (fun α ↦ α.app ⊤) (chartDetIso k d i).hom_inv_id) x
    · intro x
      exact ConcreteCategory.congr_hom
        (congrArg (fun α ↦ α.app ⊤) (chartDetIso k d i).inv_hom_id) x
  let b := KaehlerDifferential.mvPolynomialBasis k (Fin d)
  let bTop : E ≃ₗ[A] A := b.exteriorPowerTopEquiv
  let toOpenΓ : E → Γ(tilde E, ⊤) := fun v ↦ tilde.toOpen E ⊤ v
  let baseForm : Γ(Λmv k d, Umv k d i) :=
    sheafWedge (Pmv k d) (Ωmv k d) d (Umv k d i)
      (fun r ↦ ((Pmv k d).universalDerivation k).d (coordSec k d i (i.succAbove r)))
  have heTop_base : eTop (resTop baseForm) =
      toOpenΓ (ModuleCat.exteriorPower.mk (M := ModuleCat.of A Ω[A⁄k]) ⇑b) :=
    chartDetIso_baseForm k d i
  let φ : Γ(Pmv k d, Umv k d i) ≃+* A :=
    (((Pmv k d).presheaf.mapIso (eqToIso hj).op ≪≫
      j.appIso ⊤ ≪≫ Scheme.ΓSpecIso A).commRingCatIsoToRingEquiv)
  have hcomp_eq : ∀ a : Γ(Pmv k d, Umv k d i),
      eTop (resTop ((canonicalMap k d).app (Umv k d i)
        (chartEquiv k d i (Umv k d i) le_rfl a))) =
      toOpenΓ (bTop.symm (((-1 : ℤ) ^ i.val) • φ a)) := by
    intro a
    rw [chartEquiv_apply, canonicalMap_app_chart, chartForm]
    have h1 : resTop (a • ((-1 : ℤ) ^ i.val) • baseForm) =
        ((j.appIso ⊤).hom ((Pmv k d).presheaf.map (eqToHom hj).op a)) •
          ((-1 : ℤ) ^ i.val) • resTop baseForm := by
      dsimp only [resTop]
      rw [ConcreteCategory.comp_apply, Scheme.Modules.map_smul,
        map_zsmul ((Λmv k d).presheaf.map (eqToHom hj).op).hom,
        Scheme.Modules.smul_restrictAppIso_inv_apply,
        map_zsmul (((Λmv k d).restrictAppIso j ⊤).inv).hom]
      rfl
    have h2 : eTop (resTop (a • ((-1 : ℤ) ^ i.val) • baseForm)) =
        ((Scheme.ΓSpecIso A).inv (φ a)) •
          ((-1 : ℤ) ^ i.val) • eTop (resTop baseForm) := by
      rw [h1]
      dsimp only [eTop]
      rw [(chartDetIso k d i).hom.app_smul, map_zsmul ((chartDetIso k d i).hom.app ⊤).hom]
      congr 1
      change (j.appIso ⊤).hom ((Pmv k d).presheaf.map (eqToHom hj).op a) =
        (Scheme.ΓSpecIso A).inv ((Scheme.ΓSpecIso A).hom
          ((j.appIso ⊤).hom ((Pmv k d).presheaf.map (eqToHom hj).op a)))
      exact (Iso.hom_inv_id_apply (Scheme.ΓSpecIso A) _).symm
    have hbSymm : bTop.symm (((-1 : ℤ) ^ i.val) • φ a) =
        (((-1 : ℤ) ^ i.val) • φ a) •
          ModuleCat.exteriorPower.mk (M := ModuleCat.of A Ω[A⁄k]) ⇑b :=
      b.exteriorPowerTopEquiv_symm_apply (((-1 : ℤ) ^ i.val) • φ a)
    let m0 : E := ((-1 : ℤ) ^ i.val) •
      ModuleCat.exteriorPower.mk (M := ModuleCat.of A Ω[A⁄k]) ⇑b
    have htoOpen_zsmul : ((-1 : ℤ) ^ i.val) •
          toOpenΓ (ModuleCat.exteriorPower.mk (M := ModuleCat.of A Ω[A⁄k]) ⇑b) =
        toOpenΓ m0 :=
      (map_zsmul (tilde.toOpen E ⊤).hom _ _).symm
    have hsmul : ((Scheme.ΓSpecIso A).inv (φ a)) • toOpenΓ m0 = toOpenΓ (φ a • m0) := by
      have htop : ((Spec A).presheaf.map (⊤ : (Spec A).Opens).leTop.op)
          ((Scheme.ΓSpecIso A).inv (φ a)) = (Scheme.ΓSpecIso A).inv (φ a) :=
        ConcreteCategory.congr_hom ((Spec A).presheaf.map_id (op ⊤)) _
      have h1 : toOpenΓ (φ a • m0) =
          ((Spec A).presheaf.map (⊤ : (Spec A).Opens).leTop.op)
            ((Scheme.ΓSpecIso A).inv (φ a)) • toOpenΓ m0 :=
        ((tilde.toOpen E ⊤).hom.map_smul (φ a) m0).trans
          (Scheme.Modules.smul_Spec_def (M := tilde E) (U := ⊤) (φ a) (toOpenΓ m0))
      rw [htop] at h1
      exact h1.symm
    rw [h2, heTop_base, hbSymm, htoOpen_zsmul, hsmul]
    congr 1
    dsimp only [m0]
    rw [smul_comm, smul_assoc]
  let g : Γ(Pmv k d, Umv k d i) → Γ(tilde E, ⊤) :=
    fun a ↦ toOpenΓ (bTop.symm (((-1 : ℤ) ^ i.val) • φ a))
  have hg_bij : Function.Bijective g := by
    have _ : IsIso (tilde.toOpen E ⊤) := tilde.isIso_toOpen_top
    have htoOpen : Function.Bijective toOpenΓ :=
      ConcreteCategory.bijective_of_isIso (tilde.toOpen E ⊤)
    have hsign_bij : Function.Bijective (fun x : A ↦ ((-1 : ℤ) ^ i.val) • x) := by
      let u : ℤˣ := (-1 : ℤˣ) ^ i.val
      have heq : (fun x : A ↦ ((-1 : ℤ) ^ i.val) • x) = fun x : A ↦ u • x := by
        funext x
        rw [Units.smul_def]
        simp [u]
      rw [heq]
      exact (MulAction.toPerm u).bijective
    exact htoOpen.comp (bTop.symm.bijective.comp (hsign_bij.comp φ.bijective))
  have hcomp_bij : Function.Bijective (fun a ↦ eTop (resTop ((canonicalMap k d).app (Umv k d i)
      (chartEquiv k d i (Umv k d i) le_rfl a)))) := by
    have hfun : (fun a ↦ eTop (resTop ((canonicalMap k d).app (Umv k d i)
        (chartEquiv k d i (Umv k d i) le_rfl a)))) = g :=
      funext hcomp_eq
    rw [hfun]
    exact hg_bij
  have hmid : Function.Bijective (fun s ↦ eTop (resTop ((canonicalMap k d).app (Umv k d i) s))) :=
    (Function.Bijective.of_comp_iff _ (chartEquiv k d i (Umv k d i) le_rfl).bijective).mp hcomp_bij
  exact (Function.Bijective.of_comp_iff' (heTop_bij.comp hresTop_bij) _).mp hmid

private instance instIsIsoCanonicalMap : IsIso (canonicalMap k d) := by
  let _ := SmoothOfRelativeDimension.smooth d
    (coordProjectiveSpace k (Fin (d + 1)) ↘ Spec (.of k))
  have haff : ∀ i : Fin (d + 1), IsAffineOpen (Umv k d i) := fun i ↦
    Proj.isAffineOpen_basicOpen (𝒜mv k d) (MvPolynomial.X i)
      (X_mem_homogeneousSubmodule_one k (Fin (d + 1)) i) Nat.one_pos
  have _ : (Omv k d).IsQuasicoherent :=
    Proj.isQuasicoherent_twistingSheaf (𝒜mv k d) (-(d + 1 : ℤ))
  have hΛeq : Λmv k d =
      ((FiniteLocallyFreeSheaf.determinant (Pmv k d) d).obj
        (fixedRankRelativeDifferentials k (Pmv k d) d)).obj := by
    change (SheafOfModules.exteriorPower (Pmv k d).sheaf d).obj (Ωmv k d) = _
    rw [FiniteLocallyFreeSheaf.determinant_obj_obj, fixedRankRelativeDifferentials_obj,
      FiniteLocallyFreeSheaf.relativeDifferentials_obj]
  have _ : (Λmv k d).IsQuasicoherent := by
    rw [hΛeq]
    infer_instance
  exact Scheme.Modules.Hom.isIso_of_bijective_app (canonicalMap k d) haff
    (iSup_coordBasicOpen k (Fin (d + 1))) (bijective_canonicalMap_app_chart k d)

end ChartBijectivity

/-! ### 6. Main Canonical-Sheaf Isomorphisms -/

section MainIsomorphisms

variable (k : Type u) [Field k] (d : ℕ)

/-- **Canonical sheaf of coordinate projective space**:
`𝒪_{ℙ(Fin (d + 1); k)}(-(d + 1)) ≅ ω_{ℙ(Fin (d + 1); k) / k}` for all `d : ℕ`. -/
def projectiveSpaceMvCanonicalIso :
    let +zeta _ := SmoothOfRelativeDimension.smooth d
      (coordProjectiveSpace k (Fin (d + 1)) ↘ Spec (.of k))
    Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) k) (-(d + 1 : ℤ)) ≅
      (canonicalSheaf k (coordProjectiveSpace k (Fin (d + 1)))).obj :=
  let _ := SmoothOfRelativeDimension.smooth d
    (coordProjectiveSpace k (Fin (d + 1)) ↘ Spec (.of k))
  @asIso _ _ _ _ (canonicalMap k d) (instIsIsoCanonicalMap k d) ≪≫
    eqToIso (by
      change (SheafOfModules.exteriorPower (Pmv k d).sheaf d).obj (Ωmv k d) =
        ((FiniteLocallyFreeSheaf.determinant (Pmv k d) d).obj
          (fixedRankRelativeDifferentials k (Pmv k d) d)).obj
      rw [FiniteLocallyFreeSheaf.determinant_obj_obj, fixedRankRelativeDifferentials_obj,
        FiniteLocallyFreeSheaf.relativeDifferentials_obj]) ≪≫
    ((SheafOfModules.isInvertible (Pmv k d)).ι.mapIso
      (canonicalSheafIsoDeterminant k (Pmv k d) d)).symm

private def symToMvGradedHom :
    TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (d + 1) → k) →+*ᵍ
      MvPolynomial.homogeneousSubmodule (Fin (d + 1)) k where
  toRingHom := (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun k (Fin (d + 1)))).toRingHom
  map_mem hx := (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
    ((SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff k (Fin (d + 1) → k)
      (Pi.basisFun k (Fin (d + 1))) _ _).mpr hx)

private def mvToSymGradedHom :
    MvPolynomial.homogeneousSubmodule (Fin (d + 1)) k →+*ᵍ
      TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (d + 1) → k) where
  toRingHom := (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun k (Fin (d + 1)))).symm.toRingHom
  map_mem hx := (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff k (Fin (d + 1) → k)
      (Pi.basisFun k (Fin (d + 1))) _ _).mp <| by
    change (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun k (Fin (d + 1)))
      ((SymmetricAlgebra.equivMvPolynomial (Pi.basisFun k (Fin (d + 1)))).symm _)).IsHomogeneous _
    rw [AlgEquiv.apply_symm_apply]
    exact (MvPolynomial.mem_homogeneousSubmodule _ _).mp hx

private lemma symMvRightInv :
    Function.RightInverse (mvToSymGradedHom k d) (symToMvGradedHom k d) :=
  (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun k (Fin (d + 1)))).apply_symm_apply

private lemma symMvLeftInv :
    Function.LeftInverse (mvToSymGradedHom k d) (symToMvGradedHom k d) :=
  (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun k (Fin (d + 1)))).symm_apply_apply

private def mvIsoSym :
    coordProjectiveSpace k (Fin (d + 1)) ≅
      Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (d + 1) → k)) :=
  Proj.mapIso (symToMvGradedHom k d) (mvToSymGradedHom k d)
    (symMvRightInv k d) (symMvLeftInv k d)

private instance instIsOverMvIsoSymInv : (mvIsoSym k d).inv.IsOver (Spec (.of k)) where
  comp_over := by
    rw [mvIsoSym, Proj.mapIso_inv, over_coordProjectiveSpace, coordProjectiveSpaceToSpec_def,
      TauCeti.SymmetricAlgebra.over_eq_projToSpec, TauCeti.SymmetricAlgebra.projToSpec_def,
      ← Proj.toSpecCoeff_def]
    refine Proj.map_toSpecCoeff _ (mvToSymGradedHom k d) _ fun r ↦ Subtype.ext ?_
    change (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun k (Fin (d + 1)))).symm
        (algebraMap k (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) k 0) r :
          MvPolynomial (Fin (d + 1)) k) =
      (algebraMap k (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (d + 1) → k) 0) r :
        SymmetricAlgebra k (Fin (d + 1) → k))
    rw [SetLike.GradeZero.coe_algebraMap, SetLike.GradeZero.coe_algebraMap]
    exact (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun k (Fin (d + 1)))).symm.commutes r

/-- **Canonical sheaf of symmetric-algebra projective space**:
`𝒪_{Proj Sym(k^{d+1})}(-(d + 1)) ≅ ω_{Proj Sym(k^{d+1}) / k}` for all `d : ℕ`. -/
def projectiveSpaceSymCanonicalIso :
    let +zeta _ := SmoothOfRelativeDimension.smooth d
      (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (d + 1) → k)) ↘ Spec (.of k))
    Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (d + 1) → k))
        (-(d + 1 : ℤ)) ≅
      (canonicalSheaf k
        (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (d + 1) → k)))).obj := by
  let _ := SmoothOfRelativeDimension.smooth d
    (coordProjectiveSpace k (Fin (d + 1)) ↘ Spec (.of k))
  let _ := SmoothOfRelativeDimension.smooth d
    (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (d + 1) → k)) ↘ Spec (.of k))
  let e := mvIsoSym k d
  have heinv : e.inv = Proj.map (mvToSymGradedHom k d)
      (HomogeneousIdeal.irrelevant_le_map_of_surjective (mvToSymGradedHom k d)
        (symMvLeftInv k d).surjective) :=
    Proj.mapIso_inv (symToMvGradedHom k d) (mvToSymGradedHom k d)
      (symMvRightInv k d) (symMvLeftInv k d)
  let eTwist : (Scheme.Modules.pullback e.inv).obj
        (Proj.twistingSheaf (𝒜mv k d) (-(d + 1 : ℤ))) ≅
      Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (d + 1) → k))
        (-(d + 1 : ℤ)) :=
    eqToIso (congrArg (fun f ↦ (Scheme.Modules.pullback f).obj _) heinv) ≪≫
      Proj.pullbackTwistingSheafIso (mvToSymGradedHom k d) _ MvPolynomial.X
        (X_mem_homogeneousSubmodule_one k (Fin (d + 1)))
        (iSup_coordBasicOpen k (Fin (d + 1))) (-(d + 1 : ℤ))
  exact eTwist.symm ≪≫
    (Scheme.Modules.pullback e.inv).mapIso (projectiveSpaceMvCanonicalIso k d) ≪≫
    eqToIso (InvertibleSheaf.pullback_obj_obj e.inv (canonicalSheaf k (Pmv k d))).symm ≪≫
    (SheafOfModules.isInvertible _).ι.mapIso (pullbackCanonicalSheafIso k e.inv)

end MainIsomorphisms

end AlgebraicGeometry

end
