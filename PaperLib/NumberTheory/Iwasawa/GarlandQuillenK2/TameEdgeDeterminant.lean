/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.GarlandQuillenK2.TameSteinitzStaircase

import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Edge Determinants, Staircase Edge Classes, and Parahoric Congruence Vanishing

Establishes under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, `0` megatheorems)
the coordinate-free edge determinant, staircase edge-class calculus, parahoric congruence kernel
vanishing, and forward Steinitz edge-determinant invariance for every `LocalSplitPair F₀ v`:

1. **Coordinate-Free Edge Quotient and Determinant (`EdgeQuot`, `edgeDet`)**: equips
   `L₁ / L₀` for every building `1`-simplex `e = (L₀, L₁)` with its `k_v`-vector-space structure,
   conjugation-invariant stabilizer determinant `edgeDet F₀ v e g hfix : (kv F₀ v)ˣ`, and explicit
   matrix determinant formula on canonical edges `canonPair m a b hab`.
2. **Staircase Edge Classes (`edgeClass`)**: establishes multiplicativity, commutator vanishing,
   conjugation invariance, degenerate-edge vanishing, triangle coboundary relations, functoriality,
   and Shapiro `q = 1` generation of `localSplitQuot P` by canonical edge classes.
3. **Parahoric Congruence Vanishing and Steinitz Edge Invariance**: proves
   `congruence_edgeClass_zero` via `ker_steinbergMap_surjective` and finite-field `K₂` vanishing,
   and `exists_steinitzForward_edge` preserving `canonLat F₀ v 0 d` and `edgeDet`.
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open PaperLib.Algebra.KTheory (AlgebraicK2)
open Matrix NumberField TauCeti PaperLib.NumberTheory.Iwasawa.TameBoundaryLocalization
open PaperLib.NumberTheory.Iwasawa.GarlandQuillenK2.TameBarStaircase
open PaperLib.NumberTheory.Iwasawa.GarlandQuillenK2.TameLatticeBuilding
open PaperLib.NumberTheory.Iwasawa.GarlandQuillenK2.TameAvoidStabilize
open PaperLib.NumberTheory.Iwasawa.GarlandQuillenK2.TameOrbitAcyclicity
open PaperLib.NumberTheory.Iwasawa.GarlandQuillenK2.TameSteinitzStaircase
open scoped BigOperators commutatorElement NumberField
open scoped PaperLib.NumberTheory.Iwasawa.GarlandQuillenK2.TameLatticeBuilding

namespace PaperLib.NumberTheory.Iwasawa.GarlandQuillenK2.TameEdgeDeterminant

section EdgeDeterminant

variable (F₀ : Type) [Field F₀] [NumberField F₀] (v : HeightOneSpectrum (𝓞 F₀))

/-- Coordinate-free quotient `L₁ / L₀` attached to an edge `e = (L₀, L₁)` of `ℬ̃_∞`
(`\label{def:gqk2-tpr-edge-det}`). -/
abbrev EdgeQuot (e : BuildingSimplex F₀ v 1) :=
  (e.1 1).1 ⧸ (e.1 0).1.comap (e.1 1).1.subtype

private lemma rv_smul_edgeQuot_eq_zero (e : BuildingSimplex F₀ v 1) {r : Rv F₀ v}
    (hr : rvResidue F₀ v r = 0) (x : EdgeQuot F₀ v e) : r • x = 0 := by
  induction x using Submodule.Quotient.induction_on with
  | H w =>
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
      Submodule.coe_subtype]
    have hr_le : v.valuation F₀ (r : F₀) ≤ WithZero.exp (-1 : ℤ) :=
      (rvResidue_eq_zero_iff_le F₀ v r).mp hr
    have hq_mem : (r : F₀) / unifF F₀ v ∈ Rv F₀ v := by
      rw [mem_rv_iff, map_div₀, val_unifF F₀ v]
      calc v.valuation F₀ (r : F₀) / WithZero.exp (-1 : ℤ)
          ≤ WithZero.exp (-1 : ℤ) / WithZero.exp (-1 : ℤ) :=
            div_le_div_of_nonneg_right hr_le zero_le
        _ = 1 := div_self WithZero.exp_ne_zero
    have hw_unif : unifF F₀ v • w.1 ∈ (e.1 0).1 :=
      (mem_unifInvSmul_iff F₀ v _ _).mp (e.2 w.2)
    have hmul : (r • w).1 = (⟨(r : F₀) / unifF F₀ v, hq_mem⟩ : Rv F₀ v) • (unifF F₀ v • w.1) := by
      ext k
      change (r : F₀) * w.1 k = ((r : F₀) / unifF F₀ v) * (unifF F₀ v * w.1 k)
      rw [← mul_assoc, div_mul_cancel₀ _ (unifF_ne_zero F₀ v)]
    rw [hmul]
    exact (e.1 0).1.smul_mem ⟨(r : F₀) / unifF F₀ v, hq_mem⟩ hw_unif

/-- `kv F₀ v`-module structure on `EdgeQuot F₀ v e`. -/
scoped instance instModuleKvEdgeQuot (e : BuildingSimplex F₀ v 1) :
    Module (kv F₀ v) (EdgeQuot F₀ v e) where
  smul c x := (rvResidue_surjective F₀ v c).choose • x
  one_smul x := by
    have h1 : rvResidue F₀ v ((rvResidue_surjective F₀ v 1).choose - 1) = 0 := by
      rw [map_sub, (rvResidue_surjective F₀ v 1).choose_spec, map_one, sub_self]
    have h0 := rv_smul_edgeQuot_eq_zero F₀ v e h1 x
    rw [sub_smul, one_smul, sub_eq_zero] at h0; exact h0
  mul_smul c₁ c₂ x := by
    have h : rvResidue F₀ v ((rvResidue_surjective F₀ v (c₁ * c₂)).choose -
        (rvResidue_surjective F₀ v c₁).choose * (rvResidue_surjective F₀ v c₂).choose) = 0 := by
      rw [map_sub, map_mul, (rvResidue_surjective F₀ v _).choose_spec,
        (rvResidue_surjective F₀ v c₁).choose_spec, (rvResidue_surjective F₀ v c₂).choose_spec,
        sub_self]
    have h0 := rv_smul_edgeQuot_eq_zero F₀ v e h x
    rw [sub_smul, mul_smul, sub_eq_zero] at h0; exact h0
  smul_zero c := smul_zero (rvResidue_surjective F₀ v c).choose
  smul_add c x y := smul_add (rvResidue_surjective F₀ v c).choose x y
  add_smul c₁ c₂ x := by
    have h : rvResidue F₀ v ((rvResidue_surjective F₀ v (c₁ + c₂)).choose -
        ((rvResidue_surjective F₀ v c₁).choose + (rvResidue_surjective F₀ v c₂).choose)) = 0 := by
      rw [map_sub, map_add, (rvResidue_surjective F₀ v _).choose_spec,
        (rvResidue_surjective F₀ v c₁).choose_spec, (rvResidue_surjective F₀ v c₂).choose_spec,
        sub_self]
    have h0 := rv_smul_edgeQuot_eq_zero F₀ v e h x
    rw [sub_smul, add_smul, sub_eq_zero] at h0; exact h0
  zero_smul x := by
    have h0 : rvResidue F₀ v (rvResidue_surjective F₀ v 0).choose = 0 :=
      (rvResidue_surjective F₀ v 0).choose_spec
    exact rv_smul_edgeQuot_eq_zero F₀ v e h0 x

lemma edgeQuot_smul_rv (e : BuildingSimplex F₀ v 1) (r : Rv F₀ v) (x : EdgeQuot F₀ v e) :
    rvResidue F₀ v r • x = r • x := by
  have h : rvResidue F₀ v ((rvResidue_surjective F₀ v (rvResidue F₀ v r)).choose - r) = 0 := by
    rw [map_sub, (rvResidue_surjective F₀ v _).choose_spec, sub_self]
  have h0 := rv_smul_edgeQuot_eq_zero F₀ v e h x
  rw [sub_smul, sub_eq_zero] at h0
  change (rvResidue_surjective F₀ v (rvResidue F₀ v r)).choose • x = r • x
  exact h0

/-- Action of `GL(F₀)` on `1`-simplices of `ℬ̃_∞`. -/
def actEdge (g : TauCeti.StableGeneralLinearGroup F₀) (e : BuildingSimplex F₀ v 1) :
    BuildingSimplex F₀ v 1 :=
  ⟨⟨fun i ↦ g • e.1 i, fun _ _ h ↦ (smul_rvLattice_val F₀ v _ _).trans_le
      ((mapLat_mono F₀ v _ (e.1.monotone h)).trans_eq (smul_rvLattice_val F₀ v _ _).symm)⟩,
    (smul_rvLattice_val F₀ v _ _).trans_le ((mapLat_mono F₀ v _ e.2).trans_eq
      ((unifInvSmul_mapLat F₀ v _ _).symm.trans
        (congrArg (unifInvSmul F₀ v) (smul_rvLattice_val F₀ v _ _).symm)))⟩

@[simp]
lemma actEdge_apply (g : TauCeti.StableGeneralLinearGroup F₀) (e : BuildingSimplex F₀ v 1)
    (i : Fin 2) : (actEdge F₀ v g e).1 i = g • e.1 i := by rfl

@[simp]
lemma actEdge_one (e : BuildingSimplex F₀ v 1) : actEdge F₀ v 1 e = e :=
  Subtype.ext (OrderHom.ext _ _ (funext fun i ↦ by rw [actEdge_apply, one_smul]))

lemma actEdge_mul (g₁ g₂ : TauCeti.StableGeneralLinearGroup F₀) (e : BuildingSimplex F₀ v 1) :
    actEdge F₀ v (g₁ * g₂) e = actEdge F₀ v g₁ (actEdge F₀ v g₂ e) :=
  Subtype.ext (OrderHom.ext _ _ (funext fun i ↦ by simp [mul_smul]))

lemma actEdge_inv_of_fix {g : TauCeti.StableGeneralLinearGroup F₀} {e : BuildingSimplex F₀ v 1}
    (hfix : actEdge F₀ v g e = e) : actEdge F₀ v g⁻¹ e = e := by
  calc actEdge F₀ v g⁻¹ e = actEdge F₀ v g⁻¹ (actEdge F₀ v g e) := by rw [hfix]
    _ = actEdge F₀ v (g⁻¹ * g) e := (actEdge_mul F₀ v g⁻¹ g e).symm
    _ = e := by rw [inv_mul_cancel, actEdge_one]

lemma actEdge_conj_of_fix (h : TauCeti.StableGeneralLinearGroup F₀)
    {g : TauCeti.StableGeneralLinearGroup F₀} {e : BuildingSimplex F₀ v 1}
    (hfix : actEdge F₀ v g e = e) :
    actEdge F₀ v (h * g * h⁻¹) (actEdge F₀ v h e) = actEdge F₀ v h e := by
  rw [actEdge_mul, actEdge_mul, ← actEdge_mul F₀ v h⁻¹ h, inv_mul_cancel, actEdge_one, hfix]

lemma actEdge_elemDToGL (P : LocalSplitPair F₀ v)
    (g : TauCeti.StableGeneralLinearGroup.elementarySubgroup P.D)
    (e : BuildingSimplex F₀ v 1) :
    actEdge F₀ v (P.elemDToGL g) e = ((buildingComplex F₀ v P.elemDToGL).instAct 1).smul g e :=
  Subtype.ext (OrderHom.ext _ _ (funext fun _ ↦ rfl))

/-- Induced `k_v`-linear equivalence `EdgeQuot e ≃ₗ[kv] EdgeQuot (actEdge g e)`. -/
def edgeMap (g : TauCeti.StableGeneralLinearGroup F₀) (e : BuildingSimplex F₀ v 1) :
    EdgeQuot F₀ v e ≃ₗ[kv F₀ v] EdgeQuot F₀ v (actEdge F₀ v g e) :=
  let fwdRv : (e.1 1).1 →ₗ[Rv F₀ v] ((actEdge F₀ v g e).1 1).1 :=
    { toFun := fun w ↦ ⟨stableGLToAut F₀ g w.1, by
        rw [actEdge_apply, smul_rvLattice_val]; exact mapLat_apply_mem g w.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun r _ ↦ Subtype.ext (by
        change stableGLToAut F₀ g ((r : F₀) • _) = (r : F₀) • stableGLToAut F₀ g _
        exact map_smul _ _ _) }
  let bwdRv : ((actEdge F₀ v g e).1 1).1 →ₗ[Rv F₀ v] (e.1 1).1 :=
    { toFun := fun w ↦ ⟨stableGLToAut F₀ g⁻¹ w.1, by
        have hw : w.1 ∈ (g • e.1 1).1 := w.2
        rwa [smul_rvLattice_val, mem_mapLat_iff] at hw⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun r _ ↦ Subtype.ext (by
        change stableGLToAut F₀ g⁻¹ ((r : F₀) • _) = (r : F₀) • stableGLToAut F₀ g⁻¹ _
        exact map_smul _ _ _) }
  let fwdQ : EdgeQuot F₀ v e →ₗ[Rv F₀ v] EdgeQuot F₀ v (actEdge F₀ v g e) :=
    Submodule.mapQ _ _ fwdRv fun w hw ↦ by
      simp only [Submodule.mem_comap, Submodule.coe_subtype] at hw ⊢
      change stableGLToAut F₀ g w.1 ∈ (g • e.1 0).1
      rw [smul_rvLattice_val]; exact mapLat_apply_mem g hw
  let bwdQ : EdgeQuot F₀ v (actEdge F₀ v g e) →ₗ[Rv F₀ v] EdgeQuot F₀ v e :=
    Submodule.mapQ _ _ bwdRv fun w hw ↦ by
      simp only [Submodule.mem_comap, Submodule.coe_subtype] at hw ⊢
      change stableGLToAut F₀ g⁻¹ w.1 ∈ (e.1 0).1
      have hw' : w.1 ∈ (g • e.1 0).1 := hw
      rwa [smul_rvLattice_val, mem_mapLat_iff] at hw'
  { toFun := fwdQ
    invFun := bwdQ
    map_add' := map_add fwdQ
    map_smul' := fun c x ↦ by
      obtain ⟨r, rfl⟩ := rvResidue_surjective F₀ v c
      rw [RingHom.id_apply, edgeQuot_smul_rv, edgeQuot_smul_rv, map_smul]
    left_inv := fun x ↦ by
      induction x using Submodule.Quotient.induction_on with
      | H w =>
        change Submodule.Quotient.mk (bwdRv (fwdRv w)) = Submodule.Quotient.mk w
        congr 1; apply Subtype.ext
        change stableGLToAut F₀ g⁻¹ (stableGLToAut F₀ g w.1) = w.1
        rw [map_inv]; exact (stableGLToAut F₀ g).symm_apply_apply w.1
    right_inv := fun x ↦ by
      induction x using Submodule.Quotient.induction_on with
      | H w =>
        change Submodule.Quotient.mk (fwdRv (bwdRv w)) = Submodule.Quotient.mk w
        congr 1; apply Subtype.ext
        change stableGLToAut F₀ g (stableGLToAut F₀ g⁻¹ w.1) = w.1
        rw [map_inv]; exact (stableGLToAut F₀ g).apply_symm_apply w.1 }

lemma edgeMap_mk (g : TauCeti.StableGeneralLinearGroup F₀) (e : BuildingSimplex F₀ v 1)
    (w : (e.1 1).1) :
    edgeMap F₀ v g e (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk ⟨stableGLToAut F₀ g w.1, by
        rw [actEdge_apply, smul_rvLattice_val]; exact mapLat_apply_mem g w.2⟩ := by rfl

/-- Transport equivalence `EdgeQuot e₁ ≃ₗ[kv] EdgeQuot e₂` along an edge equality `e₁ = e₂`. -/
def edgeCast {e₁ e₂ : BuildingSimplex F₀ v 1} (h : e₁ = e₂) :
    EdgeQuot F₀ v e₁ ≃ₗ[kv F₀ v] EdgeQuot F₀ v e₂ :=
  h ▸ LinearEquiv.refl (kv F₀ v) (EdgeQuot F₀ v e₁)

lemma edgeCast_mk {e₁ e₂ : BuildingSimplex F₀ v 1} (h : e₁ = e₂) (w : (e₁.1 1).1) :
    edgeCast F₀ v h (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk ⟨w.1, by subst h; exact w.2⟩ := by
  subst h; rfl

/-- Stabilizer `k_v`-linear automorphism on `EdgeQuot F₀ v e` (`\label{def:gqk2-tpr-edge-det}`). -/
def edgeAut (e : BuildingSimplex F₀ v 1) (g : TauCeti.StableGeneralLinearGroup F₀)
    (hfix : actEdge F₀ v g e = e) :
    EdgeQuot F₀ v e ≃ₗ[kv F₀ v] EdgeQuot F₀ v e :=
  (edgeMap F₀ v g e).trans (edgeCast F₀ v hfix)

lemma edgeAut_mk (e : BuildingSimplex F₀ v 1) (g : TauCeti.StableGeneralLinearGroup F₀)
    (hfix : actEdge F₀ v g e = e) (w : (e.1 1).1) :
    edgeAut F₀ v e g hfix (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk ⟨stableGLToAut F₀ g w.1, by
        have h1 : stableGLToAut F₀ g w.1 ∈ ((actEdge F₀ v g e).1 1).1 := by
          rw [actEdge_apply, smul_rvLattice_val]; exact mapLat_apply_mem g w.2
        rwa [hfix] at h1⟩ := by
  dsimp only [edgeAut, LinearEquiv.trans_apply]
  rw [edgeMap_mk, edgeCast_mk]

/-- Coordinate-free edge determinant `edgeDet e g hfix ∈ (kv F₀ v)ˣ`
(`\label{def:gqk2-tpr-edge-det}`). -/
def edgeDet (e : BuildingSimplex F₀ v 1) (g : TauCeti.StableGeneralLinearGroup F₀)
    (hfix : actEdge F₀ v g e = e) : (kv F₀ v)ˣ :=
  LinearEquiv.det (edgeAut F₀ v e g hfix)

lemma edgeDet_one (e : BuildingSimplex F₀ v 1) :
    edgeDet F₀ v e 1 (actEdge_one F₀ v e) = 1 := by
  have heq : edgeAut F₀ v e 1 (actEdge_one F₀ v e) = LinearEquiv.refl _ _ := by
    refine LinearEquiv.ext fun x ↦ ?_
    induction x using Submodule.Quotient.induction_on with
    | H w => rw [edgeAut_mk]; simp
  rw [edgeDet, heq, LinearEquiv.det_refl]

lemma edgeDet_mul (e : BuildingSimplex F₀ v 1)
    {g₁ g₂ : TauCeti.StableGeneralLinearGroup F₀}
    (h₁ : actEdge F₀ v g₁ e = e) (h₂ : actEdge F₀ v g₂ e = e) :
    edgeDet F₀ v e (g₁ * g₂) (by rw [actEdge_mul, h₂, h₁]) =
      edgeDet F₀ v e g₁ h₁ * edgeDet F₀ v e g₂ h₂ := by
  have heq : edgeAut F₀ v e (g₁ * g₂) (by rw [actEdge_mul, h₂, h₁]) =
      (edgeAut F₀ v e g₂ h₂).trans (edgeAut F₀ v e g₁ h₁) := by
    refine LinearEquiv.ext fun x ↦ ?_
    induction x using Submodule.Quotient.induction_on with
    | H w =>
      rw [LinearEquiv.trans_apply, edgeAut_mk, edgeAut_mk, edgeAut_mk]
      congr 1; apply Subtype.ext; simp [map_mul]
  rw [edgeDet, heq, LinearEquiv.det_trans]; rfl

lemma edgeDet_inv (e : BuildingSimplex F₀ v 1) {g : TauCeti.StableGeneralLinearGroup F₀}
    (hfix : actEdge F₀ v g e = e) :
    edgeDet F₀ v e g⁻¹ (actEdge_inv_of_fix F₀ v hfix) =
      (edgeDet F₀ v e g hfix)⁻¹ := by
  have h1 := edgeDet_mul F₀ v e hfix (actEdge_inv_of_fix F₀ v hfix)
  have hmul : g * g⁻¹ = 1 := mul_inv_cancel g
  have h2 : edgeDet F₀ v e (g * g⁻¹) (by rw [hmul, actEdge_one]) = 1 := by
    simp only [hmul, edgeDet_one]
  exact eq_inv_of_mul_eq_one_right (h1.symm.trans h2)

/-- Conjugation invariance of `edgeDet` (`\label{prop:gqk2-tpr-edge-det-conj}`). -/
lemma edgeDet_conj (e : BuildingSimplex F₀ v 1) (h g : TauCeti.StableGeneralLinearGroup F₀)
    (hfix : actEdge F₀ v g e = e) :
    edgeDet F₀ v (actEdge F₀ v h e) (h * g * h⁻¹) (actEdge_conj_of_fix F₀ v h hfix) =
      edgeDet F₀ v e g hfix := by
  have hconj : edgeAut F₀ v (actEdge F₀ v h e) (h * g * h⁻¹) (actEdge_conj_of_fix F₀ v h hfix) =
      ((edgeMap F₀ v h e).symm.trans (edgeAut F₀ v e g hfix)).trans (edgeMap F₀ v h e) := by
    refine LinearEquiv.ext fun x ↦ ?_
    induction x using Submodule.Quotient.induction_on with
    | H w =>
      have hsymm : (edgeMap F₀ v h e).symm (Submodule.Quotient.mk w) =
          Submodule.Quotient.mk ⟨stableGLToAut F₀ h⁻¹ w.1, by
            have hw : w.1 ∈ (h • e.1 1).1 := w.2
            rwa [smul_rvLattice_val, mem_mapLat_iff] at hw⟩ := by
        apply (edgeMap F₀ v h e).injective
        rw [(edgeMap F₀ v h e).apply_symm_apply, edgeMap_mk]
        congr 1; apply Subtype.ext
        change w.1 = stableGLToAut F₀ h (stableGLToAut F₀ h⁻¹ w.1)
        rw [map_inv]; exact ((stableGLToAut F₀ h).apply_symm_apply w.1).symm
      rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, hsymm, edgeAut_mk, edgeAut_mk,
        edgeMap_mk]
      congr 1; apply Subtype.ext; simp [map_mul]
  rw [edgeDet, hconj, LinearEquiv.det_conj]; rfl

/-- Canonical `1`-simplex `(canonLat m a, canonLat m b)` for `a ≤ b`. -/
@[expose] def canonPair (m : ℤ) (a b : ℕ) (hab : a ≤ b) : BuildingSimplex F₀ v 1 :=
  ⟨⟨fun i ↦ if i.1 = 0 then canonLat F₀ v m a else canonLat F₀ v m b, fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp [canonLat_mono F₀ v m hab] at hij ⊢⟩,
    by
      change (canonLat F₀ v m b).1 ≤ unifInvSmul F₀ v (canonLat F₀ v m a).1
      exact (canonLat_le_unifInvSmul_zero F₀ v m b).trans
        (unifInvSmul_mono F₀ v (canonLat_mono F₀ v m (Nat.zero_le a)))⟩

/-- Canonical `1`-simplex `(canonLat m 0, canonLat m d)`. -/
abbrev canonEdge (m : ℤ) (d : ℕ) : BuildingSimplex F₀ v 1 :=
  canonPair F₀ v m 0 d (Nat.zero_le d)

@[simp]
lemma canonPair_zero (m : ℤ) (a b : ℕ) (hab : a ≤ b) :
    (canonPair F₀ v m a b hab).1 0 = canonLat F₀ v m a := by rfl

@[simp]
lemma canonPair_one (m : ℤ) (a b : ℕ) (hab : a ≤ b) :
    (canonPair F₀ v m a b hab).1 1 = canonLat F₀ v m b := by rfl

lemma canonEdge_eq_canonSimplex (m : ℤ) (d : ℕ) :
    canonEdge F₀ v m d =
      canonSimplex F₀ v ⟨fun i : Fin 2 ↦ if i.1 = 0 then m else m + d, fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp at hij ⊢⟩ := by
  apply Subtype.ext; apply OrderHom.ext; funext i; fin_cases i
  · simp [canonSimplex_apply]
  · simp [canonSimplex_apply]

private def canonPairCoord (m : ℤ) (a b : ℕ) (hab : a ≤ b)
    (w : ((canonPair F₀ v m a b hab).1 1).1) (i : Fin (b - a)) : Rv F₀ v :=
  ⟨unifF F₀ v * w.1 (a + 1 + i.1), by
    rw [mem_rv_iff, map_mul, val_unifF F₀ v]
    have hw := ((mem_canonLat_iff F₀ v m b w.1).mp w.2).2.1 (a + 1 + i.1) (by omega)
      (by have := i.isLt; omega)
    calc WithZero.exp (-1 : ℤ) * v.valuation F₀ (w.1 (a + 1 + i.1))
        ≤ WithZero.exp (-1 : ℤ) * WithZero.exp (1 : ℤ) := mul_le_mul' le_rfl hw
      _ = 1 := by rw [← WithZero.exp_add, neg_add_cancel]; rfl⟩

private def canonPairInvVec (m : ℤ) (a b : ℕ) (hab : a ≤ b) (c : Fin (b - a) → kv F₀ v) :
    ((canonPair F₀ v m a b hab).1 1).1 :=
  ⟨∑ i : Fin (b - a), Finsupp.single (a + 1 + i.1)
      ((unifF F₀ v)⁻¹ * ((rvResidue_surjective F₀ v (c i)).choose : F₀)), by
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [canonPair_one, mem_canonLat_iff]
    refine ⟨by rw [Finsupp.single_eq_of_ne (by omega)]; simp, fun k h1 h2 ↦ ?_, fun k hk ↦ ?_⟩
    · by_cases hk' : k = a + 1 + i.1
      · subst hk'; rw [Finsupp.single_eq_same, map_mul, map_inv₀, val_unifF F₀ v,
          ← WithZero.exp_neg, neg_neg]
        exact (mul_le_mul' le_rfl ((mem_rv_iff F₀ v).mp
          (rvResidue_surjective F₀ v (c i)).choose.2)).trans_eq (mul_one _)
      · rw [Finsupp.single_eq_of_ne hk']; simp
    · rw [Finsupp.single_eq_of_ne (by have := i.isLt; omega)]; simp⟩

private lemma canonPairInvVec_apply (m : ℤ) (a b : ℕ) (hab : a ≤ b)
    (c : Fin (b - a) → kv F₀ v) (k : ℕ) :
    (canonPairInvVec F₀ v m a b hab c).1 k =
      if hk : a < k ∧ k ≤ b then
        (unifF F₀ v)⁻¹ * ((rvResidue_surjective F₀ v (c ⟨k - (a + 1), by omega⟩)).choose : F₀)
      else 0 := by
  change Finsupp.lapply (R := F₀) k (∑ i : Fin (b - a), _) = _
  rw [map_sum]; simp only [Finsupp.lapply_apply]
  by_cases hk : a < k ∧ k ≤ b
  · rw [dite_eq_left hk, Finset.sum_eq_single ⟨k - (a + 1), by omega⟩]
    · rw [show a + 1 + (k - (a + 1)) = k by omega, Finsupp.single_eq_same]
    · intro i _ hi; rw [Finsupp.single_eq_of_ne (by intro heq; apply hi; ext; dsimp; omega)]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · rw [dite_eq_right hk]
    exact Finset.sum_eq_zero fun i _ ↦ Finsupp.single_eq_of_ne (by have := i.isLt; omega)

/-- Explicit basis identification `EdgeQuot (canonPair m a b hab) ≃ₗ[kv] (Fin (b - a) → kv)`. -/
def canonPairEquiv (m : ℤ) (a b : ℕ) (hab : a ≤ b) :
    EdgeQuot F₀ v (canonPair F₀ v m a b hab) ≃ₗ[kv F₀ v] (Fin (b - a) → kv F₀ v) :=
  let _ : Module (Rv F₀ v) (kv F₀ v) := Module.compHom (kv F₀ v) (rvResidue F₀ v)
  let evalCoord : ((canonPair F₀ v m a b hab).1 1).1 →ₗ[Rv F₀ v] (Fin (b - a) → kv F₀ v) :=
    { toFun := fun w i ↦ rvResidue F₀ v (canonPairCoord F₀ v m a b hab w i)
      map_add' := fun w₁ w₂ ↦ funext fun i ↦
        (congrArg (rvResidue F₀ v) (Subtype.ext (by
          change unifF F₀ v * (w₁.1 _ + w₂.1 _) = unifF F₀ v * w₁.1 _ + unifF F₀ v * w₂.1 _
          ring))).trans (map_add _ _ _)
      map_smul' := fun r w ↦ funext fun i ↦
        (congrArg (rvResidue F₀ v) (Subtype.ext (by
          change unifF F₀ v * ((r : F₀) * w.1 _) = (r : F₀) * (unifF F₀ v * w.1 _)
          ring))).trans (map_mul _ _ _) }
  let fwdRv : EdgeQuot F₀ v (canonPair F₀ v m a b hab) →ₗ[Rv F₀ v] (Fin (b - a) → kv F₀ v) :=
    Submodule.liftQ _ evalCoord fun w hw ↦ by
      rw [LinearMap.mem_ker]; funext i
      rw [Submodule.mem_comap, Submodule.coe_subtype] at hw
      have hwa := ((mem_canonLat_iff F₀ v m a w.1).mp hw).2.2 (a + 1 + i.1) (by omega)
      rw [Pi.zero_apply]
      change rvResidue F₀ v (canonPairCoord F₀ v m a b hab w i) = 0
      rw [rvResidue_eq_zero_iff_le]
      change v.valuation F₀ (unifF F₀ v * w.1 (a + 1 + i.1)) ≤ _
      rw [map_mul, val_unifF F₀ v]
      exact (mul_le_mul' le_rfl hwa).trans_eq (mul_one _)
  { toFun := fwdRv
    invFun := fun c ↦ Submodule.Quotient.mk (canonPairInvVec F₀ v m a b hab c)
    map_add' := map_add fwdRv
    map_smul' := fun c x ↦ by
      obtain ⟨r, rfl⟩ := rvResidue_surjective F₀ v c
      rw [edgeQuot_smul_rv, map_smul]; rfl
    left_inv := fun x ↦ by
      induction x using Submodule.Quotient.induction_on with
      | H w =>
        set c := fwdRv (Submodule.Quotient.mk w)
        rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero,
          Submodule.mem_comap, Submodule.coe_subtype]
        change (canonPairInvVec F₀ v m a b hab c - w).1 ∈ (canonLat F₀ v m a).1
        rw [mem_canonLat_iff]
        have hwb := (mem_canonLat_iff F₀ v m b w.1).mp w.2
        refine ⟨?_, fun k h1 h2 ↦ ?_, fun k hk ↦ ?_⟩
        · change v.valuation F₀ ((canonPairInvVec F₀ v m a b hab c).1 0 - w.1 0) ≤ WithZero.exp m
          rw [canonPairInvVec_apply, dite_eq_right (by omega), zero_sub, Valuation.map_neg]
          exact hwb.1
        · change v.valuation F₀ ((canonPairInvVec F₀ v m a b hab c).1 k - w.1 k) ≤
            WithZero.exp (1 : ℤ)
          rw [canonPairInvVec_apply, dite_eq_right (by omega), zero_sub, Valuation.map_neg]
          exact hwb.2.1 k h1 (h2.trans hab)
        · change v.valuation F₀ ((canonPairInvVec F₀ v m a b hab c).1 k - w.1 k) ≤ 1
          by_cases hkb : k ≤ b
          · let idx : Fin (b - a) := ⟨k - (a + 1), by omega⟩
            have hidx : a + 1 + idx.1 = k := by dsimp [idx]; omega
            let r_ch : Rv F₀ v := (rvResidue_surjective F₀ v (c idx)).choose
            let r_w : Rv F₀ v := canonPairCoord F₀ v m a b hab w idx
            have hres : rvResidue F₀ v (r_ch - r_w) = 0 := by
              rw [map_sub, (rvResidue_surjective F₀ v (c idx)).choose_spec]
              exact sub_self _
            have hle := (rvResidue_eq_zero_iff_le F₀ v (r_ch - r_w)).mp hres
            have hval : (canonPairInvVec F₀ v m a b hab c).1 k - w.1 k =
                (unifF F₀ v)⁻¹ * ((r_ch - r_w : Rv F₀ v) : F₀) := by
              rw [canonPairInvVec_apply, dite_eq_left ⟨hk, hkb⟩]
              change (unifF F₀ v)⁻¹ * (r_ch : F₀) - w.1 k =
                (unifF F₀ v)⁻¹ * ((r_ch : F₀) - unifF F₀ v * w.1 (a + 1 + idx.1))
              rw [hidx]; field_simp [unifF_ne_zero F₀ v]
            rw [hval, map_mul, map_inv₀, val_unifF F₀ v, ← WithZero.exp_neg, neg_neg]
            calc WithZero.exp (1 : ℤ) * v.valuation F₀ ((r_ch - r_w : Rv F₀ v) : F₀)
                ≤ WithZero.exp (1 : ℤ) * WithZero.exp (-1 : ℤ) := mul_le_mul' le_rfl hle
              _ = 1 := by rw [← WithZero.exp_add, add_neg_cancel]; rfl
          · rw [canonPairInvVec_apply, dite_eq_right (by omega), zero_sub, Valuation.map_neg]
            exact hwb.2.2 k (by omega)
    right_inv := fun c ↦ funext fun i ↦ by
      change rvResidue F₀ v (canonPairCoord F₀ v m a b hab (canonPairInvVec F₀ v m a b hab c) i) =
        c i
      have heq : canonPairCoord F₀ v m a b hab (canonPairInvVec F₀ v m a b hab c) i =
          (rvResidue_surjective F₀ v (c i)).choose := by
        apply Subtype.ext
        change unifF F₀ v * (canonPairInvVec F₀ v m a b hab c).1 (a + 1 + i.1) = _
        rw [canonPairInvVec_apply, dite_eq_left ⟨by omega, by have := i.isLt; omega⟩,
          show (⟨a + 1 + i.1 - (a + 1), _⟩ : Fin (b - a)) = i from Fin.ext (by dsimp; omega),
          ← mul_assoc, mul_inv_cancel₀ (unifF_ne_zero F₀ v), one_mul]
      rw [heq, (rvResidue_surjective F₀ v (c i)).choose_spec] }

lemma canonPairEquiv_mk (m : ℤ) (a b : ℕ) (hab : a ≤ b)
    (w : ((canonPair F₀ v m a b hab).1 1).1) (i : Fin (b - a)) :
    canonPairEquiv F₀ v m a b hab (Submodule.Quotient.mk w) i =
      rvResidue F₀ v ⟨unifF F₀ v * w.1 (a + 1 + i.1), by
        rw [mem_rv_iff, map_mul, val_unifF F₀ v]
        have hw := ((mem_canonLat_iff F₀ v m b w.1).mp w.2).2.1 (a + 1 + i.1) (by omega)
          (by have := i.isLt; omega)
        exact (mul_le_mul' le_rfl hw).trans_eq
          (by rw [← WithZero.exp_add, neg_add_cancel]; rfl)⟩ := by rfl

/-- Standard basis vector `unifF⁻¹ • e_{a + 1 + j}` in `canonLat F₀ v m b`. -/
@[expose] def canonPairBasisVec (m : ℤ) (a b : ℕ) (hab : a ≤ b) (j : Fin (b - a)) :
    ((canonPair F₀ v m a b hab).1 1).1 :=
  ⟨Finsupp.single (a + 1 + j.1) (unifF F₀ v)⁻¹, by
    rw [canonPair_one, mem_canonLat_iff]
    refine ⟨by rw [Finsupp.single_eq_of_ne (by omega)]; simp, fun k _ _ ↦ ?_, fun k hk ↦ ?_⟩
    · by_cases hk' : k = a + 1 + j.1
      · subst hk'; rw [Finsupp.single_eq_same, map_inv₀, val_unifF F₀ v, ← WithZero.exp_neg,
          neg_neg]
      · rw [Finsupp.single_eq_of_ne hk']; simp
    · rw [Finsupp.single_eq_of_ne (by have := j.isLt; omega)]; simp⟩

lemma canonPairEquiv_basisVec (m : ℤ) (a b : ℕ) (hab : a ≤ b) (j : Fin (b - a)) :
    canonPairEquiv F₀ v m a b hab (Submodule.Quotient.mk (canonPairBasisVec F₀ v m a b hab j)) =
      Pi.single j (1 : kv F₀ v) := by
  funext i
  rw [canonPairEquiv_mk]
  by_cases hij : i = j
  · subst hij; rw [Pi.single_eq_same]
    refine (congrArg (rvResidue F₀ v) (Subtype.ext ?_)).trans (map_one _)
    change unifF F₀ v * Finsupp.single (a + 1 + i.1) (unifF F₀ v)⁻¹ (a + 1 + i.1) = 1
    rw [Finsupp.single_eq_same, mul_inv_cancel₀ (unifF_ne_zero F₀ v)]
  · rw [Pi.single_eq_of_ne hij]
    refine (congrArg (rvResidue F₀ v) (Subtype.ext ?_)).trans (map_zero _)
    change unifF F₀ v * Finsupp.single (a + 1 + j.1) (unifF F₀ v)⁻¹ (a + 1 + i.1) = 0
    rw [Finsupp.single_eq_of_ne (by intro h; apply hij; ext; omega), mul_zero]

/-- Matrix determinant formula for `edgeDet` on `canonPair F₀ v m a b hab`
(`\label{prop:gqk2-tpr-edge-det-conj}`). -/
lemma edgeDet_canonPair_eq_matrix_det (m : ℤ) (a b : ℕ) (hab : a ≤ b)
    (g : TauCeti.StableGeneralLinearGroup F₀)
    (hfix : actEdge F₀ v g (canonPair F₀ v m a b hab) = canonPair F₀ v m a b hab)
    (B : Matrix (Fin (b - a)) (Fin (b - a)) (kv F₀ v))
    (hB : ∀ i j : Fin (b - a),
      canonPairEquiv F₀ v m a b hab
        (edgeAut F₀ v (canonPair F₀ v m a b hab) g hfix
          (Submodule.Quotient.mk (canonPairBasisVec F₀ v m a b hab j))) i = B i j) :
    ((edgeDet F₀ v (canonPair F₀ v m a b hab) g hfix : (kv F₀ v)ˣ) : kv F₀ v) = B.det := by
  let e := canonPairEquiv F₀ v m a b hab
  have hlin : (((e.symm.trans (edgeAut F₀ v (canonPair F₀ v m a b hab) g hfix)).trans e :
      (Fin (b - a) → kv F₀ v) ≃ₗ[kv F₀ v] (Fin (b - a) → kv F₀ v)) :
      (Fin (b - a) → kv F₀ v) →ₗ[kv F₀ v] (Fin (b - a) → kv F₀ v)) = Matrix.toLin' B := by
    refine LinearMap.ext fun x ↦ ?_
    rw [show x = ∑ j : Fin (b - a), x j • Pi.single j (1 : kv F₀ v) by
      funext i; simp [Finset.sum_apply, Pi.single_apply]]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, map_smul]; congr 1
    funext i
    have hsymm : e.symm (Pi.single j (1 : kv F₀ v)) =
        Submodule.Quotient.mk (canonPairBasisVec F₀ v m a b hab j) := by
      apply e.injective; rw [e.apply_symm_apply]
      exact (canonPairEquiv_basisVec F₀ v m a b hab j).symm
    change e (edgeAut F₀ v (canonPair F₀ v m a b hab) g hfix (e.symm (Pi.single j 1))) i =
      Matrix.toLin' B (Pi.single j 1) i
    rw [hsymm, hB i j]
    simp [Matrix.toLin'_apply, Matrix.mulVec_single]
  calc ((edgeDet F₀ v (canonPair F₀ v m a b hab) g hfix : (kv F₀ v)ˣ) : kv F₀ v)
      = ((LinearEquiv.det ((e.symm.trans
          (edgeAut F₀ v (canonPair F₀ v m a b hab) g hfix)).trans e) : (kv F₀ v)ˣ) : kv F₀ v) := by
        rw [LinearEquiv.det_conj]; rfl
    _ = LinearMap.det (Matrix.toLin' B) := by rw [LinearEquiv.coe_det, hlin]
    _ = B.det := LinearMap.det_toLin' B

end EdgeDeterminant

/-! ### 2. Staircase Edge Classes, Conjugation Invariance, and Shapiro Generation -/

section EdgeClasses

attribute [local instance] SimpGSet.instAct

variable {F₀ : Type} [Field F₀] [NumberField F₀] {v : HeightOneSpectrum (𝓞 F₀)}

/-- Staircase class `[g, e] ∈ localSplitQuot P` for a stabilizer element `g ∈ E(P.D)` of an edge `e`
(`\label{def:gqk2-tpr-edge-class}`). -/
def edgeClass (P : LocalSplitPair F₀ v)
    (g : TauCeti.StableGeneralLinearGroup.elementarySubgroup P.D)
    (e : BuildingSimplex F₀ v 1) (hfix : actEdge F₀ v (P.elemDToGL g) e = e) :
    localSplitQuot P :=
  let K := buildingComplex F₀ v P.elemDToGL
  let e' : K.X 1 := e
  localSplitStaircase P ⟨Finsupp.single (g, e') 1, by
    rw [LinearMap.mem_ker, vD1_single]
    have hinv : g⁻¹ • e' = e' := by
      have h1 : g • e' = e' := (actEdge_elemDToGL F₀ v P g e).symm.trans hfix
      exact inv_smul_eq_iff.mpr h1.symm
    rw [hinv, sub_self]⟩

lemma edgeClass_one (P : LocalSplitPair F₀ v) (e : BuildingSimplex F₀ v 1) :
    edgeClass P 1 e (by rw [map_one, actEdge_one]) = 0 := by
  let K := buildingComplex F₀ v P.elemDToGL
  let e' : K.X 1 := e
  have h := localSplitStaircase_vD2 P
    (Finsupp.single (((1 : TauCeti.StableGeneralLinearGroup.elementarySubgroup P.D), 1), e') 1)
  have hv : vD2 (Finsupp.single
      (((1 : TauCeti.StableGeneralLinearGroup.elementarySubgroup P.D), 1), e') (1 : ℤ)) =
      Finsupp.single (1, e') 1 := by
    rw [vD2_single, inv_one, one_smul, one_mul]; abel
  exact (congrArg (localSplitStaircase P) (Subtype.ext hv.symm)).trans h

lemma edgeClass_mul (P : LocalSplitPair F₀ v)
    {g₁ g₂ : TauCeti.StableGeneralLinearGroup.elementarySubgroup P.D}
    (e : BuildingSimplex F₀ v 1)
    (h₁ : actEdge F₀ v (P.elemDToGL g₁) e = e) (h₂ : actEdge F₀ v (P.elemDToGL g₂) e = e) :
    edgeClass P (g₁ * g₂) e (by rw [map_mul, actEdge_mul, h₂, h₁]) =
      edgeClass P g₁ e h₁ + edgeClass P g₂ e h₂ := by
  let K := buildingComplex F₀ v P.elemDToGL
  let e' : K.X 1 := e
  have h := localSplitStaircase_vD2 P (Finsupp.single ((g₁, g₂), e') 1)
  have hinv₁ : g₁⁻¹ • e' = e' :=
    inv_smul_eq_iff.mpr ((actEdge_elemDToGL F₀ v P g₁ e).symm.trans h₁).symm
  have hv : vD2 (Finsupp.single ((g₁, g₂), e') (1 : ℤ)) =
      Finsupp.single (g₂, e') 1 - Finsupp.single (g₁ * g₂, e') 1 + Finsupp.single (g₁, e') 1 := by
    rw [vD2_single, hinv₁]
  have h0 : edgeClass P g₂ e h₂ - edgeClass P (g₁ * g₂) e (by rw [map_mul, actEdge_mul, h₂, h₁]) +
      edgeClass P g₁ e h₁ = 0 := by
    dsimp only [edgeClass]
    rw [← map_sub, ← map_add]
    exact (congrArg (localSplitStaircase P) (Subtype.ext hv.symm)).trans h
  exact eq_of_sub_eq_zero (by
    have hneg := congrArg Neg.neg h0; simp only [neg_zero] at hneg; rw [← hneg]; abel)

lemma edgeClass_inv (P : LocalSplitPair F₀ v)
    {g : TauCeti.StableGeneralLinearGroup.elementarySubgroup P.D}
    (e : BuildingSimplex F₀ v 1) (hfix : actEdge F₀ v (P.elemDToGL g) e = e) :
    edgeClass P g⁻¹ e (by rw [map_inv]; exact actEdge_inv_of_fix F₀ v hfix) =
      -edgeClass P g e hfix := by
  have hinv_fix : actEdge F₀ v (P.elemDToGL g⁻¹) e = e := by
    rw [map_inv]; exact actEdge_inv_of_fix F₀ v hfix
  have h := edgeClass_mul P e hfix hinv_fix
  have h1 : edgeClass P (g * g⁻¹) e (by rw [mul_inv_cancel, map_one, actEdge_one]) = 0 := by
    simp only [mul_inv_cancel, edgeClass_one]
  exact eq_neg_of_add_eq_zero_right (h.symm.trans h1)

lemma edgeClass_commutator (P : LocalSplitPair F₀ v)
    {g₁ g₂ : TauCeti.StableGeneralLinearGroup.elementarySubgroup P.D}
    (e : BuildingSimplex F₀ v 1)
    (h₁ : actEdge F₀ v (P.elemDToGL g₁) e = e) (h₂ : actEdge F₀ v (P.elemDToGL g₂) e = e) :
    edgeClass P ⁅g₁, g₂⁆ e (by
        rw [commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv,
          actEdge_mul, actEdge_mul, actEdge_mul,
          actEdge_inv_of_fix F₀ v h₂, actEdge_inv_of_fix F₀ v h₁, h₂, h₁]) = 0 := by
  have h₁' : actEdge F₀ v (P.elemDToGL g₁⁻¹) e = e := by
    rw [map_inv]; exact actEdge_inv_of_fix F₀ v h₁
  have h₂' : actEdge F₀ v (P.elemDToGL g₂⁻¹) e = e := by
    rw [map_inv]; exact actEdge_inv_of_fix F₀ v h₂
  have h12 : actEdge F₀ v (P.elemDToGL (g₁ * g₂)) e = e := by rw [map_mul, actEdge_mul, h₂, h₁]
  have h121 : actEdge F₀ v (P.elemDToGL (g₁ * g₂ * g₁⁻¹)) e = e := by
    rw [map_mul, actEdge_mul, h₁', h12]
  simp only [commutatorElement_def]
  rw [edgeClass_mul P e h121 h₂', edgeClass_mul P e h12 h₁', edgeClass_mul P e h₁ h₂,
    edgeClass_inv P e h₁, edgeClass_inv P e h₂]; abel

/-- Conjugation invariance of `edgeClass` (`\label{prop:gqk2-tpr-edge-class-props}`). -/
lemma edgeClass_conj (P : LocalSplitPair F₀ v)
    (γ g : TauCeti.StableGeneralLinearGroup.elementarySubgroup P.D)
    (e : BuildingSimplex F₀ v 1) (hfix : actEdge F₀ v (P.elemDToGL g) e = e) :
    edgeClass P (γ * g * γ⁻¹) (actEdge F₀ v (P.elemDToGL γ) e) (by
        rw [map_mul, map_mul, map_inv]
        exact actEdge_conj_of_fix F₀ v (P.elemDToGL γ) hfix) =
      edgeClass P g e hfix := by
  let K := buildingComplex F₀ v P.elemDToGL
  let e₀ : K.X 1 := e
  let e' : K.X 1 := actEdge F₀ v (P.elemDToGL γ) e
  have he' : γ • e₀ = e' := (actEdge_elemDToGL F₀ v P γ e).symm
  have hge : g • e₀ = e₀ := (actEdge_elemDToGL F₀ v P g e).symm.trans hfix
  have hginv : g⁻¹ • e₀ = e₀ := inv_smul_eq_iff.mpr hge.symm
  have hconj_inv : (γ * g * γ⁻¹)⁻¹ • e' = e' := by
    rw [← he', _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, mul_smul, mul_smul,
      inv_smul_smul, hginv]
  have h1 := localSplitStaircase_vD2 P
    (Finsupp.single ((γ * g * γ⁻¹, γ), e') 1 - Finsupp.single ((γ, g), e') 1)
  have hv : vD2 (Finsupp.single ((γ * g * γ⁻¹, γ), e') (1 : ℤ) -
        Finsupp.single ((γ, g), e') 1) =
      Finsupp.single (γ * g * γ⁻¹, e') 1 - Finsupp.single (g, e₀) 1 := by
    rw [map_sub, vD2_single, vD2_single, hconj_inv,
      show γ⁻¹ • e' = e₀ by rw [← he', inv_smul_smul],
      show γ * g * γ⁻¹ * γ = γ * g by group]
    abel
  have h0 : edgeClass P (γ * g * γ⁻¹) e' (by
      rw [map_mul, map_mul, map_inv]
      exact actEdge_conj_of_fix F₀ v (P.elemDToGL γ) hfix) - edgeClass P g e hfix = 0 := by
    dsimp only [edgeClass]
    rw [← map_sub]
    exact (congrArg (localSplitStaircase P) (Subtype.ext hv.symm)).trans h1
  exact sub_eq_zero.mp h0

/-- Degenerate-edge vanishing (`e.1 0 = e.1 1`) (`\label{prop:gqk2-tpr-edge-class-props}`). -/
lemma edgeClass_degenerate (P : LocalSplitPair F₀ v)
    (g : TauCeti.StableGeneralLinearGroup.elementarySubgroup P.D)
    (e : BuildingSimplex F₀ v 1) (hfix : actEdge F₀ v (P.elemDToGL g) e = e)
    (hdeg : e.1 0 = e.1 1) :
    edgeClass P g e hfix = 0 := by
  let K := buildingComplex F₀ v P.elemDToGL
  let e' : K.X 1 := e
  have hface0 : hFace K 0 (Finsupp.single (g, e') (1 : ℤ)) = 0 := by
    rw [hFace_single, Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul]
    have hf : K.face 0 0 e' = K.face 0 1 e' := by
      apply Subtype.ext; apply OrderHom.ext; funext i; fin_cases i
      change e.1 1 = e.1 0; exact hdeg.symm
    rw [hf, add_neg_cancel]
  exact localSplitStaircase_eq_zero_of_hFace_zero P _ hface0

/-- Triangle relation on a `2`-simplex stabilized by `g`
(`\label{prop:gqk2-tpr-edge-class-props}`). -/
lemma edgeClass_triangle (P : LocalSplitPair F₀ v)
    (g : TauCeti.StableGeneralLinearGroup.elementarySubgroup P.D)
    (σ : BuildingSimplex F₀ v 2)
    (hσ : ∀ i : Fin 3, P.elemDToGL g • σ.1 i = σ.1 i) :
    have hf0 : actEdge F₀ v (P.elemDToGL g) (buildingFace F₀ v 1 0 σ) = buildingFace F₀ v 1 0 σ :=
      Subtype.ext (OrderHom.ext _ _ (funext fun j ↦ (actEdge_apply F₀ v _ _ j).trans (hσ _)))
    have hf1 : actEdge F₀ v (P.elemDToGL g) (buildingFace F₀ v 1 1 σ) = buildingFace F₀ v 1 1 σ :=
      Subtype.ext (OrderHom.ext _ _ (funext fun j ↦ (actEdge_apply F₀ v _ _ j).trans (hσ _)))
    have hf2 : actEdge F₀ v (P.elemDToGL g) (buildingFace F₀ v 1 2 σ) = buildingFace F₀ v 1 2 σ :=
      Subtype.ext (OrderHom.ext _ _ (funext fun j ↦ (actEdge_apply F₀ v _ _ j).trans (hσ _)))
    edgeClass P g (buildingFace F₀ v 1 1 σ) hf1 =
      edgeClass P g (buildingFace F₀ v 1 0 σ) hf0 +
        edgeClass P g (buildingFace F₀ v 1 2 σ) hf2 := by
  intro hf0 hf1 hf2
  let K := buildingComplex F₀ v P.elemDToGL
  let σ' : K.X 2 := σ
  have hfixσ : g • σ' = σ' := Subtype.ext (OrderHom.ext _ _ (funext fun i ↦ hσ i))
  have hw : vD1 (Finsupp.single (g, σ') (1 : ℤ)) = 0 := by
    rw [vD1_single, inv_smul_eq_iff.mpr hfixσ.symm, sub_self]
  have h := localSplitStaircase_hFace P (Finsupp.single (g, σ') 1) hw
  have hface1 : hFace K 1 (Finsupp.single (g, σ') (1 : ℤ)) =
      Finsupp.single (g, (buildingFace F₀ v 1 0 σ : K.X 1)) 1 -
        Finsupp.single (g, (buildingFace F₀ v 1 1 σ : K.X 1)) 1 +
        Finsupp.single (g, (buildingFace F₀ v 1 2 σ : K.X 1)) 1 := by
    rw [hFace_single, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_smul, neg_one_smul,
      show (-1 : ℤ) ^ 2 = 1 by decide]
    abel
  have h0 : edgeClass P g (buildingFace F₀ v 1 0 σ) hf0 -
      edgeClass P g (buildingFace F₀ v 1 1 σ) hf1 +
      edgeClass P g (buildingFace F₀ v 1 2 σ) hf2 = 0 := by
    dsimp only [edgeClass]
    rw [← map_sub, ← map_add]
    exact (congrArg (localSplitStaircase P) (Subtype.ext hface1.symm)).trans h
  exact eq_of_sub_eq_zero (by
    have hneg := congrArg Neg.neg h0; simp only [neg_zero] at hneg; rw [← hneg]; abel)

/-- Functoriality of `edgeClass` along nested local split pairs `P₁ ≤ P₂`. -/
lemma edgeClass_natural {P₁ P₂ : LocalSplitPair F₀ v} (hC : P₁.C ≤ P₂.C) (hD : P₁.D ≤ P₂.D)
    (g : TauCeti.StableGeneralLinearGroup.elementarySubgroup P₁.D)
    (e : BuildingSimplex F₀ v 1) (hfix : actEdge F₀ v (P₁.elemDToGL g) e = e) :
    localSplitQuotMap hC hD (edgeClass P₁ g e hfix) =
      edgeClass P₂ (elemDIncl hD g) e (by rw [elemDToGL_elemDIncl]; exact hfix) := by
  let K₁ := buildingComplex F₀ v P₁.elemDToGL
  let e' : K₁.X 1 := e
  have hnat := localSplitStaircase_natural hC hD ⟨Finsupp.single (g, e') 1, by
    rw [LinearMap.mem_ker, vD1_single]
    have hinv : g⁻¹ • e' = e' :=
      inv_smul_eq_iff.mpr ((actEdge_elemDToGL F₀ v P₁ g e).symm.trans hfix).symm
    rw [hinv, sub_self]⟩
  dsimp only [edgeClass]
  refine hnat.trans (congrArg (localSplitStaircase P₂) (Subtype.ext ?_))
  simp [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]; rfl

private lemma hom_ker_sum_single {G X Q α : Type} [Group G] [MulAction G X] [AddCommGroup Q]
    (φ : ↥(LinearMap.ker (vD1 (G := G) (X := X))) →+ Q) (H : AddSubgroup Q)
    (S : Finset α) (f : α → G × X) (c : α → ℤ)
    (hfix : ∀ q ∈ S, (f q).1⁻¹ • (f q).2 = (f q).2)
    (hmem : ∀ q (hq : q ∈ S),
      φ ⟨Finsupp.single (f q) 1, LinearMap.mem_ker.mpr (by
        rw [vD1_single, hfix q hq, sub_self])⟩ ∈ H)
    (hker : vD1 (∑ q ∈ S, Finsupp.single (f q) (c q)) = 0) :
    φ ⟨∑ q ∈ S, Finsupp.single (f q) (c q), LinearMap.mem_ker.mpr hker⟩ ∈ H := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h0 : (⟨∑ q ∈ ∅, Finsupp.single (f q) (c q), LinearMap.mem_ker.mpr hker⟩ :
        ↥(LinearMap.ker (vD1 (G := G) (X := X)))) = 0 := Subtype.ext (by simp)
    rw [h0, map_zero]; exact H.zero_mem
  | @insert q₀ S' hq₀ ih =>
    have hfix₀ : (f q₀).1⁻¹ • (f q₀).2 = (f q₀).2 := hfix q₀ (Finset.mem_insert_self _ _)
    have hfix' : ∀ q ∈ S', (f q).1⁻¹ • (f q).2 = (f q).2 :=
      fun q hq ↦ hfix q (Finset.mem_insert_of_mem hq)
    have hker₀ : vD1 (Finsupp.single (f q₀) (1 : ℤ)) = 0 := by rw [vD1_single, hfix₀, sub_self]
    have hker' : vD1 (∑ q ∈ S', Finsupp.single (f q) (c q)) = 0 := by
      rw [map_sum]; exact Finset.sum_eq_zero fun q hq ↦ by rw [vD1_single, hfix' q hq, sub_self]
    have hsplit : (⟨∑ q ∈ insert q₀ S', Finsupp.single (f q) (c q), LinearMap.mem_ker.mpr hker⟩ :
          ↥(LinearMap.ker (vD1 (G := G) (X := X)))) =
        c q₀ • ⟨Finsupp.single (f q₀) 1, LinearMap.mem_ker.mpr hker₀⟩ +
          ⟨∑ q ∈ S', Finsupp.single (f q) (c q), LinearMap.mem_ker.mpr hker'⟩ := by
      apply Subtype.ext
      change ∑ q ∈ insert q₀ S', Finsupp.single (f q) (c q) =
        c q₀ • Finsupp.single (f q₀) (1 : ℤ) + ∑ q ∈ S', Finsupp.single (f q) (c q)
      rw [Finset.sum_insert hq₀, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsplit, map_add, map_zsmul]
    exact H.add_mem (H.zsmul_mem (hmem q₀ (Finset.mem_insert_self _ _)) _)
      (ih hfix' (fun q hq ↦ hmem q (Finset.mem_insert_of_mem hq)) hker')

private lemma canonSimplex_simplexType_eq (e : BuildingSimplex F₀ v 1) :
    canonSimplex F₀ v (simplexType F₀ v e) =
      canonEdge F₀ v (latVal F₀ v (e.1 0))
        (latVal F₀ v (e.1 1) - latVal F₀ v (e.1 0)).toNat := by
  rw [canonEdge_eq_canonSimplex]
  refine congrArg (canonSimplex F₀ v) (OrderHom.ext _ _ (funext fun i ↦ ?_))
  fin_cases i
  · rfl
  · have hle : latVal F₀ v (e.1 0) ≤ latVal F₀ v (e.1 1) :=
      latVal_mono F₀ v (e.1.monotone (Fin.zero_le 1))
    change latVal F₀ v (e.1 1) =
      latVal F₀ v (e.1 0) + ((latVal F₀ v (e.1 1) - latVal F₀ v (e.1 0)).toNat : ℤ)
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr hle)]; omega

/-- Every element of `localSplitQuot P` lies in the additive subgroup generated by `canonEdge`
classes (`\label{prop:gqk2-tpr-edge-class-props}`). -/
lemma mem_closure_canonEdgeClass (P : LocalSplitPair F₀ v) (q : localSplitQuot P) :
    q ∈ AddSubgroup.closure
      {x : localSplitQuot P | ∃ (m : ℤ) (d : ℕ)
        (g : TauCeti.StableGeneralLinearGroup.elementarySubgroup P.D)
        (hfix : actEdge F₀ v (P.elemDToGL g) (canonEdge F₀ v m d) = canonEdge F₀ v m d),
        x = edgeClass P g (canonEdge F₀ v m d) hfix} := by
  classical
  let G := TauCeti.StableGeneralLinearGroup.elementarySubgroup P.D
  let K := buildingComplex F₀ v P.elemDToGL
  obtain ⟨a, rfl⟩ := localSplitStaircase_surjective P q
  let rep : K.X 1 → K.X 1 := fun e ↦ canonSimplex F₀ v (simplexType F₀ v e)
  have hrep_inv : ∀ (g : G) (e : K.X 1), rep (g • e) = rep e := fun g e ↦ by
    dsimp only [rep]; congr 1; ext i
    exact latVal_smul_of_det_eq_one F₀ v (P.elemDToGL_det g) (e.1 i)
  have hex_sec : ∀ e : K.X 1, ∃ g : G, g • rep e = e := fun e ↦ by
    obtain ⟨g, hg⟩ := exists_elemD_smul_canonSimplex P e
    exact ⟨g⁻¹, inv_smul_eq_iff.mpr hg.symm⟩
  choose sec hsec using hex_sec
  let hS : G → K.X 1 → G := fun g e ↦ (sec (g⁻¹ • e))⁻¹ * g⁻¹ * sec e
  have hhS_fix : ∀ (g : G) (e : K.X 1), (hS g e)⁻¹ • rep e = rep e := fun g e ↦ by
    have hinv : (hS g e)⁻¹ = (sec e)⁻¹ * g * sec (g⁻¹ • e) := by dsimp only [hS]; group
    rw [hinv, mul_smul, mul_smul,
      show sec (g⁻¹ • e) • rep e = g⁻¹ • e by rw [← hrep_inv g⁻¹ e, hsec],
      smul_inv_smul, inv_smul_eq_iff, hsec e]
  obtain ⟨w, hw⟩ := shapiro_q1_reduce rep sec hsec a.1 (LinearMap.mem_ker.mp a.2)
  let redA : G × K.X 1 →₀ ℤ :=
    Finsupp.lsum ℤ (fun gx : G × K.X 1 ↦ Finsupp.lsingle (R := ℤ) ((hS gx.1 gx.2)⁻¹, rep gx.2)) a.1
  have hw' : a.1 - redA = vD2 w := hw.symm
  have hred_eq : redA = ∑ p ∈ a.1.support, Finsupp.single ((hS p.1 p.2)⁻¹, rep p.2) (a.1 p) := by
    dsimp only [redA]
    conv_lhs => rw [← Finsupp.sum_single a.1, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finsupp.lsum_single, Finsupp.lsingle_apply]
  have hred_ker : vD1 redA = 0 := by
    have h1 : redA = a.1 - vD2 w := by rw [← hw']; abel
    rw [h1, map_sub, LinearMap.mem_ker.mp a.2, vD1_vD2, sub_self]
  have hred_ker' : vD1 (∑ p ∈ a.1.support, Finsupp.single ((hS p.1 p.2)⁻¹, rep p.2) (a.1 p)) = 0 :=
    hred_eq ▸ hred_ker
  have hst_eq : localSplitStaircase P a =
      localSplitStaircase P ⟨∑ p ∈ a.1.support, Finsupp.single ((hS p.1 p.2)⁻¹, rep p.2) (a.1 p),
        LinearMap.mem_ker.mpr hred_ker'⟩ := by
    refine sub_eq_zero.mp ?_
    rw [← map_sub]
    have hdiff : a - ⟨∑ p ∈ a.1.support, Finsupp.single ((hS p.1 p.2)⁻¹, rep p.2) (a.1 p),
          LinearMap.mem_ker.mpr hred_ker'⟩ =
        ⟨vD2 w, LinearMap.mem_ker.mpr (vD1_vD2 w)⟩ := by
      apply Subtype.ext
      change a.1 - ∑ p ∈ a.1.support, Finsupp.single ((hS p.1 p.2)⁻¹, rep p.2) (a.1 p) = vD2 w
      rw [← hred_eq]; exact hw'
    exact (congrArg (localSplitStaircase P) hdiff).trans (localSplitStaircase_vD2 P w)
  rw [hst_eq]
  refine hom_ker_sum_single (localSplitStaircase P) _ a.1.support
    (fun p ↦ ((hS p.1 p.2)⁻¹, rep p.2)) (fun p ↦ a.1 p)
    (fun p _ ↦ inv_smul_eq_iff.mpr (hhS_fix p.1 p.2).symm) (fun p _ ↦ ?_) hred_ker'
  let m := latVal F₀ v (p.2.1 0)
  let d := (latVal F₀ v (p.2.1 1) - m).toNat
  have hrep_eq : rep p.2 = canonEdge F₀ v m d := canonSimplex_simplexType_eq p.2
  have hfix : actEdge F₀ v (P.elemDToGL (hS p.1 p.2)⁻¹) (canonEdge F₀ v m d) =
      canonEdge F₀ v m d := by
    rw [← hrep_eq, actEdge_elemDToGL]; exact hhS_fix p.1 p.2
  refine AddSubgroup.subset_closure ⟨m, d, (hS p.1 p.2)⁻¹, hfix, ?_⟩
  exact congrArg (localSplitStaircase P) (Subtype.ext
    (congrArg (fun x : K.X 1 ↦ Finsupp.single ((hS p.1 p.2)⁻¹, x) (1 : ℤ)) hrep_eq))

end EdgeClasses

/-! ### 3. Parahoric Congruence Vanishing and `edgeDet = 1` Kill -/

section ParahoricKill

attribute [local instance] SimpGSet.instAct

variable {F₀ : Type} [Field F₀] [NumberField F₀] {v : HeightOneSpectrum (𝓞 F₀)}

/-- Elementary generator `x_{ij}(t)` in `E(P.C)`. -/
@[expose] def elemCGen (P : LocalSplitPair F₀ v) {i j : ℕ} (hij : i ≠ j) (t : P.C) :
    TauCeti.StableGeneralLinearGroup.elementarySubgroup P.C :=
  toStableElem P.C (PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hij t)

lemma elemCGen_inv (P : LocalSplitPair F₀ v) {i j : ℕ} (hij : i ≠ j) (t : P.C) :
    (elemCGen P hij t)⁻¹ = elemCGen P hij (-t) := by
  dsimp only [elemCGen]; rw [← map_inv, PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen_inv]

lemma elemCGen_of_lt (P : LocalSplitPair F₀ v) {i j M : ℕ} (hi : i < M) (hj : j < M)
    (hij : i ≠ j) (t : P.C) :
    (elemCGen P hij t).1 = TauCeti.StableGeneralLinearGroup.of P.C M
      (TauCeti.transvectionUnit (show (⟨i, hi⟩ : Fin M) ≠ ⟨j, hj⟩ from Fin.ne_of_val_ne hij) t) :=
  PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL_gen_of_lt hi hj hij t

lemma stableGLToAut_elemCGen (P : LocalSplitPair F₀ v) {i j : ℕ} (hij : i ≠ j) (t : P.C)
    (w : ℕ →₀ F₀) (k : ℕ) :
    stableGLToAut F₀ (P.elemDToGL (elemCDMap P (elemCGen P hij t))) w k =
      if k = i then w i + (t : F₀) * w j else w k := by
  let M := max i j + 1
  have hi : i < M := by omega
  have hj : j < M := by omega
  have h1 : P.elemDToGL (elemCDMap P (elemCGen P hij t)) =
      TauCeti.StableGeneralLinearGroup.of F₀ M
        (TauCeti.transvectionUnit (show (⟨i, hi⟩ : Fin M) ≠ ⟨j, hj⟩ from Fin.ne_of_val_ne hij)
          (t : F₀)) := by
    rw [elemDToGL_elemCDMap, elemCGen_of_lt P hi hj hij t,
      PaperLib.Algebra.KTheory.StableGeneralLinearGroup.map_of]
    congr 1; apply Units.ext; apply Matrix.ext; intro a b
    change P.C.subtype ((TauCeti.transvectionUnit _ t).1 a b) =
      (TauCeti.transvectionUnit _ (t : F₀)).1 a b
    simp only [TauCeti.coe_transvectionUnit_eq_one_add_single, Matrix.add_apply, Matrix.one_apply,
      Matrix.single_apply, map_add]
    split_ifs <;> simp
  rw [h1, stableGLToAut_transvectionUnit]

lemma elemC_fixes_canonLat_of_congruence (P : LocalSplitPair F₀ v) (d : ℕ)
    (h : TauCeti.StableGeneralLinearGroup.elementarySubgroup P.C)
    (hcong : PaperLib.Algebra.KTheory.StableGeneralLinearGroup.map P.piC h.1 = 1) :
    P.elemDToGL (elemCDMap P h) • canonLat F₀ v 0 d = canonLat F₀ v 0 d := by
  have hstep : ∀ g : TauCeti.StableGeneralLinearGroup.elementarySubgroup P.C,
      PaperLib.Algebra.KTheory.StableGeneralLinearGroup.map P.piC g.1 = 1 →
      ∀ w ∈ (canonLat F₀ v 0 d).1,
        stableGLToAut F₀ (P.elemDToGL (elemCDMap P g)) w ∈ (canonLat F₀ v 0 d).1 := by
    intro g hg w hw
    obtain ⟨n, u, hu⟩ := TauCeti.StableGeneralLinearGroup.exists_of g.1
    have hu_res : Units.map (P.piC.mapMatrix (m := Fin n)).toMonoidHom u = 1 := by
      have hmap : TauCeti.StableGeneralLinearGroup.of (kv F₀ v) n
          (Units.map (P.piC.mapMatrix (m := Fin n)).toMonoidHom u) =
          TauCeti.StableGeneralLinearGroup.of (kv F₀ v) n 1 := by
        rw [← PaperLib.Algebra.KTheory.StableGeneralLinearGroup.map_of, hu, hg, map_one]
      exact TauCeti.StableGeneralLinearGroup.of_injective n hmap
    have hdiff : ∀ a b : Fin n,
        v.valuation F₀ ((u.1 a b : F₀) - ((1 : Matrix (Fin n) (Fin n) P.C) a b : F₀)) ≤
          WithZero.exp (-1 : ℤ) := fun a b ↦ by
      have h0 : P.piC (u.1 a b - (1 : Matrix (Fin n) (Fin n) P.C) a b) = 0 := by
        rw [map_sub]
        have he := congrArg (fun M : GL (Fin n) (kv F₀ v) ↦ M.1 a b) hu_res
        change P.piC (u.1 a b) = (1 : Matrix (Fin n) (Fin n) (kv F₀ v)) a b at he
        have h1 : P.piC ((1 : Matrix (Fin n) (Fin n) P.C) a b) =
            (1 : Matrix (Fin n) (Fin n) (kv F₀ v)) a b := by
          simp only [Matrix.one_apply]; split_ifs <;> simp
        rw [he, h1, sub_self]
      have hrv0 : rvResidue F₀ v ⟨_, ((P.mem_C_iff _).mp
          (u.1 a b - (1 : Matrix (Fin n) (Fin n) P.C) a b).2).2⟩ = 0 :=
        (rvResidue_eq_zero_iff F₀ v _).mpr ((P.piC_eq_zero_iff _).mp h0)
      exact (rvResidue_eq_zero_iff_le F₀ v _).mp hrv0
    have hgl : P.elemDToGL (elemCDMap P g) =
        TauCeti.StableGeneralLinearGroup.of F₀ n
          (Units.map (P.C.subtype.mapMatrix (m := Fin n)).toMonoidHom u) := by
      rw [elemDToGL_elemCDMap, ← hu, PaperLib.Algebra.KTheory.StableGeneralLinearGroup.map_of]
    have hw_bd : ∀ j : ℕ, v.valuation F₀ (w j) ≤ WithZero.exp (1 : ℤ) := fun j ↦ by
      have hwc := (mem_canonLat_iff F₀ v 0 d w).mp hw
      by_cases hj0 : j = 0
      · subst hj0; exact hwc.1.trans (WithZero.exp_le_exp.mpr (by omega))
      · by_cases hjd : j ≤ d
        · exact hwc.2.1 j (by omega) hjd
        · exact (hwc.2.2 j (by omega)).trans (WithZero.exp_le_exp.mpr (by omega))
    have hcoord_diff : ∀ k : ℕ,
        v.valuation F₀ (stableGLToAut F₀ (P.elemDToGL (elemCDMap P g)) w k - w k) ≤ 1 := fun k ↦ by
      rw [hgl]
      by_cases hk : k < n
      · rw [stableGLToAut_of_apply_lt F₀ n _ w hk]
        have hsub : (∑ j : Fin n, (u.1 ⟨k, hk⟩ j : F₀) * w j.1) - w k =
            ∑ j : Fin n, ((u.1 ⟨k, hk⟩ j : F₀) -
              ((1 : Matrix (Fin n) (Fin n) P.C) ⟨k, hk⟩ j : F₀)) * w j.1 := by
          have hw1 : w k = ∑ j : Fin n,
              ((1 : Matrix (Fin n) (Fin n) P.C) ⟨k, hk⟩ j : F₀) * w j.1 := by
            rw [Finset.sum_eq_single ⟨k, hk⟩]
            · simp
            · intro j _ hj; simp [Matrix.one_apply_ne (Ne.symm hj)]
            · intro h'; exact False.elim (h' (Finset.mem_univ _))
          conv_lhs => rw [hw1]
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        change v.valuation F₀ ((∑ j : Fin n, (u.1 ⟨k, hk⟩ j : F₀) * w j.1) - w k) ≤ 1
        rw [hsub]
        refine Valuation.map_sum_le (v.valuation F₀) fun j _ ↦ ?_
        rw [map_mul]
        calc _ ≤ WithZero.exp (-1 : ℤ) * WithZero.exp (1 : ℤ) :=
              mul_le_mul' (hdiff ⟨k, hk⟩ j) (hw_bd j.1)
          _ = 1 := by rw [← WithZero.exp_add, neg_add_cancel]; rfl
      · rw [stableGLToAut_of_apply_ge F₀ n _ w (not_lt.mp hk), sub_self, map_zero]; exact zero_le
    rw [mem_canonLat_iff] at hw ⊢
    have hcomb : ∀ k (B : WithZero (Multiplicative ℤ)), (1 : WithZero (Multiplicative ℤ)) ≤ B →
        v.valuation F₀ (w k) ≤ B →
        v.valuation F₀ (stableGLToAut F₀ (P.elemDToGL (elemCDMap P g)) w k) ≤ B :=
      fun k B h1B hwk ↦ by
        rw [show stableGLToAut F₀ (P.elemDToGL (elemCDMap P g)) w k =
          (stableGLToAut F₀ (P.elemDToGL (elemCDMap P g)) w k - w k) + w k by ring]
        exact (Valuation.map_add _ _ _).trans (max_le ((hcoord_diff k).trans h1B) hwk)
    exact ⟨hcomb 0 1 le_rfl hw.1,
      fun i h1 h2 ↦ hcomb i (WithZero.exp 1) (WithZero.exp_le_exp.mpr (by omega)) (hw.2.1 i h1 h2),
      fun i hi ↦ hcomb i 1 le_rfl (hw.2.2 i hi)⟩
  apply Subtype.ext; rw [smul_rvLattice_val]; ext w; rw [mem_mapLat_iff]
  constructor
  · intro hw; have h1 := hstep h hcong _ hw
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one] at h1; exact h1
  · intro hw
    have hinv : PaperLib.Algebra.KTheory.StableGeneralLinearGroup.map P.piC h⁻¹.1 = 1 := by
      rw [Subgroup.coe_inv, map_inv, hcong, inv_one]
    have h1 := hstep h⁻¹ hinv w hw
    simpa only [map_inv] using h1

lemma elemCGen_fixes_canonLat (P : LocalSplitPair F₀ v) (d : ℕ)
    {i j : ℕ} (hij : i ≠ j) (t : P.C)
    (hok : (1 ≤ i ∧ i ≤ d) ∨ (j = 0 ∨ d < j) ∨ P.piC t = 0) :
    P.elemDToGL (elemCDMap P (elemCGen P hij t)) • canonLat F₀ v 0 d = canonLat F₀ v 0 d := by
  have hstep : ∀ s : P.C, ((1 ≤ i ∧ i ≤ d) ∨ (j = 0 ∨ d < j) ∨ P.piC s = 0) →
      ∀ w ∈ (canonLat F₀ v 0 d).1,
        stableGLToAut F₀ (P.elemDToGL (elemCDMap P (elemCGen P hij s))) w ∈
          (canonLat F₀ v 0 d).1 := by
    intro s hs w hw
    rw [mem_canonLat_iff] at hw ⊢
    have hterm : v.valuation F₀ ((s : F₀) * w j) ≤
        if 1 ≤ i ∧ i ≤ d then WithZero.exp (1 : ℤ) else 1 := by
      rw [map_mul]
      have hs1 : v.valuation F₀ (s : F₀) ≤ 1 := (mem_rv_iff F₀ v).mp ((P.mem_C_iff _).mp s.2).2
      have hwj : v.valuation F₀ (w j) ≤ WithZero.exp (1 : ℤ) := by
        by_cases hj0 : j = 0
        · subst hj0; exact hw.1.trans (WithZero.exp_le_exp.mpr (by omega))
        · by_cases hjd : j ≤ d
          · exact hw.2.1 j (by omega) hjd
          · exact (hw.2.2 j (by omega)).trans (WithZero.exp_le_exp.mpr (by omega))
      rcases hs with hi | hj | hs0
      · rw [ite_eq_left hi]; exact (mul_le_mul' hs1 hwj).trans_eq (one_mul _)
      · have hwj1 : v.valuation F₀ (w j) ≤ 1 := by
          rcases hj with rfl | hjd
          · exact hw.1
          · exact hw.2.2 j hjd
        have h1 : v.valuation F₀ (s : F₀) * v.valuation F₀ (w j) ≤ 1 :=
          (mul_le_mul' hs1 hwj1).trans_eq (one_mul _)
        split_ifs
        · exact h1.trans (WithZero.exp_le_exp.mpr (by omega))
        · exact h1
      · have hrv0 : rvResidue F₀ v ⟨(s : F₀), ((P.mem_C_iff _).mp s.2).2⟩ = 0 :=
          (rvResidue_eq_zero_iff F₀ v _).mpr ((P.piC_eq_zero_iff s).mp hs0)
        have hs_le : v.valuation F₀ (s : F₀) ≤ WithZero.exp (-1 : ℤ) :=
          (rvResidue_eq_zero_iff_le F₀ v _).mp hrv0
        have h1 : v.valuation F₀ (s : F₀) * v.valuation F₀ (w j) ≤ 1 :=
          (mul_le_mul' hs_le hwj).trans_eq (by rw [← WithZero.exp_add, neg_add_cancel]; rfl)
        split_ifs
        · exact h1.trans (WithZero.exp_le_exp.mpr (by omega))
        · exact h1
    refine ⟨?_, fun k h1 h2 ↦ ?_, fun k hk ↦ ?_⟩
    · rw [stableGLToAut_elemCGen]; split_ifs with h0
      · subst h0; rw [ite_eq_right (by omega)] at hterm
        exact (Valuation.map_add _ _ _).trans (max_le hw.1 hterm)
      · exact hw.1
    · rw [stableGLToAut_elemCGen]; split_ifs with hk'
      · subst k; rw [ite_eq_left ⟨h1, h2⟩] at hterm
        exact (Valuation.map_add _ _ _).trans (max_le (hw.2.1 i h1 h2) hterm)
      · exact hw.2.1 k h1 h2
    · rw [stableGLToAut_elemCGen]; split_ifs with hk'
      · subst k; rw [ite_eq_right (by omega)] at hterm
        exact (Valuation.map_add _ _ _).trans (max_le (hw.2.2 i hk) hterm)
      · exact hw.2.2 k hk
  apply Subtype.ext; rw [smul_rvLattice_val]; ext w; rw [mem_mapLat_iff]
  have hinv_eq : (elemCGen P hij t)⁻¹ = elemCGen P hij (-t) := by
    dsimp only [elemCGen]; rw [← map_inv, PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen_inv]
  constructor
  · intro hw; have h1 := hstep t hok _ hw
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one] at h1; exact h1
  · intro hw
    have hok' : (1 ≤ i ∧ i ≤ d) ∨ (j = 0 ∨ d < j) ∨ P.piC (-t) = 0 :=
      hok.imp id (fun h' ↦ h'.imp id (fun ht ↦ by rw [map_neg, ht, neg_zero]))
    have h1 := hstep (-t) hok' w hw
    rwa [← hinv_eq, map_inv, map_inv] at h1

private lemma conj_elemCGen_fixes_canonLat (P : LocalSplitPair F₀ v) (d : ℕ)
    (x : TauCeti.StableGeneralLinearGroup.elementarySubgroup P.C)
    {i k : ℕ} (hik : i ≠ k) (hdk : d < k)
    (hx_fix : ∀ w : ℕ →₀ F₀, stableGLToAut F₀ (P.elemDToGL (elemCDMap P x)) w k = w k ∧
      stableGLToAut F₀ (P.elemDToGL (elemCDMap P x⁻¹)) w k = w k) :
    P.elemDToGL (elemCDMap P (x * elemCGen P hik 1 * x⁻¹)) • canonLat F₀ v 0 d =
      canonLat F₀ v 0 d := by
  have hx_std : ∀ z ∈ stdLat F₀ v,
      stableGLToAut F₀ (P.elemDToGL (elemCDMap P x)) z ∈ stdLat F₀ v := fun z hz ↦ by
    obtain ⟨n, u, hu⟩ := TauCeti.StableGeneralLinearGroup.exists_of x.1
    have hgl : P.elemDToGL (elemCDMap P x) = TauCeti.StableGeneralLinearGroup.of F₀ n
        (Units.map (P.C.subtype.mapMatrix (m := Fin n)).toMonoidHom u) := by
      rw [elemDToGL_elemCDMap, ← hu, PaperLib.Algebra.KTheory.StableGeneralLinearGroup.map_of]
    have hle : mapLat F₀ v (P.elemDToGL (elemCDMap P x)) (stdLat F₀ v) ≤ stdLat F₀ v := by
      rw [hgl, mapLat_of_stdLat_le_iff]; intro a b; exact ((P.mem_C_iff _).mp (u.1 a b).2).2
    exact hle (mapLat_apply_mem _ hz)
  have hstep : ∀ s : P.C, ∀ w ∈ (canonLat F₀ v 0 d).1,
      stableGLToAut F₀ (P.elemDToGL (elemCDMap P (x * elemCGen P hik s * x⁻¹))) w ∈
        (canonLat F₀ v 0 d).1 := fun s w hw ↦ by
    have hact : stableGLToAut F₀ (P.elemDToGL (elemCDMap P (x * elemCGen P hik s * x⁻¹))) w =
        w + ((s : F₀) * w k) •
          stableGLToAut F₀ (P.elemDToGL (elemCDMap P x)) (Finsupp.single i 1) := by
      have hmid : stableGLToAut F₀ (P.elemDToGL (elemCDMap P (elemCGen P hik s)))
          (stableGLToAut F₀ (P.elemDToGL (elemCDMap P x⁻¹)) w) =
          stableGLToAut F₀ (P.elemDToGL (elemCDMap P x⁻¹)) w +
            ((s : F₀) * w k) • Finsupp.single i 1 := by
        ext l; rw [stableGLToAut_elemCGen, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
          (hx_fix w).2]
        split_ifs with hli
        · subst hli; rw [Finsupp.single_eq_same, mul_one]
        · rw [Finsupp.single_eq_of_ne hli, mul_zero, add_zero]
      rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul]
      change stableGLToAut F₀ (P.elemDToGL (elemCDMap P x))
        (stableGLToAut F₀ (P.elemDToGL (elemCDMap P (elemCGen P hik s)))
          (stableGLToAut F₀ (P.elemDToGL (elemCDMap P x⁻¹)) w)) = _
      rw [hmid, map_add, map_smul]
      congr 1
      rw [map_inv, map_inv, map_inv]; exact (stableGLToAut F₀ _).apply_symm_apply w
    rw [hact]; refine (canonLat F₀ v 0 d).1.add_mem hw ((canonLat F₀ v 0 d).1.smul_mem
      ⟨(s : F₀) * w k, mul_mem ((P.mem_C_iff _).mp s.2).2
        ((mem_rv_iff F₀ v).mpr (((mem_canonLat_iff F₀ v 0 d w).mp hw).2.2 k hdk))⟩ ?_)
    have hmem_std : stableGLToAut F₀ (P.elemDToGL (elemCDMap P x)) (Finsupp.single i 1) ∈
        stdLat F₀ v := hx_std _ ((mem_stdLat_iff _).mpr fun l ↦ by
          by_cases hli : l = i
          · subst hli; rw [Finsupp.single_eq_same]; exact one_mem _
          · rw [Finsupp.single_eq_of_ne hli]; exact zero_mem _)
    rw [mem_stdLat_iff] at hmem_std; rw [mem_canonLat_iff]
    exact ⟨(mem_rv_iff F₀ v).mp (hmem_std 0),
      fun l _ _ ↦ ((mem_rv_iff F₀ v).mp (hmem_std l)).trans (WithZero.exp_le_exp.mpr (by omega)),
      fun l _ ↦ (mem_rv_iff F₀ v).mp (hmem_std l)⟩
  apply Subtype.ext; rw [smul_rvLattice_val]; ext w; rw [mem_mapLat_iff]
  have hinv_eq : (x * elemCGen P hik 1 * x⁻¹)⁻¹ = x * elemCGen P hik (-1) * x⁻¹ := by
    have h1 : (elemCGen P hik 1)⁻¹ = elemCGen P hik (-1) := by
      dsimp only [elemCGen]; rw [← map_inv, PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen_inv]
    rw [_root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, h1, mul_assoc]
  constructor
  · intro hw; have h1 := hstep 1 _ hw
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one] at h1; exact h1
  · intro hw; have h1 := hstep (-1) w hw
    rwa [← hinv_eq, map_inv, map_inv] at h1

private lemma steinitzBack_fixes_canonEdge (P : LocalSplitPair F₀ v) (m : ℤ) {d N : ℕ}
    (hN : 4 ≤ N) (hd : d < N) (a : TauCeti.StableGeneralLinearGroup.elementarySubgroup P.C)
    (ha : P.elemDToGL (elemCDMap P a) • canonLat F₀ v 0 d = canonLat F₀ v 0 d) :
    actEdge F₀ v (P.elemDToGL
      ((((MulAut.conj (steinitzConj P m N hN)⁻¹).toMonoidHom.comp (elemCDMap P)).comp
        (avoidElem P.C N)) a)) (canonEdge F₀ v m d) = canonEdge F₀ v m d := by
  apply Subtype.ext; apply OrderHom.ext; funext i; fin_cases i
  · change P.elemDToGL ((steinitzConj P m N hN)⁻¹ * elemCDMap P (avoidElem P.C N a) *
        ((steinitzConj P m N hN)⁻¹)⁻¹) • canonLat F₀ v m 0 = canonLat F₀ v m 0
    rw [inv_inv]; exact steinitzConj_backward_canonLat_zero P m hN a
  · change P.elemDToGL ((steinitzConj P m N hN)⁻¹ * elemCDMap P (avoidElem P.C N a) *
        ((steinitzConj P m N hN)⁻¹)⁻¹) • canonLat F₀ v m d = canonLat F₀ v m d
    rw [inv_inv]; exact steinitzConj_backward_canonLat P m hN hd a ha

private lemma congruence_gen_conj_zero (P : LocalSplitPair F₀ v) (m : ℤ) {d N : ℕ}
    (hN : 4 ≤ N) (hd : d < N) (x : PaperLib.Algebra.KTheory.SteinbergGroup P.C)
    {i j : ℕ} (hij : i ≠ j) (t : P.C) (ht : P.piC t = 0) :
    let φ := ((MulAut.conj (steinitzConj P m N hN)⁻¹).toMonoidHom.comp (elemCDMap P)).comp
      (avoidElem P.C N)
    ∃ (hfx : actEdge F₀ v (P.elemDToGL
        (φ (toStableElem P.C (x * PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hij t * x⁻¹))))
        (canonEdge F₀ v m d) = canonEdge F₀ v m d),
      edgeClass P (φ (toStableElem P.C (x * PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hij
        t * x⁻¹)))
        (canonEdge F₀ v m d) hfx = 0 := by
  intro φ
  let xe := toStableElem P.C x
  obtain ⟨n, u, hu⟩ := TauCeti.StableGeneralLinearGroup.exists_of xe.1
  let k : ℕ := max (max i j + 1) (max (d + 1) n)
  have hik : i ≠ k := by omega
  have hkj : k ≠ j := by omega
  have hcomm_gen : PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hij t =
      ⁅PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hik (1 : P.C),
        PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hkj t⁆ := by
    rw [PaperLib.Algebra.KTheory.IndexedSteinbergGroup.commutatorElement_gen hik hkj hij 1 t,
      one_mul]
  let a₁ := xe * elemCGen P hik 1 * xe⁻¹
  let a₂ := xe * elemCGen P hkj t * xe⁻¹
  have ha_eq : toStableElem P.C (x * PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hij t *
    x⁻¹) =
      ⁅a₁, a₂⁆ := by
    rw [hcomm_gen, map_mul, map_mul, map_inv, map_commutatorElement]
    change xe * (elemCGen P hik 1 * elemCGen P hkj t * (elemCGen P hik 1)⁻¹ *
      (elemCGen P hkj t)⁻¹) * xe⁻¹ = _
    simp only [commutatorElement_def, a₁, a₂]; group
  have hx_fix : ∀ w : ℕ →₀ F₀,
      stableGLToAut F₀ (P.elemDToGL (elemCDMap P xe)) w k = w k ∧
      stableGLToAut F₀ (P.elemDToGL (elemCDMap P xe⁻¹)) w k = w k := fun w ↦ by
    have hgl : P.elemDToGL (elemCDMap P xe) = TauCeti.StableGeneralLinearGroup.of F₀ n
        (Units.map (P.C.subtype.mapMatrix (m := Fin n)).toMonoidHom u) := by
      rw [elemDToGL_elemCDMap, ← hu, PaperLib.Algebra.KTheory.StableGeneralLinearGroup.map_of]
    have hgli : P.elemDToGL (elemCDMap P xe⁻¹) = TauCeti.StableGeneralLinearGroup.of F₀ n
        (Units.map (P.C.subtype.mapMatrix (m := Fin n)).toMonoidHom u⁻¹) := by
      rw [map_inv, map_inv, hgl, ← map_inv, ← map_inv]
    exact ⟨by rw [hgl, stableGLToAut_of_apply_ge F₀ n _ w (by omega)],
      by rw [hgli, stableGLToAut_of_apply_ge F₀ n _ w (by omega)]⟩
  have ha₂_cong : PaperLib.Algebra.KTheory.StableGeneralLinearGroup.map P.piC a₂.1 = 1 := by
    have ht0 :
        PaperLib.Algebra.KTheory.StableGeneralLinearGroup.map P.piC (elemCGen P hkj t).1 = 1 := by
      change PaperLib.Algebra.KTheory.StableGeneralLinearGroup.map P.piC
        (PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL P.C
          (PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hkj t)) = 1
      rw [← PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL_map,
        PaperLib.Algebra.KTheory.SteinbergGroup.map_gen, ht,
        PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen_zero, map_one]
    simp only [a₂, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, ht0, mul_one,
      mul_inv_cancel]
  have hφ₁ := steinitzBack_fixes_canonEdge P m hN hd a₁
    (conj_elemCGen_fixes_canonLat P d xe hik (by omega) hx_fix)
  have hφ₂ := steinitzBack_fixes_canonEdge P m hN hd a₂
    (elemC_fixes_canonLat_of_congruence P d a₂ ha₂_cong)
  have hφ_eq : φ (toStableElem P.C (x * PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hij t *
    x⁻¹)) =
      ⁅φ a₁, φ a₂⁆ := by rw [ha_eq, map_commutatorElement]
  have hcomm_fix : actEdge F₀ v (P.elemDToGL ⁅φ a₁, φ a₂⁆) (canonEdge F₀ v m d) =
      canonEdge F₀ v m d := by
    rw [commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv,
      actEdge_mul, actEdge_mul, actEdge_mul,
      actEdge_inv_of_fix F₀ v hφ₂, actEdge_inv_of_fix F₀ v hφ₁, hφ₂, hφ₁]
  refine ⟨hφ_eq.symm ▸ hcomm_fix, ?_⟩
  exact (show ∀ g' (hg' : g' = ⁅φ a₁, φ a₂⁆)
    (hf' : actEdge F₀ v (P.elemDToGL g') (canonEdge F₀ v m d) = canonEdge F₀ v m d),
    edgeClass P g' (canonEdge F₀ v m d) hf' = 0 from by
      rintro g' rfl hf'; exact edgeClass_commutator P (canonEdge F₀ v m d) hφ₁ hφ₂) _ hφ_eq _

/-- **Parahoric Congruence Kernel Vanishing**: every `h ∈ E(P.C)` reducing to `1` modulo `P.piC`
has trivial staircase edge class on `canonEdge m d` (`d < N`, `4 ≤ N`)
(`\label{thm:gqk2-tpr-congruence}`). -/
lemma congruence_edgeClass_zero (P : LocalSplitPair F₀ v) (m : ℤ) {d N : ℕ}
    (hN : 4 ≤ N) (hd : d < N) (h : TauCeti.StableGeneralLinearGroup.elementarySubgroup P.C)
    (hcong : PaperLib.Algebra.KTheory.StableGeneralLinearGroup.map P.piC h.1 = 1) :
    let φ : TauCeti.StableGeneralLinearGroup.elementarySubgroup P.C →*
        TauCeti.StableGeneralLinearGroup.elementarySubgroup P.D :=
      ((MulAut.conj (steinitzConj P m N hN)⁻¹).toMonoidHom.comp (elemCDMap P)).comp
        (avoidElem P.C N)
    have hfix : actEdge F₀ v (P.elemDToGL (φ h)) (canonEdge F₀ v m d) = canonEdge F₀ v m d := by
      apply Subtype.ext; apply OrderHom.ext; funext i; fin_cases i
      · change P.elemDToGL ((steinitzConj P m N hN)⁻¹ * elemCDMap P (avoidElem P.C N h) *
            ((steinitzConj P m N hN)⁻¹)⁻¹) • canonLat F₀ v m 0 = canonLat F₀ v m 0
        rw [inv_inv]; exact steinitzConj_backward_canonLat_zero P m hN h
      · change P.elemDToGL ((steinitzConj P m N hN)⁻¹ * elemCDMap P (avoidElem P.C N h) *
            ((steinitzConj P m N hN)⁻¹)⁻¹) • canonLat F₀ v m d = canonLat F₀ v m d
        rw [inv_inv]
        exact steinitzConj_backward_canonLat P m hN hd h
          (elemC_fixes_canonLat_of_congruence P d h hcong)
    edgeClass P (φ h) (canonEdge F₀ v m d) hfix = 0 := by
  intro φ hfix
  obtain ⟨s, hs⟩ := (isStemExtension_toStableElem P.C).surjective h
  have hs_ker : s ∈ (PaperLib.Algebra.KTheory.SteinbergGroup.map P.piC).ker := by
    rw [MonoidHom.mem_ker]
    have hgl : PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL (kv F₀ v)
      (PaperLib.Algebra.KTheory.SteinbergGroup.map P.piC s) =
        1 := by
      have h1 : PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL P.C s = h.1 := congrArg
        Subtype.val hs
      rw [PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL_map, h1, hcong]
    have _ : Subsingleton (PaperLib.Algebra.KTheory.AlgebraicK2 (kv F₀ v)) :=
      subsingleton_algebraicK2_finiteField (kv F₀ v)
    exact congrArg Subtype.val
      (Subsingleton.elim (⟨PaperLib.Algebra.KTheory.SteinbergGroup.map P.piC s, hgl⟩ :
        PaperLib.Algebra.KTheory.AlgebraicK2 (kv F₀ v)) 1)
  rw [ker_steinbergMap_surjective P.piC P.piC_surjective] at hs_ker
  let Kst : Subgroup (PaperLib.Algebra.KTheory.SteinbergGroup P.C) :=
    { carrier := {x | ∃ (hfx : actEdge F₀ v (P.elemDToGL (φ (toStableElem P.C x)))
          (canonEdge F₀ v m d) = canonEdge F₀ v m d),
        edgeClass P (φ (toStableElem P.C x)) (canonEdge F₀ v m d) hfx = 0}
      one_mem' := ⟨by rw [map_one, map_one, map_one, actEdge_one], by
        simp only [map_one, edgeClass_one]⟩
      mul_mem' := fun {a b} ⟨ha, h0a⟩ ⟨hb, h0b⟩ ↦
        ⟨by rw [map_mul, map_mul, map_mul, actEdge_mul, hb, ha], by
          simp only [map_mul]
          rw [edgeClass_mul P (canonEdge F₀ v m d) ha hb, h0a, h0b, add_zero]⟩
      inv_mem' := fun {a} ⟨ha, h0a⟩ ↦
        ⟨by rw [map_inv, map_inv, map_inv]; exact actEdge_inv_of_fix F₀ v ha, by
          simp only [map_inv]
          rw [edgeClass_inv P (canonEdge F₀ v m d) ha, h0a, neg_zero]⟩ }
  have hle : Subgroup.normalClosure {x : PaperLib.Algebra.KTheory.SteinbergGroup P.C |
        ∃ (i j : ℕ) (hij : i ≠ j) (t : P.C), P.piC t = 0 ∧
          x = PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hij t} ≤ Kst := by
    rw [Subgroup.normalClosure, Subgroup.closure_le]
    rintro y ⟨_, ⟨_, rfl⟩, _, ⟨⟨i, j, hij, t, ht, rfl⟩, rfl⟩, hconj⟩
    rcases isConj_iff.mp hconj with ⟨c, rfl⟩
    exact congruence_gen_conj_zero P m hN hd c hij t ht
  obtain ⟨_, h0⟩ := hle hs_ker
  simpa only [hs] using h0

omit [NumberField F₀] in
private lemma embAvoid_apply (N : ℕ) (z : ℕ →₀ F₀) (k : ℕ) :
    (Finsupp.lmapDomain F₀ F₀ (avoidIdx N) z) k =
      if k = N then 0 else z (if k < N then k else k - 1) := by
  rw [Finsupp.lmapDomain_apply]
  by_cases hk : k = N
  · subst k; rw [ite_eq_left rfl]
    refine Finsupp.mapDomain_of_notMem_range z N ?_
    rintro ⟨l, hl⟩; exact avoidIdx_ne N l hl
  · rw [ite_eq_right hk]
    have hk_eq : avoidIdx N (if k < N then k else k - 1) = k := avoidIdx_of_unavoid N k hk
    conv_lhs => rw [← hk_eq]
    exact Finsupp.mapDomain_apply_of_injective (avoidIdx_injective N) z _

omit [NumberField F₀] in
private lemma stableGLToAut_avoidGL_embAvoid (N : ℕ)
    (x : TauCeti.StableGeneralLinearGroup F₀) (w : ℕ →₀ F₀) :
    stableGLToAut F₀ (avoidGL F₀ N x) (Finsupp.lmapDomain F₀ F₀ (avoidIdx N) w) =
      Finsupp.lmapDomain F₀ F₀ (avoidIdx N) (stableGLToAut F₀ x w) := by
  obtain ⟨n, u, rfl⟩ := TauCeti.StableGeneralLinearGroup.exists_of x
  let M := max N n
  let uM : GL (Fin M) F₀ := TauCeti.stabilizeGL F₀ (le_max_right N n) u
  have hx : TauCeti.StableGeneralLinearGroup.of F₀ n u =
      TauCeti.StableGeneralLinearGroup.of F₀ M uM :=
    (TauCeti.StableGeneralLinearGroup.of_stabilizeGL (le_max_right N n) u).symm
  rw [hx]; ext k
  by_cases hkN : k = N
  · subst k
    rw [stableGLToAut_avoidGL_self, embAvoid_apply, embAvoid_apply, ite_eq_left rfl,
      ite_eq_left rfl]
  · rw [stableGLToAut_avoidGL_apply_ne F₀ N M (le_max_left N n) uM _ hkN]
    conv_rhs => rw [embAvoid_apply, ite_eq_right hkN]
    by_cases hkM : k < M + 1
    · have hkM' : (if k < N then k else k - 1) < M := by split_ifs <;> omega
      rw [dite_eq_left hkM, stableGLToAut_of_apply_lt F₀ M uM w hkM']
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_apply_of_injective (avoidIdx_injective N)]
    · have hkM' : M ≤ (if k < N then k else k - 1) := by split_ifs <;> omega
      rw [dite_eq_right hkM, embAvoid_apply, ite_eq_right hkN,
        stableGLToAut_of_apply_ge F₀ M uM w hkM']

private lemma embAvoid_mem_swapLat_iff (m : ℤ) {d N : ℕ} (hd : d < N) (w : ℕ →₀ F₀) :
    Finsupp.lmapDomain F₀ F₀ (avoidIdx N) w ∈ swapLat F₀ v m d N ↔
      w ∈ (canonLat F₀ v 0 d).1 := by
  rw [mem_canonLat_iff]
  constructor
  · rintro ⟨_, hmid, hhi⟩
    refine ⟨?_, fun i h1 h2 ↦ ?_, fun i hi ↦ ?_⟩
    · have h0 := hhi 0 (by omega) (Or.inl rfl)
      rw [embAvoid_apply, ite_eq_right (by omega), ite_eq_left (by omega)] at h0; exact h0
    · have hi' := hmid i h1 h2
      rw [embAvoid_apply, ite_eq_right (by omega), ite_eq_left (by omega)] at hi'; exact hi'
    · have h1 := hhi (avoidIdx N i) (avoidIdx_ne N i) (Or.inr (avoidIdx_gt_of_gt N d i hi))
      rw [Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_apply_of_injective (avoidIdx_injective N)] at h1
      exact h1
  · rintro ⟨h0, hmid, hhi⟩
    refine ⟨by rw [embAvoid_apply, ite_eq_left rfl, map_zero]; exact zero_le,
      fun i h1 h2 ↦ by
        rw [embAvoid_apply, ite_eq_right (by omega), ite_eq_left (by omega)]; exact hmid i h1 h2,
      fun i hN' hd' ↦ by
        rw [embAvoid_apply, ite_eq_right hN']
        rcases hd' with rfl | hid
        · rw [ite_eq_left (by omega)]; exact h0
        · exact hhi _ (by split_ifs <;> omega)⟩

private def steinitzEdgeEquiv (m : ℤ) {d N : ℕ} (hN : 4 ≤ N) (hd : d < N)
    (eT : BuildingSimplex F₀ v 1)
    (heT0 : (eT.1 0).1 = swapLat F₀ v m 0 N) (heT1 : (eT.1 1).1 = swapLat F₀ v m d N) :
    EdgeQuot F₀ v (canonEdge F₀ v 0 d) ≃ₗ[kv F₀ v] EdgeQuot F₀ v eT :=
  let fwdRv : ((canonEdge F₀ v 0 d).1 1).1 →ₗ[Rv F₀ v] (eT.1 1).1 :=
    { toFun := fun w ↦ ⟨Finsupp.lmapDomain F₀ F₀ (avoidIdx N) w.1, by
        rw [heT1, embAvoid_mem_swapLat_iff m hd]; exact w.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun r _ ↦ Subtype.ext (by
        change Finsupp.lmapDomain F₀ F₀ (avoidIdx N) ((r : F₀) • _) =
          (r : F₀) • Finsupp.lmapDomain F₀ F₀ (avoidIdx N) _
        exact map_smul _ _ _) }
  let bwdRv : (eT.1 1).1 →ₗ[Rv F₀ v] ((canonEdge F₀ v 0 d).1 1).1 :=
    { toFun := fun z ↦ ⟨Finsupp.comapDomain (avoidIdx N) z.1 (avoidIdx_injective N).injOn, by
        have hz : z.1 ∈ swapLat F₀ v m d N := heT1 ▸ z.2
        rw [canonPair_one, mem_canonLat_iff]
        refine ⟨?_, fun i h1 h2 ↦ ?_, fun i hi ↦ ?_⟩
        · rw [Finsupp.comapDomain_apply, avoidIdx_lt N (by omega)]
          exact hz.2.2 0 (by omega) (Or.inl rfl)
        · rw [Finsupp.comapDomain_apply, avoidIdx_lt N (by omega)]; exact hz.2.1 i h1 h2
        · rw [Finsupp.comapDomain_apply]
          exact hz.2.2 (avoidIdx N i) (avoidIdx_ne N i) (Or.inr (avoidIdx_gt_of_gt N d i hi))⟩
      map_add' := fun _ _ ↦ Subtype.ext (Finsupp.ext fun _ ↦ by
        simp [Finsupp.comapDomain_apply])
      map_smul' := fun _ _ ↦ Subtype.ext (Finsupp.ext fun _ ↦ by
        simp [Finsupp.comapDomain_apply]) }
  let fwdQ : EdgeQuot F₀ v (canonEdge F₀ v 0 d) →ₗ[Rv F₀ v] EdgeQuot F₀ v eT :=
    Submodule.mapQ _ _ fwdRv fun w hw ↦ by
      simp only [Submodule.mem_comap, Submodule.coe_subtype] at hw ⊢
      change Finsupp.lmapDomain F₀ F₀ (avoidIdx N) w.1 ∈ (eT.1 0).1
      rw [heT0, embAvoid_mem_swapLat_iff m (by omega)]; exact hw
  let bwdQ : EdgeQuot F₀ v eT →ₗ[Rv F₀ v] EdgeQuot F₀ v (canonEdge F₀ v 0 d) :=
    Submodule.mapQ _ _ bwdRv fun z hz ↦ by
      simp only [Submodule.mem_comap, Submodule.coe_subtype] at hz ⊢
      have hz0 : z.1 ∈ swapLat F₀ v m 0 N := heT0 ▸ hz
      change Finsupp.comapDomain (avoidIdx N) z.1 (avoidIdx_injective N).injOn ∈
        (canonLat F₀ v 0 0).1
      rw [mem_canonLat_iff]
      refine ⟨?_, fun _ h1 h0 ↦ by omega, fun i hi ↦ ?_⟩
      · rw [Finsupp.comapDomain_apply, avoidIdx_lt N (by omega)]
        exact hz0.2.2 0 (by omega) (Or.inl rfl)
      · rw [Finsupp.comapDomain_apply]
        exact hz0.2.2 (avoidIdx N i) (avoidIdx_ne N i)
          (Or.inr (avoidIdx_gt_of_gt N 0 i hi))
  { toFun := fwdQ
    invFun := bwdQ
    map_add' := map_add fwdQ
    map_smul' := fun c x ↦ by
      obtain ⟨r, rfl⟩ := rvResidue_surjective F₀ v c
      rw [RingHom.id_apply, edgeQuot_smul_rv, edgeQuot_smul_rv, map_smul]
    left_inv := fun x ↦ by
      induction x using Submodule.Quotient.induction_on with
      | H w =>
        change Submodule.Quotient.mk (bwdRv (fwdRv w)) = Submodule.Quotient.mk w
        congr 1; apply Subtype.ext; ext l
        change (Finsupp.lmapDomain F₀ F₀ (avoidIdx N) w.1) (avoidIdx N l) = w.1 l
        rw [Finsupp.lmapDomain_apply,
          Finsupp.mapDomain_apply_of_injective (avoidIdx_injective N)]
    right_inv := fun x ↦ by
      induction x using Submodule.Quotient.induction_on with
      | H z =>
        rw [← sub_eq_zero]
        change Submodule.Quotient.mk (fwdRv (bwdRv z)) - Submodule.Quotient.mk z = 0
        rw [← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
          Submodule.coe_subtype, heT0]
        have hz : z.1 ∈ swapLat F₀ v m d N := heT1 ▸ z.2
        have hcoord : ∀ k : ℕ, ((fwdRv (bwdRv z) - z : (eT.1 1).1).1) k =
            if k = N then -z.1 N else 0 := fun k ↦ by
          change (Finsupp.lmapDomain F₀ F₀ (avoidIdx N)
            (Finsupp.comapDomain (avoidIdx N) z.1 (avoidIdx_injective N).injOn)) k - z.1 k = _
          rw [embAvoid_apply]
          by_cases hk : k = N
          · subst k; rw [ite_eq_left rfl, ite_eq_left rfl, zero_sub]
          · rw [ite_eq_right hk, ite_eq_right hk, Finsupp.comapDomain_apply]
            rw [avoidIdx_of_unavoid N k hk, sub_self]
        refine ⟨by rw [hcoord N, ite_eq_left rfl, Valuation.map_neg]; exact hz.1,
          fun i _ _ ↦ by rw [hcoord i, ite_eq_right (by omega), map_zero]; exact zero_le,
          fun i hN' _ ↦ by rw [hcoord i, ite_eq_right hN', map_zero]; exact zero_le⟩ }

private lemma steinitzEdgeEquiv_mk (m : ℤ) {d N : ℕ} (hN : 4 ≤ N) (hd : d < N)
    (eT : BuildingSimplex F₀ v 1)
    (heT0 : (eT.1 0).1 = swapLat F₀ v m 0 N) (heT1 : (eT.1 1).1 = swapLat F₀ v m d N)
    (w : ((canonEdge F₀ v 0 d).1 1).1) :
    steinitzEdgeEquiv m hN hd eT heT0 heT1 (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk ⟨Finsupp.lmapDomain F₀ F₀ (avoidIdx N) w.1, by
        rw [heT1, embAvoid_mem_swapLat_iff m hd]; exact w.2⟩ := rfl

/-- Forward Steinitz conjugation preserves `canonLat F₀ v 0 d` and `edgeDet`
(`\label{prop:gqk2-tpr-steinitz-edge}`). -/
lemma exists_steinitzForward_edge (P : LocalSplitPair F₀ v) (m : ℤ) {d N : ℕ}
    (hN : 4 ≤ N) (hd : d < N) (g : TauCeti.StableGeneralLinearGroup.elementarySubgroup P.D)
    (hg_supp : ∃ u : GL (Fin N) P.D, g.1 = TauCeti.StableGeneralLinearGroup.of P.D N u)
    (hfix : actEdge F₀ v (P.elemDToGL g) (canonEdge F₀ v m d) = canonEdge F₀ v m d) :
    ∃ h : TauCeti.StableGeneralLinearGroup.elementarySubgroup P.C,
      steinitzConj P m N hN * g * (steinitzConj P m N hN)⁻¹ = elemCDMap P (avoidElem P.C N h) ∧
      ∃ (hh_fix : actEdge F₀ v (P.elemDToGL (elemCDMap P h)) (canonEdge F₀ v 0 d) =
          canonEdge F₀ v 0 d),
        edgeDet F₀ v (canonEdge F₀ v m d) (P.elemDToGL g) hfix =
          edgeDet F₀ v (canonEdge F₀ v 0 d) (P.elemDToGL (elemCDMap P h)) hh_fix := by
  have hg0 : P.elemDToGL g • canonLat F₀ v m 0 = canonLat F₀ v m 0 :=
    congrArg (fun σ : BuildingSimplex F₀ v 1 ↦ σ.1 0) hfix
  have hgd : P.elemDToGL g • canonLat F₀ v m d = canonLat F₀ v m d :=
    congrArg (fun σ : BuildingSimplex F₀ v 1 ↦ σ.1 1) hfix
  obtain ⟨h, hh⟩ := exists_steinitzForward P m hN g hg_supp hg0
  have hav_eq : P.elemDToGL (elemCDMap P (avoidElem P.C N h)) =
      avoidGL F₀ N (P.elemDToGL (elemCDMap P h)) := by
    rw [elemDToGL_elemCDMap, elemDToGL_elemCDMap, avoidElem_val, avoidGL_map]
  have hconjF : P.elemDToGL (steinitzConj P m N hN) * P.elemDToGL g *
      (P.elemDToGL (steinitzConj P m N hN))⁻¹ =
      avoidGL F₀ N (P.elemDToGL (elemCDMap P h)) := by
    rw [← hav_eq, ← hh, map_mul, map_mul, map_inv]
  have hT_swap_d : mapLat F₀ v (avoidGL F₀ N (P.elemDToGL (elemCDMap P h))) (swapLat F₀ v m d N) =
      swapLat F₀ v m d N := by
    rw [← hconjF, mapLat_mul, mapLat_mul, ← mapLat_steinitzConj_canonLat P m hN hd,
      ← mapLat_mul F₀ v (P.elemDToGL (steinitzConj P m N hN))⁻¹, inv_mul_cancel, mapLat_one,
      ← smul_rvLattice_val, hgd, mapLat_steinitzConj_canonLat P m hN hd]
  have hT_swap_0 : mapLat F₀ v (avoidGL F₀ N (P.elemDToGL (elemCDMap P h))) (swapLat F₀ v m 0 N) =
      swapLat F₀ v m 0 N := by
    rw [← hconjF, mapLat_mul, mapLat_mul, ← mapLat_steinitzConj_canonLat P m hN (by omega),
      ← mapLat_mul F₀ v (P.elemDToGL (steinitzConj P m N hN))⁻¹, inv_mul_cancel, mapLat_one,
      ← smul_rvLattice_val, hg0, mapLat_steinitzConj_canonLat P m hN (by omega)]
  have hh_d : P.elemDToGL (elemCDMap P h) • canonLat F₀ v 0 d = canonLat F₀ v 0 d := by
    apply Subtype.ext; rw [smul_rvLattice_val]; ext w; rw [mem_mapLat_iff]
    rw [← embAvoid_mem_swapLat_iff (m := m) (N := N) hd,
      ← embAvoid_mem_swapLat_iff (m := m) (N := N) hd,
      ← stableGLToAut_avoidGL_embAvoid N, map_inv (avoidGL F₀ N), ← mem_mapLat_iff, hT_swap_d]
  have hh_0 : P.elemDToGL (elemCDMap P h) • canonLat F₀ v 0 0 = canonLat F₀ v 0 0 := by
    apply Subtype.ext; rw [smul_rvLattice_val]; ext w; rw [mem_mapLat_iff]
    rw [← embAvoid_mem_swapLat_iff (m := m) (N := N) (by omega),
      ← embAvoid_mem_swapLat_iff (m := m) (N := N) (by omega),
      ← stableGLToAut_avoidGL_embAvoid N, map_inv (avoidGL F₀ N), ← mem_mapLat_iff, hT_swap_0]
  have hh_fix : actEdge F₀ v (P.elemDToGL (elemCDMap P h)) (canonEdge F₀ v 0 d) =
      canonEdge F₀ v 0 d :=
    Subtype.ext (OrderHom.ext _ _ (funext fun i ↦ by
      fin_cases i
      · exact hh_0
      · exact hh_d))
  refine ⟨h, hh, hh_fix, ?_⟩
  let T := P.elemDToGL (steinitzConj P m N hN)
  let eT := actEdge F₀ v T (canonEdge F₀ v m d)
  have heT0 : (eT.1 0).1 = swapLat F₀ v m 0 N := mapLat_steinitzConj_canonLat P m hN (by omega)
  have heT1 : (eT.1 1).1 = swapLat F₀ v m d N := mapLat_steinitzConj_canonLat P m hN hd
  let η := steinitzEdgeEquiv m hN hd eT heT0 heT1
  have heT_fix : actEdge F₀ v (avoidGL F₀ N (P.elemDToGL (elemCDMap P h))) eT = eT :=
    Subtype.ext (OrderHom.ext _ _ (funext fun i ↦ by
      fin_cases i
      · apply Subtype.ext
        change mapLat F₀ v _ (eT.1 0).1 = (eT.1 0).1; rw [heT0]; exact hT_swap_0
      · apply Subtype.ext
        change mapLat F₀ v _ (eT.1 1).1 = (eT.1 1).1; rw [heT1]; exact hT_swap_d))
  have hconj_aut : edgeAut F₀ v eT (avoidGL F₀ N (P.elemDToGL (elemCDMap P h))) heT_fix =
      (η.symm.trans (edgeAut F₀ v (canonEdge F₀ v 0 d) (P.elemDToGL (elemCDMap P h)) hh_fix)).trans
        η := by
    refine LinearEquiv.ext fun x ↦ ?_
    obtain ⟨y, rfl⟩ := η.surjective x
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, η.symm_apply_apply]
    induction y using Submodule.Quotient.induction_on with
    | H w =>
      dsimp only [η]
      rw [steinitzEdgeEquiv_mk, edgeAut_mk, edgeAut_mk, steinitzEdgeEquiv_mk]
      congr 1; apply Subtype.ext
      exact stableGLToAut_avoidGL_embAvoid N (P.elemDToGL (elemCDMap P h)) w.1
  have hdet_conj := edgeDet_conj F₀ v (canonEdge F₀ v m d) T (P.elemDToGL g) hfix
  have hdet_T : edgeDet F₀ v eT (avoidGL F₀ N (P.elemDToGL (elemCDMap P h))) heT_fix =
      edgeDet F₀ v (canonEdge F₀ v m d) (P.elemDToGL g) hfix :=
    (show ∀ x (hx : x = T * P.elemDToGL g * T⁻¹) (hf : actEdge F₀ v x eT = eT),
      edgeDet F₀ v eT x hf = edgeDet F₀ v (canonEdge F₀ v m d) (P.elemDToGL g) hfix from
      by rintro x rfl hf; exact hdet_conj) _ (show _ = T * P.elemDToGL g * T⁻¹ from hconjF.symm) _
  rw [← hdet_T, edgeDet, hconj_aut, LinearEquiv.det_conj]; rfl

/-- Ground witness for `edgeDet_one` and `edgeClass_one` over `ℚ`
(`\label{prop:gqk2-ted-ground}`). -/
theorem ground_tame_edge_determinant (v : HeightOneSpectrum (𝓞 ℚ)) (P : LocalSplitPair ℚ v) :
    edgeDet ℚ v (canonEdge ℚ v 0 1) 1 (actEdge_one ℚ v (canonEdge ℚ v 0 1)) = 1 ∧
      edgeClass P 1 (canonEdge ℚ v 0 1) (by rw [map_one, actEdge_one]) = 0 :=
  ⟨edgeDet_one ℚ v (canonEdge ℚ v 0 1), edgeClass_one P (canonEdge ℚ v 0 1)⟩

end ParahoricKill

end PaperLib.NumberTheory.Iwasawa.GarlandQuillenK2.TameEdgeDeterminant
