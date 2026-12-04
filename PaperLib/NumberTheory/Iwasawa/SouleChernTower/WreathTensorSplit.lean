/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Projection
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathCohomMap

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Field Cochain Contraction and Finite Tensor Homotopy for `B_•(H)^{⊗ p}`

Splits `inhomogeneousCochains (Rep.trivial k H k)` over any field `k` into coboundaries,
harmonic representatives `harmSub`, and a cocycle complement (`harmProj`, `cochainHomotopy`),
and extends the contraction to `TensorBarIdx H p m → k` via generic finite tensor operators
`tensorOp` (`tensorOp_comp`, `tensorBarProj`, `tensorBarHomotopy`,
`diff_tensorBarHomotopy_add_homotopy_diff`).
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory Rep groupCohomology
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicCohomologyRing
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathCubeDiagonal
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathTensorBar
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathCohomMap
open scoped BigOperators

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathTensorSplit

/-! ### Section 1: Field Cochain Splitting of `inhomogeneousCochains (Rep.trivial k H k)` -/

section FieldSplit

variable (k H : Type) [Field k] [Group H]

/-- Degree-`m` inhomogeneous cochain differential as a `k`-linear map
`((Fin m → H) → k) →ₗ[k] ((Fin (m + 1) → H) → k)` (`\label{def:sct-wcd-split}`). -/
@[expose] def cochainD (m : ℕ) :
    ((Fin m → H) → k) →ₗ[k] ((Fin (m + 1) → H) → k) :=
  (inhomogeneousCochains.d (Rep.trivial k H k) m).hom

@[simp] theorem cochainD_apply (m : ℕ) (f : (Fin m → H) → k) (v : Fin (m + 1) → H) :
    cochainD k H m f v = (inhomogeneousCochains.d (Rep.trivial k H k) m).hom f v := rfl

lemma cochainD_comp_cochainD (m : ℕ) (f : (Fin m → H) → k) :
    cochainD k H (m + 1) (cochainD k H m f) = 0 := by
  have h := ConcreteCategory.congr_hom
    ((inhomogeneousCochains (Rep.trivial k H k)).d_comp_d m (m + 1) (m + 2)) f
  have h0 : (0 : (inhomogeneousCochains (Rep.trivial k H k)).X m ⟶
      (inhomogeneousCochains (Rep.trivial k H k)).X (m + 2)) f = 0 := rfl
  rw [ConcreteCategory.comp_apply, h0, inhomogeneousCochains.d_def,
    inhomogeneousCochains.d_def] at h
  exact h

/-- Cocycle submodule `Z^m = ker(cochainD k H m)` (`\label{def:sct-wcd-split}`). -/
@[expose] def cocycleSub (m : ℕ) : Submodule k ((Fin m → H) → k) :=
  LinearMap.ker (cochainD k H m)

/-- Coboundary submodule `B^m ≤ Z^m` (`0` at `m = 0`, `range (cochainD k H n)` at `m = n + 1`)
(`\label{def:sct-wcd-split}`). -/
@[expose] def coboundarySub : ∀ m : ℕ, Submodule k ((Fin m → H) → k)
  | 0 => ⊥
  | n + 1 => LinearMap.range (cochainD k H n)

lemma coboundarySub_le_cocycleSub (m : ℕ) :
    coboundarySub k H m ≤ cocycleSub k H m := by
  cases m with
  | zero => exact bot_le
  | succ n =>
    rintro _ ⟨f, rfl⟩
    exact cochainD_comp_cochainD k H n f

/-- Complement `S^m` of `Z^m` in `C^m` (`\label{def:sct-wcd-split}`). -/
def cochainCompl (m : ℕ) : Submodule k ((Fin m → H) → k) :=
  (Submodule.exists_isCompl (cocycleSub k H m)).choose

lemma isCompl_cocycleSub_cochainCompl (m : ℕ) :
    IsCompl (cocycleSub k H m) (cochainCompl k H m) :=
  (Submodule.exists_isCompl (cocycleSub k H m)).choose_spec

/-- Coboundaries viewed as a submodule of `cocycleSub k H m`. -/
def coboundaryInCocycle (m : ℕ) : Submodule k (cocycleSub k H m) :=
  (coboundarySub k H m).comap (cocycleSub k H m).subtype

/-- Harmonic complement `H_rep^m` of `B^m` inside `Z^m` (`\label{def:sct-wcd-split}`). -/
def harmInCocycle (m : ℕ) : Submodule k (cocycleSub k H m) :=
  (Submodule.exists_isCompl (coboundaryInCocycle k H m)).choose

lemma isCompl_coboundary_harmInCocycle (m : ℕ) :
    IsCompl (coboundaryInCocycle k H m) (harmInCocycle k H m) :=
  (Submodule.exists_isCompl (coboundaryInCocycle k H m)).choose_spec

/-- Harmonic subspace `V^m ≤ C^m` representing `H^m(H; k)` (`\label{def:sct-wcd-split}`). -/
def harmSub (m : ℕ) : Submodule k ((Fin m → H) → k) :=
  (harmInCocycle k H m).map (cocycleSub k H m).subtype

lemma harmSub_le_cocycleSub (m : ℕ) : harmSub k H m ≤ cocycleSub k H m := by
  rintro _ ⟨z, _, rfl⟩; exact z.2

private lemma projectionOnto_add_symm {E : Type*} [AddCommGroup E] [Module k E]
    {p q : Submodule k E} (h : IsCompl p q) (x : E) :
    (p.projectionOnto q h x : E) + (q.projectionOnto p h.symm x : E) = x := by
  obtain ⟨⟨a, b⟩, rfl⟩ := (Submodule.prodEquivOfIsCompl p q h).surjective x
  change (p.projectionOnto q h (a.1 + b.1) : E) + (q.projectionOnto p h.symm (a.1 + b.1) : E) =
    a.1 + b.1
  rw [map_add, map_add, Submodule.projectionOnto_apply_left h a,
    Submodule.projectionOnto_apply_right h b, Submodule.projectionOnto_apply_right h.symm a,
    Submodule.projectionOnto_apply_left h.symm b]
  simp

/-- Projection `C^m →ₗ[k] Z^m` along `S^m`. -/
def projCocycle (m : ℕ) : ((Fin m → H) → k) →ₗ[k] cocycleSub k H m :=
  (cocycleSub k H m).projectionOnto (cochainCompl k H m) (isCompl_cocycleSub_cochainCompl k H m)

/-- Projection `C^m →ₗ[k] S^m` along `Z^m`. -/
def projCompl (m : ℕ) : ((Fin m → H) → k) →ₗ[k] cochainCompl k H m :=
  (cochainCompl k H m).projectionOnto (cocycleSub k H m)
    (isCompl_cocycleSub_cochainCompl k H m).symm

/-- Projection `Z^m →ₗ[k] B^m` along `H_rep^m`. -/
def projCoboundary (m : ℕ) : cocycleSub k H m →ₗ[k] coboundaryInCocycle k H m :=
  (coboundaryInCocycle k H m).projectionOnto (harmInCocycle k H m)
    (isCompl_coboundary_harmInCocycle k H m)

/-- Projection `Z^m →ₗ[k] H_rep^m` along `B^m`. -/
def projHarmIn (m : ℕ) : cocycleSub k H m →ₗ[k] harmInCocycle k H m :=
  (harmInCocycle k H m).projectionOnto (coboundaryInCocycle k H m)
    (isCompl_coboundary_harmInCocycle k H m).symm

/-- Harmonic projection `P^m : C^m →ₗ[k] C^m` landing in `harmSub k H m`
(`\label{def:sct-wcd-split}`). -/
def harmProj (m : ℕ) : ((Fin m → H) → k) →ₗ[k] ((Fin m → H) → k) :=
  (cocycleSub k H m).subtype.comp
    ((harmInCocycle k H m).subtype.comp ((projHarmIn k H m).comp (projCocycle k H m)))

/-- Restriction of `cochainD k H m` to an isomorphism `S^m ≃ₗ[k] B^{m+1}`
(`\label{lem:sct-wcd-diso}`). -/
def cochainDComplEquiv (m : ℕ) :
    cochainCompl k H m ≃ₗ[k] coboundaryInCocycle k H (m + 1) :=
  let toL : cochainCompl k H m →ₗ[k] coboundaryInCocycle k H (m + 1) :=
    { toFun := fun u ↦ ⟨⟨cochainD k H m u.1, cochainD_comp_cochainD k H m u.1⟩, ⟨u.1, rfl⟩⟩
      map_add' := fun u v ↦ Subtype.ext (Subtype.ext (map_add (cochainD k H m) u.1 v.1))
      map_smul' := fun c u ↦ by
        simp only [RingHom.id_apply]
        exact Subtype.ext (Subtype.ext (map_smul (cochainD k H m) c u.1)) }
  LinearEquiv.ofBijective toL
    ⟨fun u₁ u₂ h ↦ by
      have hd : cochainD k H m (u₁.1 - u₂.1) = 0 := by
        rw [map_sub, sub_eq_zero]
        exact congrArg (fun x : coboundaryInCocycle k H (m + 1) ↦ x.1.1) h
      have hmem : u₁.1 - u₂.1 ∈ cocycleSub k H m ⊓ cochainCompl k H m :=
        ⟨hd, Submodule.sub_mem _ u₁.2 u₂.2⟩
      rw [(isCompl_cocycleSub_cochainCompl k H m).inf_eq_bot, Submodule.mem_bot,
        sub_eq_zero] at hmem
      exact Subtype.ext hmem,
     fun ⟨⟨_, _⟩, ⟨f, hf⟩⟩ ↦ by
      refine ⟨projCompl k H m f, Subtype.ext (Subtype.ext ?_)⟩
      have hsum : (projCocycle k H m f : (Fin m → H) → k) +
          (projCompl k H m f : (Fin m → H) → k) = f :=
        projectionOnto_add_symm k (isCompl_cocycleSub_cochainCompl k H m) f
      have hz : cochainD k H m (projCocycle k H m f : (Fin m → H) → k) = 0 :=
        (projCocycle k H m f).2
      calc cochainD k H m (projCompl k H m f : (Fin m → H) → k)
          = cochainD k H m (projCocycle k H m f : (Fin m → H) → k) +
              cochainD k H m (projCompl k H m f : (Fin m → H) → k) := by rw [hz, zero_add]
        _ = cochainD k H m f := by rw [← map_add, hsum]
        _ = _ := hf⟩

/-- Contracting homotopy `s^m : C^{m+1} →ₗ[k] C^m` (`\label{def:sct-wcd-split}`). -/
def cochainHomotopy (m : ℕ) : ((Fin (m + 1) → H) → k) →ₗ[k] ((Fin m → H) → k) :=
  (cochainCompl k H m).subtype.comp
    ((cochainDComplEquiv k H m).symm.toLinearMap.comp
      ((projCoboundary k H (m + 1)).comp (projCocycle k H (m + 1))))

lemma harmProj_mem_harmSub (m : ℕ) (f : (Fin m → H) → k) :
    harmProj k H m f ∈ harmSub k H m :=
  ⟨projHarmIn k H m (projCocycle k H m f), (projHarmIn k H m (projCocycle k H m f)).2, rfl⟩

lemma cochainD_harmProj (m : ℕ) (f : (Fin m → H) → k) :
    cochainD k H m (harmProj k H m f) = 0 :=
  harmSub_le_cocycleSub k H m (harmProj_mem_harmSub k H m f)

lemma harmProj_cochainD (m : ℕ) (f : (Fin m → H) → k) :
    harmProj k H (m + 1) (cochainD k H m f) = 0 := by
  dsimp only [harmProj, LinearMap.comp_apply, Submodule.coe_subtype]
  have hz : projCocycle k H (m + 1) (cochainD k H m f) =
      ⟨cochainD k H m f, cochainD_comp_cochainD k H m f⟩ :=
    Submodule.projectionOnto_apply_left (isCompl_cocycleSub_cochainCompl k H (m + 1))
      ⟨cochainD k H m f, cochainD_comp_cochainD k H m f⟩
  rw [hz]
  have hb : (⟨cochainD k H m f, cochainD_comp_cochainD k H m f⟩ : cocycleSub k H (m + 1)) ∈
      coboundaryInCocycle k H (m + 1) := ⟨f, rfl⟩
  have h0 : projHarmIn k H (m + 1) ⟨cochainD k H m f, cochainD_comp_cochainD k H m f⟩ = 0 :=
    Submodule.projectionOnto_apply_right (isCompl_coboundary_harmInCocycle k H (m + 1)).symm
      ⟨_, hb⟩
  rw [h0]; rfl

lemma harmProj_of_mem_harmSub (m : ℕ) {f : (Fin m → H) → k} (hf : f ∈ harmSub k H m) :
    harmProj k H m f = f := by
  obtain ⟨z, hz, rfl⟩ := hf
  dsimp only [harmProj, LinearMap.comp_apply, Submodule.coe_subtype]
  have h1 : projCocycle k H m z.1 = z :=
    Submodule.projectionOnto_apply_left (isCompl_cocycleSub_cochainCompl k H m) z
  rw [h1]
  have h2 : projHarmIn k H m z = ⟨z, hz⟩ :=
    Submodule.projectionOnto_apply_left (isCompl_coboundary_harmInCocycle k H m).symm ⟨z, hz⟩
  rw [h2]

lemma harmProj_harmProj (m : ℕ) (f : (Fin m → H) → k) :
    harmProj k H m (harmProj k H m f) = harmProj k H m f :=
  harmProj_of_mem_harmSub k H m (harmProj_mem_harmSub k H m f)

lemma harmProj_cochainHomotopy (m : ℕ) (f : (Fin (m + 1) → H) → k) :
    harmProj k H m (cochainHomotopy k H m f) = 0 := by
  dsimp only [harmProj, cochainHomotopy, LinearMap.comp_apply, Submodule.coe_subtype,
    LinearEquiv.coe_toLinearMap]
  have h0 : projCocycle k H m
      ((cochainDComplEquiv k H m).symm (projCoboundary k H (m + 1)
        (projCocycle k H (m + 1) f)) : (Fin m → H) → k) = 0 :=
    Submodule.projectionOnto_apply_right (isCompl_cocycleSub_cochainCompl k H m) _
  rw [h0, map_zero]; rfl

lemma cochainHomotopy_harmProj (m : ℕ) (f : (Fin (m + 1) → H) → k) :
    cochainHomotopy k H m (harmProj k H (m + 1) f) = 0 := by
  dsimp only [cochainHomotopy, harmProj, LinearMap.comp_apply, Submodule.coe_subtype]
  set v := projHarmIn k H (m + 1) (projCocycle k H (m + 1) f)
  have h1 : projCocycle k H (m + 1) v.1.1 = v.1 :=
    Submodule.projectionOnto_apply_left (isCompl_cocycleSub_cochainCompl k H (m + 1)) v.1
  rw [h1]
  have h2 : projCoboundary k H (m + 1) v.1 = 0 :=
    Submodule.projectionOnto_apply_right (isCompl_coboundary_harmInCocycle k H (m + 1)) v
  rw [h2, map_zero]; rfl

/-- Zero-degree homotopy identity: `s^0 (d^0 f) = f - P^0 f` (`\label{thm:sct-wcd-homotopy}`). -/
lemma cochainHomotopy_cochainD_zero (f : (Fin 0 → H) → k) :
    cochainHomotopy k H 0 (cochainD k H 0 f) = f - harmProj k H 0 f := by
  have hsum : (projCocycle k H 0 f : (Fin 0 → H) → k) +
      (projCompl k H 0 f : (Fin 0 → H) → k) = f :=
    projectionOnto_add_symm k (isCompl_cocycleSub_cochainCompl k H 0) f
  have hP0 : harmProj k H 0 f = (projCocycle k H 0 f : (Fin 0 → H) → k) := by
    dsimp only [harmProj, LinearMap.comp_apply, Submodule.coe_subtype]
    have hsplit : (projCoboundary k H 0 (projCocycle k H 0 f) : cocycleSub k H 0) +
        (projHarmIn k H 0 (projCocycle k H 0 f) : cocycleSub k H 0) = projCocycle k H 0 f :=
      projectionOnto_add_symm k (isCompl_coboundary_harmInCocycle k H 0) (projCocycle k H 0 f)
    have hb0 : (projCoboundary k H 0 (projCocycle k H 0 f) : cocycleSub k H 0) = 0 := by
      have hm := (projCoboundary k H 0 (projCocycle k H 0 f)).2
      exact Subtype.ext ((Submodule.mem_bot k).1 hm)
    rw [hb0, zero_add] at hsplit
    exact congrArg Subtype.val hsplit
  have hsd : cochainHomotopy k H 0 (cochainD k H 0 f) =
      (projCompl k H 0 f : (Fin 0 → H) → k) := by
    have hd : cochainD k H 0 f = cochainD k H 0 (projCompl k H 0 f : (Fin 0 → H) → k) := by
      conv_lhs => rw [← hsum, map_add, (projCocycle k H 0 f).2, zero_add]
    dsimp only [cochainHomotopy, LinearMap.comp_apply, Submodule.coe_subtype,
      LinearEquiv.coe_toLinearMap]
    rw [hd]
    have hz : projCocycle k H 1 (cochainD k H 0 (projCompl k H 0 f : (Fin 0 → H) → k)) =
        (cochainDComplEquiv k H 0 (projCompl k H 0 f)).1 :=
      Submodule.projectionOnto_apply_left (isCompl_cocycleSub_cochainCompl k H 1)
        (cochainDComplEquiv k H 0 (projCompl k H 0 f)).1
    rw [hz]
    have hb : projCoboundary k H 1 (cochainDComplEquiv k H 0 (projCompl k H 0 f)).1 =
        cochainDComplEquiv k H 0 (projCompl k H 0 f) :=
      Submodule.projectionOnto_apply_left (isCompl_coboundary_harmInCocycle k H 1)
        (cochainDComplEquiv k H 0 (projCompl k H 0 f))
    rw [hb, LinearEquiv.symm_apply_apply]
  rw [hsd, hP0]
  exact eq_sub_of_add_eq' hsum

/-- Positive-degree homotopy identity:
`d^n (s^n f) + s^{n+1} (d^{n+1} f) = f - P^{n+1} f` (`\label{thm:sct-wcd-homotopy}`). -/
lemma cochainD_homotopy_add_homotopy_d (n : ℕ) (f : (Fin (n + 1) → H) → k) :
    cochainD k H n (cochainHomotopy k H n f) +
        cochainHomotopy k H (n + 1) (cochainD k H (n + 1) f) =
      f - harmProj k H (n + 1) f := by
  have hsum : (projCocycle k H (n + 1) f : (Fin (n + 1) → H) → k) +
      (projCompl k H (n + 1) f : (Fin (n + 1) → H) → k) = f :=
    projectionOnto_add_symm k (isCompl_cocycleSub_cochainCompl k H (n + 1)) f
  have hsplit : (projCoboundary k H (n + 1) (projCocycle k H (n + 1) f) : cocycleSub k H (n + 1)) +
      (projHarmIn k H (n + 1) (projCocycle k H (n + 1) f) : cocycleSub k H (n + 1)) =
      projCocycle k H (n + 1) f :=
    projectionOnto_add_symm k (isCompl_coboundary_harmInCocycle k H (n + 1))
      (projCocycle k H (n + 1) f)
  have hds : cochainD k H n (cochainHomotopy k H n f) =
      (projCoboundary k H (n + 1) (projCocycle k H (n + 1) f) : (Fin (n + 1) → H) → k) := by
    dsimp only [cochainHomotopy, LinearMap.comp_apply, Submodule.coe_subtype,
      LinearEquiv.coe_toLinearMap]
    have hinv := (cochainDComplEquiv k H n).apply_symm_apply
      (projCoboundary k H (n + 1) (projCocycle k H (n + 1) f))
    exact congrArg (fun x : coboundaryInCocycle k H (n + 1) ↦ x.1.1) hinv
  have hsd : cochainHomotopy k H (n + 1) (cochainD k H (n + 1) f) =
      (projCompl k H (n + 1) f : (Fin (n + 1) → H) → k) := by
    have hd : cochainD k H (n + 1) f =
        cochainD k H (n + 1) (projCompl k H (n + 1) f : (Fin (n + 1) → H) → k) := by
      conv_lhs => rw [← hsum, map_add, (projCocycle k H (n + 1) f).2, zero_add]
    dsimp only [cochainHomotopy, LinearMap.comp_apply, Submodule.coe_subtype,
      LinearEquiv.coe_toLinearMap]
    rw [hd]
    have hz : projCocycle k H (n + 2)
        (cochainD k H (n + 1) (projCompl k H (n + 1) f : (Fin (n + 1) → H) → k)) =
        (cochainDComplEquiv k H (n + 1) (projCompl k H (n + 1) f)).1 :=
      Submodule.projectionOnto_apply_left (isCompl_cocycleSub_cochainCompl k H (n + 2))
        (cochainDComplEquiv k H (n + 1) (projCompl k H (n + 1) f)).1
    rw [hz]
    have hb : projCoboundary k H (n + 2)
        (cochainDComplEquiv k H (n + 1) (projCompl k H (n + 1) f)).1 =
        cochainDComplEquiv k H (n + 1) (projCompl k H (n + 1) f) :=
      Submodule.projectionOnto_apply_left (isCompl_coboundary_harmInCocycle k H (n + 2))
        (cochainDComplEquiv k H (n + 1) (projCompl k H (n + 1) f))
    rw [hb, LinearEquiv.symm_apply_apply]
  rw [hds, hsd]
  have hval : (projCoboundary k H (n + 1) (projCocycle k H (n + 1) f) : (Fin (n + 1) → H) → k) +
      harmProj k H (n + 1) f = (projCocycle k H (n + 1) f : (Fin (n + 1) → H) → k) :=
    congrArg Subtype.val hsplit
  apply eq_sub_of_add_eq
  calc (projCoboundary k H (n + 1) (projCocycle k H (n + 1) f) : (Fin (n + 1) → H) → k) +
        (projCompl k H (n + 1) f : (Fin (n + 1) → H) → k) + harmProj k H (n + 1) f
      = ((projCoboundary k H (n + 1) (projCocycle k H (n + 1) f) : (Fin (n + 1) → H) → k) +
          harmProj k H (n + 1) f) + (projCompl k H (n + 1) f : (Fin (n + 1) → H) → k) := by abel
    _ = (projCocycle k H (n + 1) f : (Fin (n + 1) → H) → k) +
          (projCompl k H (n + 1) f : (Fin (n + 1) → H) → k) := by rw [hval]
    _ = f := hsum

/-- A harmonic cochain `v ∈ harmSub k H m` whose cohomology class in `H^m(H; k)` vanishes must
be identically zero (`\label{lem:sct-wcd-harm-inj}`). -/
lemma harmSub_eq_zero_of_pi_eq_zero (m : ℕ) (v : harmSub k H m)
    (h0 : π (Rep.trivial k H k) m
      (cocyclesMk v.1 (harmSub_le_cocycleSub k H m v.2)) = 0) :
    v = 0 := by
  let B := inhomogeneousCochains (Rep.trivial k H k)
  obtain ⟨z, hz, hvz⟩ := v.2
  have hvb : z ∈ coboundaryInCocycle k H m := by
    cases m with
    | zero =>
      have hp : (ComplexShape.up ℕ).prev 0 = (ComplexShape.up ℕ).prev 0 := rfl
      obtain ⟨w, hw⟩ := (B.moduleCat_homologyπ_eq_zero_iff hp _).1 h0
      have hd0 : B.d ((ComplexShape.up ℕ).prev 0) 0 = 0 := B.shape _ _ (by simp)
      have hi := congrArg (iCocycles (Rep.trivial k H k) 0) hw.symm
      rw [← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_i, hd0,
        iCocycles_mk v.1 (harmSub_le_cocycleSub k H 0 v.2)] at hi
      have h0w : (0 : B.X ((ComplexShape.up ℕ).prev 0) ⟶ B.X 0) w = 0 := rfl
      rw [h0w] at hi
      change z.1 ∈ (⊥ : Submodule k _)
      rw [Submodule.mem_bot]; exact hvz.trans hi
    | succ n =>
      have hp : (ComplexShape.up ℕ).prev (n + 1) = n := CochainComplex.prev_nat_succ n
      obtain ⟨w, hw⟩ := (B.moduleCat_homologyπ_eq_zero_iff hp _).1 h0
      have hi := congrArg (iCocycles (Rep.trivial k H k) (n + 1)) hw
      rw [← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_i,
        iCocycles_mk v.1 (harmSub_le_cocycleSub k H (n + 1) v.2)] at hi
      refine ⟨w, ?_⟩
      change B.d n (n + 1) w = v.1 at hi
      have hd_eq : B.d n (n + 1) = inhomogeneousCochains.d (Rep.trivial k H k) n :=
        inhomogeneousCochains.d_def (Rep.trivial k H k) n
      rw [hd_eq] at hi
      exact hi.trans hvz.symm
  have hz0 : z = 0 := by
    have hm : z ∈ coboundaryInCocycle k H m ⊓ harmInCocycle k H m := ⟨hvb, hz⟩
    rw [(isCompl_coboundary_harmInCocycle k H m).inf_eq_bot, Submodule.mem_bot] at hm
    exact hm
  apply Subtype.ext
  rw [← hvz, hz0]; rfl

/-- Cast a cochain between equal degrees `m₁ = m₂`. -/
@[expose] def castCochain {m₁ m₂ : ℕ} (h : m₁ = m₂) :
    ((Fin m₁ → H) → k) →ₗ[k] ((Fin m₂ → H) → k) where
  toFun φ u := φ (u ∘ Fin.cast h)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Group H] in
lemma castCochain_comp {m₁ m₂ m₃ : ℕ} (h₂ : m₂ = m₃) (h₁ : m₁ = m₂) :
    (castCochain k H h₂).comp (castCochain k H h₁) = castCochain k H (h₁.trans h₂) := by
  subst h₁; subst h₂; rfl

omit [Group H] in
lemma castCochain_rfl (m : ℕ) : castCochain k H (rfl : m = m) = LinearMap.id := rfl

lemma castCochain_comp_harmProj {m₁ m₂ : ℕ} (h : m₁ = m₂) :
    (castCochain k H h).comp (harmProj k H m₁) = (harmProj k H m₂).comp (castCochain k H h) := by
  subst h; rfl

lemma castCochain_comp_cochainD {m₁ m₂ : ℕ} (h : m₁ = m₂) :
    (castCochain k H (congrArg (· + 1) h)).comp (cochainD k H m₁) =
      (cochainD k H m₂).comp (castCochain k H h) := by
  subst h; rfl

end FieldSplit

/-! ### Section 2: Finite Tensor Operators, Tensor Homotopy, and Double-Complex Acyclicity -/

section TensorOps

variable (k H : Type) [Field k] [Group H] [Fintype H]

/-- Generic finite tensor product of linear operators `L i : C^{a i} →ₗ[k] C^{b i}` on multidegree
slices `((∀ i, Fin (a i) → H) → k) →ₗ[k] ((∀ i, Fin (b i) → H) → k)`
(`\label{def:sct-wcd-tensorop}`). -/
@[expose] def tensorOp {p : ℕ} {a b : Fin p → ℕ}
    (L : ∀ i : Fin p, ((Fin (a i) → H) → k) →ₗ[k] ((Fin (b i) → H) → k)) :
    ((∀ i : Fin p, Fin (a i) → H) → k) →ₗ[k] ((∀ i : Fin p, Fin (b i) → H) → k) where
  toFun f x := by
    classical
    exact ∑ t : (∀ i : Fin p, Fin (a i) → H),
      f t * ∏ i : Fin p, L i (Pi.single (t i) (1 : k)) (x i)
  map_add' f₁ f₂ := by
    classical
    funext x; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c f := by
    classical
    funext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

lemma linearMap_eq_sum_single {α β : Type*} [Fintype α] [DecidableEq α]
    (T : (α → k) →ₗ[k] (β → k)) (φ : α → k) (y : β) :
    T φ y = ∑ u : α, φ u * T (Pi.single u (1 : k)) y := by
  have hdecomp : φ = ∑ u : α, φ u • Pi.single u (1 : k) := by
    funext v
    rw [Finset.sum_apply, Finset.sum_eq_single v]
    · simp
    · intro u _ huv; simp [Pi.single_eq_of_ne (Ne.symm huv)]
    · intro h; exact absurd (Finset.mem_univ v) h
  conv_lhs => rw [hdecomp]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul]

omit [Group H] in
/-- **Master Composition Law for `tensorOp`**: composing two factorwise tensor operators composes
the factors coordinatewise (`\label{thm:sct-wcd-tensorop}`). -/
theorem tensorOp_comp {p : ℕ} {a b c : Fin p → ℕ}
    (M : ∀ i : Fin p, ((Fin (b i) → H) → k) →ₗ[k] ((Fin (c i) → H) → k))
    (L : ∀ i : Fin p, ((Fin (a i) → H) → k) →ₗ[k] ((Fin (b i) → H) → k))
    (f : (∀ i : Fin p, Fin (a i) → H) → k) :
    tensorOp k H M (tensorOp k H L f) = tensorOp k H (fun i ↦ (M i).comp (L i)) f := by
  classical
  funext x
  dsimp only [tensorOp, LinearMap.coe_mk, AddHom.coe_mk]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp_rw [mul_assoc, ← Finset.mul_sum]
  congr 1
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i u ↦ L i (Pi.single (t i) 1) u * M i (Pi.single u 1) (x i))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact (linearMap_eq_sum_single k (M i) (L i (Pi.single (t i) 1)) (x i)).symm

omit [Group H] in
/-- `tensorOp` of identity operators is the identity (`\label{lem:sct-wcd-tensorop-id}`). -/
lemma tensorOp_id {p : ℕ} (a : Fin p → ℕ) (f : (∀ i : Fin p, Fin (a i) → H) → k) :
    tensorOp k H (fun _ ↦ LinearMap.id) f = f := by
  classical
  funext x
  dsimp only [tensorOp, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply]
  rw [Finset.sum_eq_single x]
  · simp
  · intro t _ htx
    have hex : ∃ i, x i ≠ t i := by
      by_contra hall; push Not at hall
      exact htx (funext fun i ↦ (hall i).symm)
    obtain ⟨i, hi⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (Pi.single_eq_of_ne hi _), mul_zero]
  · intro h; exact absurd (Finset.mem_univ x) h

omit [Group H] in
/-- `tensorOp` vanishes whenever any single factor vanishes (`\label{lem:sct-wcd-tensorop-id}`). -/
lemma tensorOp_eq_zero_of_factor_zero {p : ℕ} {a b : Fin p → ℕ}
    (L : ∀ i : Fin p, ((Fin (a i) → H) → k) →ₗ[k] ((Fin (b i) → H) → k))
    (i₀ : Fin p) (hi₀ : L i₀ = 0) (f : (∀ i : Fin p, Fin (a i) → H) → k) :
    tensorOp k H L f = 0 := by
  funext x
  dsimp only [tensorOp, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [hi₀]; rfl), mul_zero]

omit [Group H] in
/-- Factorwise additivity of `tensorOp` at a single coordinate `i₀`. -/
lemma tensorOp_add_at {p : ℕ} {a b : Fin p → ℕ} (i₀ : Fin p)
    (L L₁ L₂ : ∀ i : Fin p, ((Fin (a i) → H) → k) →ₗ[k] ((Fin (b i) → H) → k))
    (hadd : L i₀ = L₁ i₀ + L₂ i₀)
    (hrest₁ : ∀ j ≠ i₀, L₁ j = L j) (hrest₂ : ∀ j ≠ i₀, L₂ j = L j)
    (f : (∀ i : Fin p, Fin (a i) → H) → k) :
    tensorOp k H L f = tensorOp k H L₁ f + tensorOp k H L₂ f := by
  classical
  funext x
  dsimp only [tensorOp, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← mul_add]; congr 1
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
  have hp₁ : ∏ j ∈ Finset.univ.erase i₀, L₁ j (Pi.single (t j) 1) (x j) =
      ∏ j ∈ Finset.univ.erase i₀, L j (Pi.single (t j) 1) (x j) :=
    Finset.prod_congr rfl fun j hj ↦ by rw [hrest₁ j (Finset.ne_of_mem_erase hj)]
  have hp₂ : ∏ j ∈ Finset.univ.erase i₀, L₂ j (Pi.single (t j) 1) (x j) =
      ∏ j ∈ Finset.univ.erase i₀, L j (Pi.single (t j) 1) (x j) :=
    Finset.prod_congr rfl fun j hj ↦ by rw [hrest₂ j (Finset.ne_of_mem_erase hj)]
  rw [hp₁, hp₂, ← add_mul, hadd]; rfl

/-- Extract the multidegree-`a` slice of `f : TensorBarIdx H p m → k`. -/
@[expose] def barSlice {p m : ℕ} (f : TensorBarIdx H p m → k) (a : Fin p → ℕ)
    (ha : ∑ i : Fin p, a i = m) : (∀ i : Fin p, Fin (a i) → H) → k :=
  fun t ↦ f ⟨a, ha, t⟩

/-- Tensor harmonic projection `P^{⊗ p}` on `TensorBarIdx H p m → k`
(`\label{def:sct-wcd-tproj}`). -/
@[expose] def tensorBarProj (p m : ℕ) :
    (TensorBarIdx H p m → k) →ₗ[k] (TensorBarIdx H p m → k) where
  toFun f x :=
    tensorOp k H (fun i ↦ harmProj k H (x.deg i)) (barSlice k H f x.deg x.sum_deg) x.tuple
  map_add' f₁ f₂ := by
    funext x
    change tensorOp k H _ (barSlice k H f₁ x.deg x.sum_deg + barSlice k H f₂ x.deg x.sum_deg) _ = _
    rw [map_add]; rfl
  map_smul' c f := by
    funext x
    change tensorOp k H _ (c • barSlice k H f x.deg x.sum_deg) _ = _
    rw [map_smul]; rfl

lemma barSlice_tensorBarProj {p m : ℕ} (f : TensorBarIdx H p m → k) (a : Fin p → ℕ)
    (ha : ∑ i : Fin p, a i = m) :
    barSlice k H (tensorBarProj k H p m f) a ha =
      tensorOp k H (fun i ↦ harmProj k H (a i)) (barSlice k H f a ha) := rfl

/-- `tensorBarProj` is idempotent (`\label{thm:sct-wcd-tproj}`). -/
theorem tensorBarProj_idemp (p m : ℕ) (f : TensorBarIdx H p m → k) :
    tensorBarProj k H p m (tensorBarProj k H p m f) = tensorBarProj k H p m f := by
  funext x
  change tensorOp k H (fun i ↦ harmProj k H (x.deg i))
    (barSlice k H (tensorBarProj k H p m f) x.deg x.sum_deg) x.tuple = _
  rw [barSlice_tensorBarProj, tensorOp_comp]
  have hcomp : (fun i ↦ (harmProj k H (x.deg i)).comp (harmProj k H (x.deg i))) =
      fun i ↦ harmProj k H (x.deg i) :=
    funext fun i ↦ LinearMap.ext fun φ ↦ harmProj_harmProj k H (x.deg i) φ
  rw [hcomp]; rfl

/-- Factor family for the `i`-th differential summand from `update b i (b i - 1)` to `b`. -/
@[expose] def diffFactor {p : ℕ} (b : Fin p → ℕ) (i : Fin p) (hi : 0 < b i) (j : Fin p) :
    ((Fin (Function.update b i (b i - 1) j) → H) → k) →ₗ[k] ((Fin (b j) → H) → k) :=
  if hji : j = i then
    (castCochain k H (by rw [hji]; omega : (b i - 1) + 1 = b j)).comp
      ((cochainD k H (b i - 1)).comp
        (castCochain k H (by rw [hji, Function.update_self] :
          Function.update b i (b i - 1) j = b i - 1)))
  else
    castCochain k H (Function.update_of_ne hji _ _)

lemma sum_update_sub_one {p d : ℕ} (b : Fin p → ℕ) (hb : ∑ j : Fin p, b j = d + 1)
    (i : Fin p) (hi : 0 < b i) :
    ∑ j : Fin p, Function.update b i (b i - 1) j = d := by
  have h1 := Finset.add_sum_erase Finset.univ (Function.update b i (b i - 1)) (Finset.mem_univ i)
  have h2 := Finset.add_sum_erase Finset.univ b (Finset.mem_univ i)
  have hrest : ∑ j ∈ Finset.univ.erase i, Function.update b i (b i - 1) j =
      ∑ j ∈ Finset.univ.erase i, b j :=
    Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
  rw [Function.update_self, hrest] at h1
  omega

lemma sum_update_add_one {p d : ℕ} (a : Fin p → ℕ) (ha : ∑ j : Fin p, a j = d)
    (i : Fin p) :
    ∑ j : Fin p, Function.update a i (a i + 1) j = d + 1 := by
  have h1 := Finset.add_sum_erase Finset.univ (Function.update a i (a i + 1)) (Finset.mem_univ i)
  have h2 := Finset.add_sum_erase Finset.univ a (Finset.mem_univ i)
  have hrest : ∑ j ∈ Finset.univ.erase i, Function.update a i (a i + 1) j =
      ∑ j ∈ Finset.univ.erase i, a j :=
    Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
  rw [Function.update_self, hrest] at h1
  omega

/-- Representation of `tensorBarCochainDiff` as a signed sum of `tensorOp (diffFactor ...)`. -/
lemma tensorBarCochainDiff_eq_sum_tensorOp (p d : ℕ) (f : TensorBarIdx H p d → k)
    (x : TensorBarIdx H p (d + 1)) :
    tensorBarCochainDiff k H p d f x =
      ∑ i : Fin p,
        if hi : 0 < x.deg i then
          (zSign (degPrefix x.deg i) : k) *
            tensorOp k H (diffFactor k H x.deg i hi)
              (barSlice k H f (Function.update x.deg i (x.deg i - 1))
                (sum_update_sub_one x.deg x.sum_deg i hi))
              x.tuple
        else 0 := by
  classical
  rw [tensorBarCochainDiff_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hi
  · let a := Function.update x.deg i (x.deg i - 1)
    have ha : ∑ j : Fin p, a j = d := sum_update_sub_one x.deg x.sum_deg i hi
    have hn : x.deg i = x.deg i - 1 + 1 := by omega
    let mkT : (Fin (x.deg i - 1) → H) → (∀ j : Fin p, Fin (a j) → H) :=
      fun u j ↦
        if hji : j = i then
          u ∘ Fin.cast (by rw [hji]; exact Function.update_self i (x.deg i - 1) x.deg :
            a j = x.deg i - 1)
        else x.tuple j ∘ Fin.cast (Function.update_of_ne hji _ _ : a j = x.deg j)
    dsimp only [tensorOp, LinearMap.coe_mk, AddHom.coe_mk]
    have hmatch : ∀ t : (∀ j : Fin p, Fin (a j) → H),
        barSlice k H f a ha t *
          ∏ j : Fin p, diffFactor k H x.deg i hi j (Pi.single (t j) 1) (x.tuple j) =
        if t = mkT (t i ∘ Fin.cast (Function.update_self i (x.deg i - 1) x.deg).symm) then
          barSlice k H f a ha t *
            cochainD k H (x.deg i - 1)
              (Pi.single (t i ∘ Fin.cast (Function.update_self i (x.deg i - 1) x.deg).symm) 1)
              (x.tuple i ∘ Fin.cast hn.symm)
        else 0 := by
      intro t
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      by_cases ht : t = mkT (t i ∘ Fin.cast (Function.update_self i (x.deg i - 1) x.deg).symm)
      · rw [ite_eq_left ht]
        have hrest : ∏ j ∈ Finset.univ.erase i,
            diffFactor k H x.deg i hi j (Pi.single (t j) 1) (x.tuple j) = 1 := by
          refine Finset.prod_eq_one fun j hj ↦ ?_
          have hji : j ≠ i := Finset.ne_of_mem_erase hj
          simp only [diffFactor, hji, ↓reduceDIte, castCochain, LinearMap.coe_mk, AddHom.coe_mk]
          have htj : t j = x.tuple j ∘ Fin.cast (Function.update_of_ne hji _ _) := by
            have := congrFun ht j
            simpa only [mkT, hji, ↓reduceDIte] using this
          rw [htj, Pi.single_eq_same]
        rw [hrest, mul_one]; congr 1
        simp only [diffFactor, ↓reduceDIte, LinearMap.comp_apply, castCochain, LinearMap.coe_mk,
          AddHom.coe_mk]
        refine congrArg (fun ψ ↦ cochainD k H (x.deg i - 1) ψ (x.tuple i ∘ Fin.cast hn.symm)) ?_
        funext u
        by_cases hu : u ∘ Fin.cast (Function.update_self i (x.deg i - 1) x.deg) = t i
        · have hu' : u = t i ∘ Fin.cast (Function.update_self i (x.deg i - 1) x.deg).symm := by
            rw [← hu]; funext l; simp
          rw [hu, hu', Pi.single_eq_same, Pi.single_eq_same]
        · have hu' : u ≠ t i ∘ Fin.cast (Function.update_self i (x.deg i - 1) x.deg).symm := by
            intro h; apply hu; rw [h]; funext l; simp
          rw [Pi.single_eq_of_ne hu, Pi.single_eq_of_ne hu']
      · rw [ite_eq_right ht]
        have hex : ∃ j, ∃ hji : j ≠ i,
            x.tuple j ∘ Fin.cast (Function.update_of_ne hji _ _) ≠ t j := by
          by_contra hall; push Not at hall
          apply ht; funext j
          by_cases hji : j = i
          · subst hji; simp only [mkT, ↓reduceDIte]; funext l; simp
          · simp only [mkT, hji, ↓reduceDIte]; exact (hall j hji).symm
        obtain ⟨j, hji, hne⟩ := hex
        have h0 : diffFactor k H x.deg i hi j (Pi.single (t j) 1) (x.tuple j) = 0 := by
          simp only [diffFactor, hji, ↓reduceDIte, castCochain, LinearMap.coe_mk, AddHom.coe_mk]
          exact Pi.single_eq_of_ne hne _
        rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩) h0, mul_zero,
          mul_zero]
    congr 1
    change _ = ∑ t : (∀ j : Fin p, Fin (a j) → H),
        barSlice k H f a ha t *
          ∏ j : Fin p, diffFactor k H x.deg i hi j (Pi.single (t j) 1) (x.tuple j)
    rw [Finset.sum_congr rfl fun t _ ↦ hmatch t, ← Finset.sum_filter]
    have hsum_u :
        ∑ t ∈ Finset.univ.filter (fun t : ∀ j : Fin p, Fin (a j) → H ↦
              t = mkT (t i ∘ Fin.cast (Function.update_self i (x.deg i - 1) x.deg).symm)),
            barSlice k H f a ha t *
              cochainD k H (x.deg i - 1)
                (Pi.single (t i ∘ Fin.cast (Function.update_self i (x.deg i - 1) x.deg).symm) 1)
                (x.tuple i ∘ Fin.cast hn.symm) =
          ∑ u : Fin (x.deg i - 1) → H,
            barSlice k H f a ha (mkT u) *
              cochainD k H (x.deg i - 1) (Pi.single u 1) (x.tuple i ∘ Fin.cast hn.symm) := by
      refine Finset.sum_nbij'
        (fun t ↦ t i ∘ Fin.cast (Function.update_self i (x.deg i - 1) x.deg).symm)
        mkT
        (fun _ _ ↦ Finset.mem_univ _)
        (fun u _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, by
          funext j
          by_cases hji : j = i
          · subst hji; simp only [mkT, ↓reduceDIte]; funext l; simp
          · simp only [mkT, hji, ↓reduceDIte]⟩)
        (fun t ht ↦ (Finset.mem_filter.1 ht).2.symm)
        (fun u _ ↦ by funext l; simp [mkT])
        (fun t ht ↦ by rw [← (Finset.mem_filter.1 ht).2])
    rw [hsum_u, ← linearMap_eq_sum_single k (cochainD k H (x.deg i - 1))
      (fun u ↦ barSlice k H f a ha (mkT u)) (x.tuple i ∘ Fin.cast hn.symm)]
    have hmk : (fun u ↦ barSlice k H f a ha (mkT u)) = fun u ↦ f (updateBarIdx x i hn u) := by
      funext u
      exact congrArg f (TensorBarIdx.ext rfl (heq_of_eq (funext fun j ↦ by
        by_cases hji : j = i
        · subst hji; simp only [mkT, updateBarIdx_tuple_self, ↓reduceDIte]; rfl
        · simp only [mkT, updateBarIdx_tuple_of_ne _ _ _ _ hji, hji, ↓reduceDIte]; rfl)))
    rw [hmk]
    change _ = cochainD k H (x.deg i - 1) (fun u ↦ f (updateBarIdx x i hn u))
      (x.tuple i ∘ Fin.cast hn.symm)
    rw [cochainD, inhomogeneousCochains.d_hom_apply]
    simp only [Representation.trivial_apply, smul_eq_mul]
  · rfl

/-- `tensorBarProj ∘ tensorBarCochainDiff = 0` (`\label{thm:sct-wcd-tproj}`). -/
theorem tensorBarProj_comp_diff (p d : ℕ) (f : TensorBarIdx H p d → k) :
    tensorBarProj k H p (d + 1) (tensorBarCochainDiff k H p d f) = 0 := by
  funext x
  change tensorOp k H (fun i ↦ harmProj k H (x.deg i))
    (barSlice k H (tensorBarCochainDiff k H p d f) x.deg x.sum_deg) x.tuple = 0
  have hbar : barSlice k H (tensorBarCochainDiff k H p d f) x.deg x.sum_deg =
      ∑ i : Fin p,
        if hi : 0 < x.deg i then
          (zSign (degPrefix x.deg i) : k) •
            tensorOp k H (diffFactor k H x.deg i hi)
              (barSlice k H f (Function.update x.deg i (x.deg i - 1))
                (sum_update_sub_one x.deg x.sum_deg i hi))
        else 0 := by
    funext t
    rw [Finset.sum_apply]
    exact (tensorBarCochainDiff_eq_sum_tensorOp k H p d f ⟨x.deg, x.sum_deg, t⟩).trans
      (Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> rfl)
  rw [hbar, map_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  split_ifs with hi
  · rw [map_smul, tensorOp_comp,
      tensorOp_eq_zero_of_factor_zero k H _ i (by
        simp only [diffFactor, ↓reduceDIte]
        apply LinearMap.ext; intro φ
        simp only [LinearMap.comp_apply, LinearMap.zero_apply]
        have hswap := LinearMap.ext_iff.1
          (castCochain_comp_harmProj k H (by omega : x.deg i - 1 + 1 = x.deg i)).symm
          (cochainD k H (x.deg i - 1)
            (castCochain k H (Function.update_self i (x.deg i - 1) x.deg) φ))
        simp only [LinearMap.comp_apply] at hswap
        rw [hswap, harmProj_cochainD, map_zero])]
    simp
  · simp

/-- `tensorBarCochainDiff ∘ tensorBarProj = 0` (`\label{thm:sct-wcd-tproj}`). -/
theorem diff_comp_tensorBarProj (p d : ℕ) (f : TensorBarIdx H p d → k) :
    tensorBarCochainDiff k H p d (tensorBarProj k H p d f) = 0 := by
  funext x
  rw [tensorBarCochainDiff_eq_sum_tensorOp]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  split_ifs with hi
  · rw [barSlice_tensorBarProj, tensorOp_comp,
      tensorOp_eq_zero_of_factor_zero k H _ i (by
        simp only [diffFactor, ↓reduceDIte]
        apply LinearMap.ext; intro φ
        simp only [LinearMap.comp_apply, LinearMap.zero_apply]
        have hswap := LinearMap.ext_iff.1
          (castCochain_comp_harmProj k H (Function.update_self i (x.deg i - 1) x.deg)) φ
        simp only [LinearMap.comp_apply] at hswap
        rw [hswap, cochainD_harmProj, map_zero])]
    simp
  · rfl

/-- Factor family for the `i`-th homotopy summand from `update a i (a i + 1)` to `a`. -/
@[expose] def homotopyFactor {p : ℕ} (a : Fin p → ℕ) (i : Fin p) (j : Fin p) :
    ((Fin (Function.update a i (a i + 1) j) → H) → k) →ₗ[k] ((Fin (a j) → H) → k) :=
  if hlt : j < i then
    (harmProj k H (a j)).comp (castCochain k H (Function.update_of_ne (ne_of_lt hlt) _ _))
  else if heq : j = i then
    (castCochain k H (congrArg a heq.symm)).comp
      ((cochainHomotopy k H (a i)).comp
        (castCochain k H (by rw [heq, Function.update_self] :
          Function.update a i (a i + 1) j = a i + 1)))
  else
    castCochain k H (Function.update_of_ne heq _ _)

/-- Contracting homotopy `h_⊗ : (TensorBarIdx H p (m + 1) → k) →ₗ[k] (TensorBarIdx H p m → k)`
satisfying `d_V ∘ h_⊗ + h_⊗ ∘ d_V = id - P^{⊗ p}` (`\label{def:sct-wcd-thom}`). -/
@[expose] def tensorBarHomotopy (p m : ℕ) :
    (TensorBarIdx H p (m + 1) → k) →ₗ[k] (TensorBarIdx H p m → k) where
  toFun f x :=
    ∑ i : Fin p,
      (zSign (degPrefix x.deg i) : k) *
        tensorOp k H (homotopyFactor k H x.deg i)
          (barSlice k H f (Function.update x.deg i (x.deg i + 1))
            (sum_update_add_one x.deg x.sum_deg i))
          x.tuple
  map_add' f₁ f₂ := by
    funext x; rw [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_add]; congr 1
    change tensorOp k H _ (barSlice k H f₁ _ _ + barSlice k H f₂ _ _) _ = _
    rw [map_add]; rfl
  map_smul' c f := by
    funext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_left_comm c]; congr 1
    change tensorOp k H _ (c • barSlice k H f _ _) _ = _
    rw [map_smul]; rfl

/-- `tensorBarProj ∘ tensorBarHomotopy = 0` (`\label{lem:sct-wcd-proj-hom}`). -/
theorem tensorBarProj_comp_homotopy (p m : ℕ) (f : TensorBarIdx H p (m + 1) → k) :
    tensorBarProj k H p m (tensorBarHomotopy k H p m f) = 0 := by
  funext x
  change tensorOp k H (fun j ↦ harmProj k H (x.deg j))
    (barSlice k H (tensorBarHomotopy k H p m f) x.deg x.sum_deg) x.tuple = 0
  have hbar : barSlice k H (tensorBarHomotopy k H p m f) x.deg x.sum_deg =
      ∑ i : Fin p, (zSign (degPrefix x.deg i) : k) •
        tensorOp k H (homotopyFactor k H x.deg i)
          (barSlice k H f (Function.update x.deg i (x.deg i + 1))
            (sum_update_add_one x.deg x.sum_deg i)) := by
    funext t; rw [Finset.sum_apply]; rfl
  rw [hbar, map_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [map_smul, tensorOp_comp,
    tensorOp_eq_zero_of_factor_zero k H _ i (by
      simp only [homotopyFactor, lt_irrefl, ↓reduceDIte]
      apply LinearMap.ext; intro φ
      simp only [LinearMap.comp_apply, LinearMap.zero_apply, castCochain_rfl, LinearMap.id_apply]
      exact harmProj_cochainHomotopy k H (x.deg i) _)]
  simp

private lemma zSign_mul_self_cast (n : ℕ) : (zSign n : k) * (zSign n : k) = 1 := by
  rw [← Int.cast_mul, zSign_mul_self, Int.cast_one]

private lemma zSign_add_one_cast (n : ℕ) : (zSign (n + 1) : k) = -(zSign n : k) := by
  rw [zSign_succ, Int.cast_neg]

/-- Partial-prefix projection operator `(P_0, ..., P_{j-1}, id, ..., id)` on multidegree `a`. -/
@[expose] def prefixProjFactor {p : ℕ} (a : Fin p → ℕ) (r : ℕ) (j : Fin p) :
    ((Fin (a j) → H) → k) →ₗ[k] ((Fin (a j) → H) → k) :=
  if j.val < r then harmProj k H (a j) else LinearMap.id

private lemma sum_prefixProj_sub {p m : ℕ} (f : TensorBarIdx H p m → k) (x : TensorBarIdx H p m) :
    ∑ i : Fin p,
        tensorOp k H
          (fun j ↦ if j < i then harmProj k H (x.deg j)
            else if j = i then LinearMap.id - harmProj k H (x.deg j)
            else LinearMap.id)
          (barSlice k H f x.deg x.sum_deg) x.tuple =
      f x - tensorBarProj k H p m f x := by
  have htele : ∀ r : ℕ, r ≤ p →
      ∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ i.val < r),
          tensorOp k H
            (fun j ↦ if j < i then harmProj k H (x.deg j)
              else if j = i then LinearMap.id - harmProj k H (x.deg j)
              else LinearMap.id)
            (barSlice k H f x.deg x.sum_deg) x.tuple =
        f x - tensorOp k H (prefixProjFactor k H x.deg r) (barSlice k H f x.deg x.sum_deg)
          x.tuple := by
    intro r hr
    induction r with
    | zero =>
      simp only [Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty]
      have hid : prefixProjFactor k H x.deg 0 = fun _ ↦ LinearMap.id := by
        funext j; simp [prefixProjFactor]
      rw [hid, tensorOp_id]; exact (sub_self _).symm
    | succ r ih =>
      have hrp : r < p := by omega
      let i₀ : Fin p := ⟨r, hrp⟩
      have hflt : Finset.univ.filter (fun i : Fin p ↦ i.val < r + 1) =
          insert i₀ (Finset.univ.filter (fun i : Fin p ↦ i.val < r)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, i₀]; omega
      have hni : i₀ ∉ Finset.univ.filter (fun i : Fin p ↦ i.val < r) := by simp [i₀]
      rw [hflt, Finset.sum_insert hni, ih (by omega)]
      have hsplit := congrFun (tensorOp_add_at k H i₀
        (prefixProjFactor k H x.deg r)
        (fun j ↦ if j < i₀ then harmProj k H (x.deg j)
          else if j = i₀ then LinearMap.id - harmProj k H (x.deg j)
          else LinearMap.id)
        (prefixProjFactor k H x.deg (r + 1))
        (by simp [prefixProjFactor, i₀])
        (fun j hj ↦ by
          by_cases hlt : j < i₀
          · have hjr : j.val < r := hlt
            simp [prefixProjFactor, hlt, hjr]
          · have hjr : ¬ j.val < r := fun h ↦ hlt h
            simp [prefixProjFactor, hlt, hj, hjr])
        (fun j hj ↦ by
          have hjne : j.val ≠ r := fun h ↦ hj (Fin.ext h)
          by_cases hjr : j.val < r
          · simp [prefixProjFactor, hjr, show j.val < r + 1 by omega]
          · simp [prefixProjFactor, hjr, show ¬ j.val < r + 1 by omega])
        (barSlice k H f x.deg x.sum_deg)) x.tuple
      rw [Pi.add_apply] at hsplit
      rw [hsplit]; abel
  have hp := htele p le_rfl
  have hall : Finset.univ.filter (fun i : Fin p ↦ i.val < p) = Finset.univ := by
    ext i; simp
  have hpreP : prefixProjFactor k H x.deg p = fun j ↦ harmProj k H (x.deg j) := by
    funext j; simp [prefixProjFactor, j.isLt]
  rw [hall, hpreP] at hp
  exact hp

omit [Group H] in
private lemma tensorOp_congr_deg {p m : ℕ} (f : TensorBarIdx H p m → k)
    {a₁ a₂ b : Fin p → ℕ} (ha₁ : ∑ j, a₁ j = m) (ha₂ : ∑ j, a₂ j = m) (heq : a₁ = a₂)
    (L₁ : ∀ j : Fin p, ((Fin (a₁ j) → H) → k) →ₗ[k] ((Fin (b j) → H) → k))
    (L₂ : ∀ j : Fin p, ((Fin (a₂ j) → H) → k) →ₗ[k] ((Fin (b j) → H) → k))
    (hL : ∀ j, L₁ j = (L₂ j).comp (castCochain k H (congrFun heq j)))
    (y : ∀ j : Fin p, Fin (b j) → H) :
    tensorOp k H L₁ (barSlice k H f a₁ ha₁) y =
      tensorOp k H L₂ (barSlice k H f a₂ ha₂) y := by
  subst heq
  have hLeq : L₁ = L₂ := funext fun j ↦ (hL j).trans (LinearMap.comp_id _)
  rw [hLeq]

/-- Degree-`0` tensor contracting homotopy identity:
`h_⊗ (d_V f) = f - P^{⊗ p} f` (`\label{thm:sct-wcd-thom}`). -/
theorem tensorBarHomotopy_diff_zero (p : ℕ) (f : TensorBarIdx H p 0 → k) :
    tensorBarHomotopy k H p 0 (tensorBarCochainDiff k H p 0 f) =
      f - tensorBarProj k H p 0 f := by
  funext x
  have hx0 : ∀ j : Fin p, x.deg j = 0 := fun j ↦ by
    have hle : x.deg j ≤ ∑ l : Fin p, x.deg l :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    rw [x.sum_deg] at hle; omega
  have hhd : tensorBarHomotopy k H p 0 (tensorBarCochainDiff k H p 0 f) x =
      ∑ i : Fin p,
        tensorOp k H
          (fun j ↦ if j < i then harmProj k H (x.deg j)
            else if j = i then LinearMap.id - harmProj k H (x.deg j)
            else LinearMap.id)
          (barSlice k H f x.deg x.sum_deg) x.tuple := by
    dsimp only [tensorBarHomotopy, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let bi := Function.update x.deg i (x.deg i + 1)
    have hbi : ∑ j : Fin p, bi j = 1 := sum_update_add_one x.deg x.sum_deg i
    have hbar : barSlice k H (tensorBarCochainDiff k H p 0 f) bi hbi =
        (zSign (degPrefix bi i) : k) •
          tensorOp k H (diffFactor k H bi i (by simp [bi]))
            (barSlice k H f (Function.update bi i (bi i - 1))
              (sum_update_sub_one bi hbi i (by simp [bi]))) := by
      funext t
      rw [Pi.smul_apply, smul_eq_mul]
      refine (tensorBarCochainDiff_eq_sum_tensorOp k H p 0 f ⟨bi, hbi, t⟩).trans ?_
      rw [Finset.sum_eq_single i]
      · simp [bi]
      · intro j _ hji
        have hbj0 : bi j = 0 := by simp [bi, hji, hx0 j]
        simp [hbj0]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    rw [hbar, map_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc]
    have hpre : degPrefix bi i = degPrefix x.deg i := degPrefix_update_of_le x.deg le_rfl _
    rw [hpre, zSign_mul_self_cast, one_mul, tensorOp_comp]
    have hbi_eq : Function.update bi i (bi i - 1) = x.deg := by
      funext j
      by_cases hji : j = i
      · subst hji; simp [bi]
      · simp [bi, hji]
    refine tensorOp_congr_deg k H f _ x.sum_deg hbi_eq _ _ (fun j ↦ ?_) x.tuple
    by_cases hlt : j < i
    · have hne : j ≠ i := ne_of_lt hlt
      simp only [homotopyFactor, diffFactor, hlt, hne, ↓reduceDIte, ↓reduceIte]
      rw [LinearMap.comp_assoc, castCochain_comp]
    · by_cases heq : j = i
      · subst heq
        simp only [homotopyFactor, diffFactor, lt_irrefl, ↓reduceDIte, ↓reduceIte,
          castCochain_rfl, LinearMap.id_comp]
        have hx0j : x.deg j = 0 := hx0 j
        apply LinearMap.ext; intro φ
        simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
        have hsd : ∀ (m : ℕ) (hm : m = 0) (u : (Fin m → H) → k),
            cochainHomotopy k H m (castCochain k H (by rw [hm] : 0 + 1 = m + 1)
              (cochainD k H 0 (castCochain k H hm u))) =
            u - harmProj k H m u := by
          rintro _ rfl u; exact cochainHomotopy_cochainD_zero k H u
        have hstep := hsd (x.deg j) hx0j (castCochain k H (congrFun hbi_eq j) φ)
        have h1 : bi j - 1 = 0 := by simp [bi, hx0j]
        have hinner : ∀ (m₁ m₂ m₃ : ℕ) (h1 : m₁ = m₂) (h4 : m₁ = m₃) (h5 : m₂ = 0)
            (h2 : bi j = m₁ + 1) (h2' : bi j = m₃ + 1)
            (h3 : Function.update bi j (bi j - 1) j = m₁)
            (h3' : Function.update bi j (bi j - 1) j = m₃)
            (ψ : (Fin (Function.update bi j (bi j - 1) j) → H) → k),
            cochainHomotopy k H m₃ (castCochain k H h2'
              (castCochain k H h2.symm (cochainD k H m₁ (castCochain k H h3 ψ)))) =
            cochainHomotopy k H m₃ (castCochain k H (by omega : 0 + 1 = m₃ + 1)
              (cochainD k H 0 (castCochain k H (by omega : m₃ = 0) (castCochain k H h3' ψ)))) := by
          rintro _ _ _ rfl rfl rfl _ _ _ _ ψ; rfl
        rw [← hstep]
        exact hinner (bi j - 1) 0 (x.deg j) h1 (by omega) rfl (by simp [bi]) (by simp [bi])
          (by simp [bi]) (congrFun hbi_eq j) φ
      · simp only [homotopyFactor, diffFactor, hlt, heq, ↓reduceDIte, ↓reduceIte,
          LinearMap.id_comp, castCochain_comp]
  rw [hhd]
  exact sum_prefixProj_sub k H f x

/-- Positive-degree tensor contracting homotopy identity:
`d_V (h_⊗ f) + h_⊗ (d_V f) = f - P^{⊗ p} f` (`\label{thm:sct-wcd-thom}`). -/
theorem diff_tensorBarHomotopy_add_homotopy_diff (p m : ℕ) (f : TensorBarIdx H p (m + 1) → k) :
    tensorBarCochainDiff k H p m (tensorBarHomotopy k H p m f) +
        tensorBarHomotopy k H p (m + 1) (tensorBarCochainDiff k H p (m + 1) f) =
      f - tensorBarProj k H p (m + 1) f := by
  funext x
  rw [Pi.add_apply, Pi.sub_apply]
  -- Expand `d_V (h_⊗ f) x` as a double sum over `(l, i)`
  have hdh : tensorBarCochainDiff k H p m (tensorBarHomotopy k H p m f) x =
      ∑ l : Fin p,
        if hl : 0 < x.deg l then
          ∑ i : Fin p,
            (zSign (degPrefix x.deg l) : k) *
              (zSign (degPrefix (Function.update x.deg l (x.deg l - 1)) i) : k) *
              tensorOp k H
                (fun j ↦ (diffFactor k H x.deg l hl j).comp
                  (homotopyFactor k H (Function.update x.deg l (x.deg l - 1)) i j))
                (barSlice k H f
                  (Function.update (Function.update x.deg l (x.deg l - 1)) i
                    (Function.update x.deg l (x.deg l - 1) i + 1))
                  (sum_update_add_one _ (sum_update_sub_one x.deg x.sum_deg l hl) i))
                x.tuple
        else 0 := by
    rw [tensorBarCochainDiff_eq_sum_tensorOp]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    split_ifs with hl
    · let a' := Function.update x.deg l (x.deg l - 1)
      have ha' : ∑ j : Fin p, a' j = m := sum_update_sub_one x.deg x.sum_deg l hl
      have hbar : barSlice k H (tensorBarHomotopy k H p m f) a' ha' =
          ∑ i : Fin p, (zSign (degPrefix a' i) : k) •
            tensorOp k H (homotopyFactor k H a' i)
              (barSlice k H f (Function.update a' i (a' i + 1)) (sum_update_add_one a' ha' i)) := by
        funext t; rw [Finset.sum_apply]; rfl
      rw [hbar, map_sum, Finset.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc, tensorOp_comp]
    · rfl
  -- Expand `h_⊗ (d_V f) x` as a double sum over `(i, l)`
  have hhd : tensorBarHomotopy k H p (m + 1) (tensorBarCochainDiff k H p (m + 1) f) x =
      ∑ i : Fin p, ∑ l : Fin p,
        if hl : 0 < Function.update x.deg i (x.deg i + 1) l then
          (zSign (degPrefix x.deg i) : k) *
            (zSign (degPrefix (Function.update x.deg i (x.deg i + 1)) l) : k) *
            tensorOp k H
              (fun j ↦ (homotopyFactor k H x.deg i j).comp
                (diffFactor k H (Function.update x.deg i (x.deg i + 1)) l hl j))
              (barSlice k H f
                (Function.update (Function.update x.deg i (x.deg i + 1)) l
                  (Function.update x.deg i (x.deg i + 1) l - 1))
                (sum_update_sub_one _ (sum_update_add_one x.deg x.sum_deg i) l hl))
              x.tuple
        else 0 := by
    dsimp only [tensorBarHomotopy, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let b := Function.update x.deg i (x.deg i + 1)
    have hb : ∑ j : Fin p, b j = m + 2 := sum_update_add_one x.deg x.sum_deg i
    have hbar : barSlice k H (tensorBarCochainDiff k H p (m + 1) f) b hb =
        ∑ l : Fin p,
          if hl : 0 < b l then
            (zSign (degPrefix b l) : k) •
              tensorOp k H (diffFactor k H b l hl)
                (barSlice k H f (Function.update b l (b l - 1)) (sum_update_sub_one b hb l hl))
          else 0 := by
      funext t; rw [Finset.sum_apply]
      exact (tensorBarCochainDiff_eq_sum_tensorOp k H p (m + 1) f ⟨b, hb, t⟩).trans
        (Finset.sum_congr rfl fun l _ ↦ by split_ifs <;> rfl)
    rw [hbar, map_sum, Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    split_ifs with hl
    · rw [map_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc, tensorOp_comp]
    · simp
  -- Combine both sums over `(i, l)`
  rw [hdh, hhd]
  have hdh' :
      (∑ l : Fin p,
        if hl : 0 < x.deg l then
          ∑ i : Fin p,
            (zSign (degPrefix x.deg l) : k) *
              (zSign (degPrefix (Function.update x.deg l (x.deg l - 1)) i) : k) *
              tensorOp k H
                (fun j ↦ (diffFactor k H x.deg l hl j).comp
                  (homotopyFactor k H (Function.update x.deg l (x.deg l - 1)) i j))
                (barSlice k H f
                  (Function.update (Function.update x.deg l (x.deg l - 1)) i
                    (Function.update x.deg l (x.deg l - 1) i + 1))
                  (sum_update_add_one _ (sum_update_sub_one x.deg x.sum_deg l hl) i))
                x.tuple
        else 0) =
      ∑ i : Fin p, ∑ l : Fin p,
        if hl : 0 < x.deg l then
          (zSign (degPrefix x.deg l) : k) *
            (zSign (degPrefix (Function.update x.deg l (x.deg l - 1)) i) : k) *
            tensorOp k H
              (fun j ↦ (diffFactor k H x.deg l hl j).comp
                (homotopyFactor k H (Function.update x.deg l (x.deg l - 1)) i j))
              (barSlice k H f
                (Function.update (Function.update x.deg l (x.deg l - 1)) i
                  (Function.update x.deg l (x.deg l - 1) i + 1))
                (sum_update_add_one _ (sum_update_sub_one x.deg x.sum_deg l hl) i))
              x.tuple
        else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    split_ifs with hl
    · rfl
    · simp
  rw [hdh', ← Finset.sum_add_distrib]
  -- Evaluate each `i` term: off-diagonal `(i ≠ l)` cancel; diagonal `l = i` gives `id - P_i`!
  have hrow : ∀ i : Fin p,
      (∑ l : Fin p,
        if hl : 0 < x.deg l then
          (zSign (degPrefix x.deg l) : k) *
            (zSign (degPrefix (Function.update x.deg l (x.deg l - 1)) i) : k) *
            tensorOp k H
              (fun j ↦ (diffFactor k H x.deg l hl j).comp
                (homotopyFactor k H (Function.update x.deg l (x.deg l - 1)) i j))
              (barSlice k H f
                (Function.update (Function.update x.deg l (x.deg l - 1)) i
                  (Function.update x.deg l (x.deg l - 1) i + 1))
                (sum_update_add_one _ (sum_update_sub_one x.deg x.sum_deg l hl) i))
              x.tuple
        else 0) +
      (∑ l : Fin p,
        if hl : 0 < Function.update x.deg i (x.deg i + 1) l then
          (zSign (degPrefix x.deg i) : k) *
            (zSign (degPrefix (Function.update x.deg i (x.deg i + 1)) l) : k) *
            tensorOp k H
              (fun j ↦ (homotopyFactor k H x.deg i j).comp
                (diffFactor k H (Function.update x.deg i (x.deg i + 1)) l hl j))
              (barSlice k H f
                (Function.update (Function.update x.deg i (x.deg i + 1)) l
                  (Function.update x.deg i (x.deg i + 1) l - 1))
                (sum_update_sub_one _ (sum_update_add_one x.deg x.sum_deg i) l hl))
              x.tuple
        else 0) =
      tensorOp k H
        (fun j ↦ if j < i then harmProj k H (x.deg j)
          else if j = i then LinearMap.id - harmProj k H (x.deg j)
          else LinearMap.id)
        (barSlice k H f x.deg x.sum_deg) x.tuple := by
    intro i
    rw [← Finset.sum_add_distrib, Finset.sum_eq_single i]
    · -- Diagonal term `l = i`
      have hbi : 0 < Function.update x.deg i (x.deg i + 1) i := by simp
      rw [dite_eq_left_of_eq_true (eq_true hbi)]
      have hpre_bi : degPrefix (Function.update x.deg i (x.deg i + 1)) i = degPrefix x.deg i :=
        degPrefix_update_of_le x.deg le_rfl _
      rw [hpre_bi, zSign_mul_self_cast, one_mul]
      have hbi_eq : Function.update (Function.update x.deg i (x.deg i + 1)) i
          (Function.update x.deg i (x.deg i + 1) i - 1) = x.deg := by
        funext j; by_cases hji : j = i <;> simp [hji]
      have hsd_eq :
          tensorOp k H
            (fun j ↦ (homotopyFactor k H x.deg i j).comp
              (diffFactor k H (Function.update x.deg i (x.deg i + 1)) i hbi j))
            (barSlice k H f
              (Function.update (Function.update x.deg i (x.deg i + 1)) i
                (Function.update x.deg i (x.deg i + 1) i - 1))
              (sum_update_sub_one _ (sum_update_add_one x.deg x.sum_deg i) i hbi))
            x.tuple =
          tensorOp k H
            (fun j ↦ if j < i then harmProj k H (x.deg j)
              else if j = i then (cochainHomotopy k H (x.deg j)).comp (cochainD k H (x.deg j))
              else LinearMap.id)
            (barSlice k H f x.deg x.sum_deg) x.tuple := by
        refine tensorOp_congr_deg k H f _ x.sum_deg hbi_eq _ _ (fun j ↦ ?_) x.tuple
        by_cases hlt : j < i
        · have hne : j ≠ i := ne_of_lt hlt
          simp only [homotopyFactor, diffFactor, hlt, hne, ↓reduceDIte, ↓reduceIte]
          rw [LinearMap.comp_assoc, castCochain_comp]
        · by_cases heq : j = i
          · subst heq
            simp only [homotopyFactor, diffFactor, lt_irrefl, ↓reduceDIte, ↓reduceIte,
              castCochain_rfl, LinearMap.id_comp]
            apply LinearMap.ext; intro φ
            simp only [LinearMap.comp_apply]
            have h1 : Function.update x.deg j (x.deg j + 1) j - 1 = x.deg j := by simp
            have hinner : ∀ (n' : ℕ) (hn' : n' = x.deg j)
                (h2 : Function.update x.deg j (x.deg j + 1) j = n' + 1)
                (h3 : n' + 1 = x.deg j + 1)
                (ψ : (Fin (Function.update (Function.update x.deg j (x.deg j + 1)) j
                  (Function.update x.deg j (x.deg j + 1) j - 1) j) → H) → k),
                cochainHomotopy k H (x.deg j) (castCochain k H (by simp)
                  (castCochain k H h2.symm (cochainD k H n'
                    (castCochain k H (by simp [hn']) ψ)))) =
                cochainHomotopy k H (x.deg j) (cochainD k H (x.deg j)
                  (castCochain k H (congrFun hbi_eq j) ψ)) := by
              rintro _ rfl h2 h3 ψ; rfl
            exact hinner _ h1 (by simp) (by omega) φ
          · simp only [homotopyFactor, diffFactor, hlt, heq, ↓reduceDIte, ↓reduceIte,
              LinearMap.id_comp, castCochain_comp]
      rw [hsd_eq]
      by_cases hi0 : 0 < x.deg i
      · rw [dite_eq_left_of_eq_true (eq_true hi0)]
        have hpre_ai : degPrefix (Function.update x.deg i (x.deg i - 1)) i = degPrefix x.deg i :=
          degPrefix_update_of_le x.deg le_rfl _
        rw [hpre_ai, zSign_mul_self_cast, one_mul]
        have hai_eq : Function.update (Function.update x.deg i (x.deg i - 1)) i
            (Function.update x.deg i (x.deg i - 1) i + 1) = x.deg := by
          funext j; by_cases hji : j = i
          · subst hji; simp; omega
          · simp [hji]
        have hds_eq :
            tensorOp k H
              (fun j ↦ (diffFactor k H x.deg i hi0 j).comp
                (homotopyFactor k H (Function.update x.deg i (x.deg i - 1)) i j))
              (barSlice k H f
                (Function.update (Function.update x.deg i (x.deg i - 1)) i
                  (Function.update x.deg i (x.deg i - 1) i + 1))
                (sum_update_add_one _ (sum_update_sub_one x.deg x.sum_deg i hi0) i))
              x.tuple =
            tensorOp k H
              (fun j ↦ if j < i then harmProj k H (x.deg j)
                else if hji : j = i then
                  (castCochain k H (by rw [hji]; omega : x.deg j - 1 + 1 = x.deg j)).comp
                    ((cochainD k H (x.deg j - 1)).comp
                      ((cochainHomotopy k H (x.deg j - 1)).comp
                        (castCochain k H (by rw [hji]; omega : x.deg j = x.deg j - 1 + 1))))
                else LinearMap.id)
              (barSlice k H f x.deg x.sum_deg) x.tuple := by
          refine tensorOp_congr_deg k H f _ x.sum_deg hai_eq _ _ (fun j ↦ ?_) x.tuple
          by_cases hlt : j < i
          · have hne : j ≠ i := ne_of_lt hlt
            simp only [diffFactor, homotopyFactor, hlt, hne, ↓reduceDIte, ↓reduceIte]
            rw [← LinearMap.comp_assoc, castCochain_comp_harmProj, LinearMap.comp_assoc,
              castCochain_comp]
          · by_cases heq : j = i
            · subst heq
              simp only [diffFactor, homotopyFactor, lt_irrefl, ↓reduceDIte, ↓reduceIte,
                castCochain_rfl, LinearMap.id_comp]
              apply LinearMap.ext; intro φ
              simp only [LinearMap.comp_apply]
              have hinner : ∀ (n' : ℕ) (hn' : n' = x.deg j - 1)
                  (h1 : Function.update (Function.update x.deg j (x.deg j - 1)) j
                    (Function.update x.deg j (x.deg j - 1) j + 1) j = n' + 1)
                  (ψ : (Fin (Function.update (Function.update x.deg j (x.deg j - 1)) j
                    (Function.update x.deg j (x.deg j - 1) j + 1) j) → H) → k),
                  castCochain k H (by omega : x.deg j - 1 + 1 = x.deg j)
                    (cochainD k H (x.deg j - 1)
                      (castCochain k H (by simp [hn'])
                        (cochainHomotopy k H n' (castCochain k H h1 ψ)))) =
                  castCochain k H (by omega : x.deg j - 1 + 1 = x.deg j)
                    (cochainD k H (x.deg j - 1)
                      (cochainHomotopy k H (x.deg j - 1)
                        (castCochain k H (by omega : x.deg j = x.deg j - 1 + 1)
                          (castCochain k H (congrFun hai_eq j) ψ)))) := by
                rintro _ rfl h1 ψ; rfl
              exact hinner (Function.update x.deg j (x.deg j - 1) j) (by simp) (by simp) φ
            · simp only [diffFactor, homotopyFactor, hlt, heq, ↓reduceDIte, ↓reduceIte,
                LinearMap.id_comp, castCochain_comp]
        rw [hds_eq]
        symm
        exact congrFun (tensorOp_add_at k H i _ _ _
          (by
            simp only [lt_irrefl, ↓reduceIte]
            apply LinearMap.ext; intro φ
            simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.add_apply,
              LinearMap.comp_apply]
            have hstep : ∀ (n : ℕ) (hn : x.deg i = n + 1) (ψ : (Fin (x.deg i) → H) → k),
                castCochain k H hn.symm
                  (cochainD k H n (cochainHomotopy k H n (castCochain k H hn ψ))) +
                cochainHomotopy k H (x.deg i) (cochainD k H (x.deg i) ψ) =
                ψ - harmProj k H (x.deg i) ψ := by
              rintro n hn ψ
              have hcast : ∀ (m' : ℕ) (hm' : m' = n + 1) (u : (Fin m' → H) → k),
                  castCochain k H hm'.symm
                    (cochainD k H n (cochainHomotopy k H n (castCochain k H hm' u))) +
                  cochainHomotopy k H m' (cochainD k H m' u) =
                  u - harmProj k H m' u := by
                rintro _ rfl u; exact cochainD_homotopy_add_homotopy_d k H n u
              exact hcast (x.deg i) hn ψ
            exact (hstep (x.deg i - 1) (by omega) φ).symm)
          (fun j hj ↦ by simp [hj]) (fun j hj ↦ by simp [hj])
          (barSlice k H f x.deg x.sum_deg)) x.tuple
      · rw [dite_eq_right_of_eq_false (eq_false hi0), zero_add]
        have hx0i : x.deg i = 0 := by omega
        have heqL : (fun j ↦ if j < i then harmProj k H (x.deg j)
              else if j = i then (cochainHomotopy k H (x.deg j)).comp (cochainD k H (x.deg j))
              else LinearMap.id) =
            (fun j ↦ if j < i then harmProj k H (x.deg j)
              else if j = i then LinearMap.id - harmProj k H (x.deg j)
              else LinearMap.id) := by
          funext j
          by_cases hlt : j < i
          · simp [hlt]
          · by_cases heq : j = i
            · subst heq; simp only [lt_irrefl, ↓reduceIte]
              apply LinearMap.ext; intro φ
              have h0 : ∀ (m' : ℕ) (hm' : m' = 0) (u : (Fin m' → H) → k),
                  cochainHomotopy k H m' (cochainD k H m' u) = u - harmProj k H m' u := by
                rintro _ rfl u; exact cochainHomotopy_cochainD_zero k H u
              exact h0 (x.deg j) hx0i φ
            · simp [hlt, heq]
        rw [heqL]
    · -- Off-diagonal terms `l ≠ i`: cancel or vanish!
      intro l _ hli
      rcases lt_or_gt_of_ne hli with hlt | hgt
      · -- Case `l < i`: both terms vanish (`d_l ∘ P_l = 0` and `P_l ∘ d_l = 0`)
        have h1 : (if hl : 0 < x.deg l then
              (zSign (degPrefix x.deg l) : k) *
                (zSign (degPrefix (Function.update x.deg l (x.deg l - 1)) i) : k) *
                tensorOp k H
                  (fun j ↦ (diffFactor k H x.deg l hl j).comp
                    (homotopyFactor k H (Function.update x.deg l (x.deg l - 1)) i j))
                  (barSlice k H f
                    (Function.update (Function.update x.deg l (x.deg l - 1)) i
                      (Function.update x.deg l (x.deg l - 1) i + 1))
                    (sum_update_add_one _ (sum_update_sub_one x.deg x.sum_deg l hl) i))
                  x.tuple
            else 0) = 0 := by
          split_ifs with hl
          · rw [tensorOp_eq_zero_of_factor_zero k H _ l (by
              simp only [diffFactor, homotopyFactor, hlt, ↓reduceDIte]
              apply LinearMap.ext; intro φ
              simp only [LinearMap.comp_apply, LinearMap.zero_apply]
              have hswap := LinearMap.ext_iff.1
                (castCochain_comp_harmProj k H
                  (Function.update_self l (x.deg l - 1) x.deg))
                (castCochain k H (Function.update_of_ne (ne_of_lt hlt) _ _) φ)
              simp only [LinearMap.comp_apply] at hswap
              rw [hswap, cochainD_harmProj, map_zero])]
            simp
          · rfl
        have h2 : (if hl : 0 < Function.update x.deg i (x.deg i + 1) l then
              (zSign (degPrefix x.deg i) : k) *
                (zSign (degPrefix (Function.update x.deg i (x.deg i + 1)) l) : k) *
                tensorOp k H
                  (fun j ↦ (homotopyFactor k H x.deg i j).comp
                    (diffFactor k H (Function.update x.deg i (x.deg i + 1)) l hl j))
                  (barSlice k H f
                    (Function.update (Function.update x.deg i (x.deg i + 1)) l
                      (Function.update x.deg i (x.deg i + 1) l - 1))
                    (sum_update_sub_one _ (sum_update_add_one x.deg x.sum_deg i) l hl))
                  x.tuple
            else 0) = 0 := by
          split_ifs with hl
          · rw [tensorOp_eq_zero_of_factor_zero k H _ l (by
              simp only [homotopyFactor, diffFactor, hlt, ↓reduceDIte]
              apply LinearMap.ext; intro φ
              simp only [LinearMap.comp_apply, LinearMap.zero_apply]
              have hbl_eq : Function.update x.deg i (x.deg i + 1) l - 1 + 1 = x.deg l := by
                have := hl; rw [Function.update_of_ne hli] at this ⊢; omega
              have hswap := LinearMap.ext_iff.1
                (castCochain_comp_harmProj k H hbl_eq).symm
                (cochainD k H (Function.update x.deg i (x.deg i + 1) l - 1)
                  (castCochain k H (by simp) φ))
              simp only [LinearMap.comp_apply] at hswap
              have hcc : castCochain k H (Function.update_of_ne (ne_of_lt hlt) _ _)
                  (castCochain k H (by omega :
                    Function.update x.deg i (x.deg i + 1) l - 1 + 1 =
                      Function.update x.deg i (x.deg i + 1) l)
                    (cochainD k H (Function.update x.deg i (x.deg i + 1) l - 1)
                      (castCochain k H (by simp) φ))) =
                  castCochain k H hbl_eq
                    (cochainD k H (Function.update x.deg i (x.deg i + 1) l - 1)
                      (castCochain k H (by simp) φ)) := rfl
              rw [hcc, hswap, harmProj_cochainD, map_zero])]
            simp
          · rfl
        rw [h1, h2, add_zero]
      · -- Case `i < l`: exact opposite signs and identical operators!
        have hbl : Function.update x.deg i (x.deg i + 1) l = x.deg l :=
          Function.update_of_ne hli _ _
        by_cases hl : 0 < x.deg l
        · have hl' : 0 < Function.update x.deg i (x.deg i + 1) l := by rw [hbl]; exact hl
          rw [dite_eq_left_of_eq_true (eq_true hl), dite_eq_left_of_eq_true (eq_true hl')]
          have hpre1 : degPrefix (Function.update x.deg l (x.deg l - 1)) i = degPrefix x.deg i :=
            degPrefix_update_of_le x.deg (le_of_lt hgt) _
          have hpre2 : degPrefix (Function.update x.deg i (x.deg i + 1)) l =
              degPrefix x.deg l + 1 := by
            simp_rw [degPrefix_eq_sum]
            have hmem : i ∈ Finset.univ.filter (· < l) :=
              Finset.mem_filter.2 ⟨Finset.mem_univ _, hgt⟩
            rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem,
              Function.update_self]
            have hrest : ∑ j ∈ (Finset.univ.filter (· < l)).erase i,
                Function.update x.deg i (x.deg i + 1) j =
                ∑ j ∈ (Finset.univ.filter (· < l)).erase i, x.deg j :=
              Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
            rw [hrest]; omega
          rw [hpre1, hpre2, zSign_add_one_cast]
          have hdeg_eq :
              Function.update (Function.update x.deg l (x.deg l - 1)) i
                (Function.update x.deg l (x.deg l - 1) i + 1) =
              Function.update (Function.update x.deg i (x.deg i + 1)) l
                (Function.update x.deg i (x.deg i + 1) l - 1) := by
            funext j
            by_cases hji : j = i
            · subst hji; simp [Ne.symm hli]
            · by_cases hjl : j = l
              · subst hjl; simp [hli]
              · simp [hji, hjl]
          have hop_eq :
              tensorOp k H
                (fun j ↦ (diffFactor k H x.deg l hl j).comp
                  (homotopyFactor k H (Function.update x.deg l (x.deg l - 1)) i j))
                (barSlice k H f
                  (Function.update (Function.update x.deg l (x.deg l - 1)) i
                    (Function.update x.deg l (x.deg l - 1) i + 1))
                  (sum_update_add_one _ (sum_update_sub_one x.deg x.sum_deg l hl) i))
                x.tuple =
              tensorOp k H
                (fun j ↦ (homotopyFactor k H x.deg i j).comp
                  (diffFactor k H (Function.update x.deg i (x.deg i + 1)) l hl' j))
                (barSlice k H f
                  (Function.update (Function.update x.deg i (x.deg i + 1)) l
                    (Function.update x.deg i (x.deg i + 1) l - 1))
                  (sum_update_sub_one _ (sum_update_add_one x.deg x.sum_deg i) l hl'))
                x.tuple := by
            refine tensorOp_congr_deg k H f _ _ hdeg_eq _ _ (fun j ↦ ?_) x.tuple
            by_cases hjlt : j < i
            · have hjl : j ≠ l := ne_of_lt (lt_trans hjlt hgt)
              simp only [diffFactor, homotopyFactor, hjlt, hjl, ↓reduceDIte]
              rw [← LinearMap.comp_assoc, castCochain_comp_harmProj, LinearMap.comp_assoc,
                castCochain_comp, LinearMap.comp_assoc, LinearMap.comp_assoc, castCochain_comp,
                castCochain_comp]
            · by_cases hji : j = i
              · subst hji
                have hjl : j ≠ l := ne_of_lt hgt
                simp only [diffFactor, homotopyFactor, lt_irrefl, hjl, ↓reduceDIte,
                  castCochain_rfl, LinearMap.id_comp]
                apply LinearMap.ext; intro φ
                simp only [LinearMap.comp_apply]
                have hinner : ∀ (n' : ℕ) (hn' : n' = x.deg j)
                    (h1 : Function.update (Function.update x.deg l (x.deg l - 1)) j
                      (Function.update x.deg l (x.deg l - 1) j + 1) j = n' + 1)
                    (ψ : (Fin (Function.update (Function.update x.deg l (x.deg l - 1)) j
                      (Function.update x.deg l (x.deg l - 1) j + 1) j) → H) → k),
                    castCochain k H hn'
                      (cochainHomotopy k H n' (castCochain k H h1 ψ)) =
                    cochainHomotopy k H (x.deg j)
                      (castCochain k H (by simp)
                        (castCochain k H (Function.update_of_ne hjl _ _)
                          (castCochain k H (congrFun hdeg_eq j) ψ))) := by
                  rintro _ rfl h1 ψ; rfl
                exact hinner (Function.update x.deg l (x.deg l - 1) j)
                  (Function.update_of_ne hjl _ _) (by simp) φ
              · by_cases hjl : j = l
                · subst hjl
                  have hnotlt : ¬ j < i := hjlt
                  simp only [diffFactor, homotopyFactor, hnotlt, hji, ↓reduceDIte]
                  apply LinearMap.ext; intro φ
                  simp only [LinearMap.comp_apply]
                  have hinner : ∀ (n' : ℕ) (hn' : n' = x.deg j - 1)
                      (h1 : n' + 1 = Function.update x.deg i (x.deg i + 1) j)
                      (h2 : Function.update (Function.update x.deg i (x.deg i + 1)) j
                        (Function.update x.deg i (x.deg i + 1) j - 1) j = n')
                      (ψ : (Fin (Function.update (Function.update x.deg j (x.deg j - 1)) i
                        (Function.update x.deg j (x.deg j - 1) i + 1) j) → H) → k),
                      castCochain k H (by omega : x.deg j - 1 + 1 = x.deg j)
                        (cochainD k H (x.deg j - 1)
                          (castCochain k H (by simp)
                            (castCochain k H (Function.update_of_ne hji _ _) ψ))) =
                      castCochain k H (Function.update_of_ne hji _ _)
                        (castCochain k H h1
                          (cochainD k H n' (castCochain k H h2
                            (castCochain k H (congrFun hdeg_eq j) ψ)))) := by
                    rintro _ rfl h1 h2 ψ; rfl
                  exact hinner (Function.update x.deg i (x.deg i + 1) j - 1)
                    (by rw [hbl]) (by rw [hbl]; omega) (by simp) φ
                · simp only [diffFactor, homotopyFactor, hjlt, hji, hjl, ↓reduceDIte,
                    castCochain_comp]
          rw [hop_eq]; ring
        · have hl' : ¬ 0 < Function.update x.deg i (x.deg i + 1) l := by rw [hbl]; exact hl
          rw [dite_eq_right_of_eq_false (eq_false hl), dite_eq_right_of_eq_false (eq_false hl'),
            add_zero]
    · intro hm; exact absurd (Finset.mem_univ i) hm
  simp_rw [hrow]
  exact sum_prefixProj_sub k H f x

end TensorOps

section GroundAndSharpness

/-- Ground witness for `WreathTensorSplit`: `harmSub (ZMod 2) (Cyc 2) 0` is nontrivial and
`tensorBarProj` is idempotent on `ZMod 2`. -/
theorem ground_and_sharpness_wreathTensorSplit :
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    (0 < Module.finrank (ZMod 2) (harmSub (ZMod 2) (Cyc 2) 0)) ∧
    (∀ f : TensorBarIdx (Cyc 2) 2 0 → ZMod 2,
      tensorBarProj (ZMod 2) (Cyc 2) 2 0 (tensorBarProj (ZMod 2) (Cyc 2) 2 0 f) =
        tensorBarProj (ZMod 2) (Cyc 2) 2 0 f) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨?_, tensorBarProj_idemp (ZMod 2) (Cyc 2) 2 0⟩
  have hne : (harmSub (ZMod 2) (Cyc 2) 0) ≠ ⊥ := by
    intro hbot
    let f₁ : (Fin 0 → Cyc 2) → ZMod 2 := fun _ ↦ 1
    have hcoc : cochainD (ZMod 2) (Cyc 2) 0 f₁ = 0 := by
      funext x; rw [cochainD, inhomogeneousCochains.d_hom_apply]; simp [f₁]; rfl
    have hP : harmProj (ZMod 2) (Cyc 2) 0 f₁ = f₁ := by
      have h0 := cochainHomotopy_cochainD_zero (ZMod 2) (Cyc 2) f₁
      rw [hcoc, map_zero] at h0; exact (sub_eq_zero.1 h0.symm).symm
    have hmem : f₁ ∈ harmSub (ZMod 2) (Cyc 2) 0 := hP ▸ harmProj_mem_harmSub (ZMod 2) (Cyc 2) 0 f₁
    rw [hbot, Submodule.mem_bot] at hmem
    exact one_ne_zero (congrFun hmem Fin.elim0)
  have _ : Nontrivial (harmSub (ZMod 2) (Cyc 2) 0) := Submodule.nontrivial_iff_ne_bot.2 hne
  exact Module.finrank_pos

end GroundAndSharpness

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathTensorSplit
