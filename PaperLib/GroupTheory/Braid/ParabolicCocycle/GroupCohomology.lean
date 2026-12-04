/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Braid.ArtinRepresentation
public import PaperLib.GroupTheory.Braid.ParabolicCocycle.CocycleAction
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# Punctured Sphere Group, Right Group Cohomology, and Artin Pullback Compatibility

This module connects the Dettweiler--Wewers parabolic cocycle quotient `ParabolicQuotient g`
with the first parabolic group cohomology `H¹_p(Π_r, V)` of the `r`-punctured sphere fundamental
group `PuncturedSphereGroup r` and proves compatibility with braid pullback along Artin's
automorphism action. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Punctured sphere fundamental group (`PuncturedSphereGroup r`)**: presents
   `Π_r = ⟨γ_0, …, γ_{r-1} | γ_0 ⋯ γ_{r-1} = 1⟩`, provides `PuncturedSphereGroup.lift`, and
   constructs `puncturedSphereGroupEquivFreeGroup` identifying `PuncturedSphereGroup r` with
   `FreeGroup (Fin (r - 1))` for `1 ≤ r`.
2. **Right-action 1-cocycles and Mathlib bridge**: defines `IsRightCocycle₁`, `RightCocycles₁`,
   `RightCoboundaries₁`, `RightH1`, `RightParabolicCocycles₁`, and `RightParabolicH1` for right
   representations `ρ : G →* (V ≃ₗ[k] V)ᵐᵒᵖ`, characterizes parabolic cocycles via coboundaries on
   cyclic peripheral subgroups `Subgroup.zpowers s`, and establishes linear equivalences
   `rightCocycles₁EquivMathlib` and `rightH1EquivGroupCohomology` identifying `RightH1 ρ` with
   Mathlib's `groupCohomology (Rep.of (leftRepOfRight ρ)) 1`.
3. **Parabolic evaluation isomorphism (`rightParabolicH1EquivParabolicQuotient`)**: constructs the
   linear isomorphism
   `RightParabolicH1 (PuncturedSphereGroup.lift g hg) (Set.range gen) ≃ₗ[k] ParabolicQuotient g`
   sending `[δ]` to `[fun i ↦ δ (gen i)] + E_g` via the affine semidirect group
   `RightAffineGroup`.
4. **Artin automorphism pullback (`artinRightHom`, `artinPuncturedSphereAut`)**: builds
   `artinRightHom r : BraidGroup r →* MulAut (FreeGroup (Fin r))` matching `β_i⁻¹ γ_j β_i`,
   shows it fixes `puncturedSphereRelator r` and descends to `artinPuncturedSphereAut r`, and
   proves that pullback of parabolic cocycles matches `parabolicBraidEquiv` (`\bar{\Phi}`).

## Main definitions

* `TauCeti.BraidGroup.puncturedSphereRelator`, `TauCeti.BraidGroup.PuncturedSphereGroup`,
  `TauCeti.BraidGroup.PuncturedSphereGroup.gen`, `TauCeti.BraidGroup.PuncturedSphereGroup.lift`,
  `TauCeti.BraidGroup.puncturedSphereSuccEquivFreeGroup`,
  `TauCeti.BraidGroup.puncturedSphereGroupEquivFreeGroup`: `r`-punctured sphere group and
  freeness isomorphism for `1 ≤ r`.
* `TauCeti.BraidGroup.IsRightCocycle₁`, `TauCeti.BraidGroup.RightCocycles₁`,
  `TauCeti.BraidGroup.rightCoboundaryLinear`, `TauCeti.BraidGroup.RightCoboundaries₁`,
  `TauCeti.BraidGroup.RightH1`, `TauCeti.BraidGroup.RightParabolicCocycles₁`,
  `TauCeti.BraidGroup.RightParabolicH1`, `TauCeti.BraidGroup.leftRepOfRight`,
  `TauCeti.BraidGroup.rightCocycles₁EquivMathlib`,
  `TauCeti.BraidGroup.rightCocycles₁ToGroupCohomology`,
  `TauCeti.BraidGroup.rightH1EquivGroupCohomology`: right-action group cohomology and
  identification with Mathlib's `groupCohomology · 1`.
* `TauCeti.BraidGroup.RightAffineGroup`, `TauCeti.BraidGroup.liftParabolicCocycle`,
  `TauCeti.BraidGroup.rightParabolicCocycles₁EquivParabolicHSubmodule`,
  `TauCeti.BraidGroup.rightParabolicH1EquivParabolicQuotient`: evaluation isomorphism
  `H¹_p(Π_r, V) ≃ₗ[k] W_g`.
* `TauCeti.BraidGroup.artinRightHom`, `TauCeti.BraidGroup.artinPuncturedSphereAut`,
  `TauCeti.BraidGroup.artinPuncturedSphereHom`, `TauCeti.BraidGroup.pullbackParabolicCocycles₁`,
  `TauCeti.BraidGroup.pullbackParabolicH1`: Artin action on `Π_r` and parabolic cocycle pullback.

## Main results

* `TauCeti.BraidGroup.exists_coboundary_on_zpowers_iff`,
  `TauCeti.BraidGroup.ker_rightCocycles₁ToGroupCohomology`,
  `TauCeti.BraidGroup.surjective_rightCocycles₁ToGroupCohomology`: cyclic parabolic
  characterization and Mathlib `H¹` kernel/surjectivity bridge.
* `TauCeti.BraidGroup.RightAffineGroup.monodromyProd_vec`,
  `TauCeti.BraidGroup.cocycleSum_eval_gen`, `TauCeti.BraidGroup.comap_rightCoboundaries₁_map_eval`:
  lifting right `1`-cocycles via `RightAffineGroup` and coboundary correspondence.
* `TauCeti.BraidGroup.artinRightHom_puncturedSphereRelator`,
  `TauCeti.BraidGroup.lift_comp_artinPuncturedSphereAut`,
  `TauCeti.BraidGroup.eval_pullbackParabolicCocycles₁`,
  `TauCeti.BraidGroup.comap_rightCoboundaries₁_map_pullback`,
  `TauCeti.BraidGroup.rightParabolicH1EquivParabolicQuotient_pullback`: Hurwitz compatibility and
  intertwining of parabolic cocycle pullback with `parabolicBraidEquiv`.

## References

* J. S. Birman, *Braids, Links, and Mapping Class Groups* (1974), Annals of Mathematics Studies 82,
  Chapter 1, ISBN 0-691-08149-2.
* C. A. Weibel, *An Introduction to Homological Algebra* (1994), Cambridge Studies in Advanced
  Mathematics 38, Chapter 6, doi:10.1017/cbo9781139644136, ISBN 0-521-43500-5, MR1269324.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Graduate Texts in Mathematics, Ch. I and Ch. XX,
  doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* [J.-P. Serre, *Topics in Galois theory*][serre-galois] (2008), Research Notes in Mathematics 1,
  ISBN 978-1-56881-412-4, MR2363329.

## Tags

punctured sphere group, group cohomology, parabolic cohomology, braid group, Artin representation
-/

public section

namespace TauCeti.BraidGroup

open PaperLib.GroupTheory.Braid.HurwitzAction

/-! ### 1. The Punctured Sphere Fundamental Group `PuncturedSphereGroup r` -/

section PuncturedSphere

/-- Defining relator `x_0 * x_1 * ⋯ * x_{r-1}` in `FreeGroup (Fin r)` for
`PuncturedSphereGroup r`. -/
@[expose] def puncturedSphereRelator (r : ℕ) : FreeGroup (Fin r) :=
  orderedGenProd r

/-- Definitional formula for `puncturedSphereRelator r`. -/
theorem puncturedSphereRelator_def (r : ℕ) :
    puncturedSphereRelator r = orderedGenProd r := rfl

/-- Fundamental group `Π_r = ⟨γ_0, …, γ_{r-1} | γ_0 ⋯ γ_{r-1} = 1⟩` of the `r`-punctured
sphere. -/
abbrev PuncturedSphereGroup (r : ℕ) : Type :=
  PresentedGroup {puncturedSphereRelator r}

namespace PuncturedSphereGroup

/-- The `i`-th peripheral loop generator `γ_i` of `PuncturedSphereGroup r`. -/
@[expose] def gen {r : ℕ} (i : Fin r) : PuncturedSphereGroup r :=
  PresentedGroup.of i

/-- Definitional formula for `PuncturedSphereGroup.gen i`. -/
theorem gen_def {r : ℕ} (i : Fin r) : gen i = PresentedGroup.of i := rfl

private lemma monodromyProd_freeGroup_of (r : ℕ) :
    monodromyProd (FreeGroup.of : Fin r → FreeGroup (Fin r)) = puncturedSphereRelator r := by
  rw [monodromyProd_def, puncturedSphereRelator_def, orderedGenProd_def, List.ofFn_eq_map]

/-- The ordered monodromy product of the generators `gen i` in `PuncturedSphereGroup r` is `1`. -/
@[simp]
theorem monodromyProd_gen (r : ℕ) :
    monodromyProd (gen (r := r)) = 1 := by
  have hmap := map_monodromyProd (PresentedGroup.mk {puncturedSphereRelator r})
    (FreeGroup.of : Fin r → FreeGroup (Fin r))
  have hgen : (PresentedGroup.mk {puncturedSphereRelator r} ∘ FreeGroup.of) = gen (r := r) := rfl
  rw [hgen, monodromyProd_freeGroup_of] at hmap
  rw [← hmap]
  exact PresentedGroup.one_of_mem (Set.mem_singleton _)

/-- Universal property of `PuncturedSphereGroup r`: any `r`-tuple `g : Fin r → G` with
`monodromyProd g = 1` defines a group homomorphism `PuncturedSphereGroup r →* G`. -/
@[expose] def lift {r : ℕ} {G : Type*} [Group G] (g : Fin r → G) (hg : monodromyProd g = 1) :
    PuncturedSphereGroup r →* G :=
  PresentedGroup.toGroup (f := g) <| by
    rintro _ rfl
    have hmap := map_monodromyProd (FreeGroup.lift g) (FreeGroup.of : Fin r → FreeGroup (Fin r))
    have hcomp : FreeGroup.lift g ∘ (FreeGroup.of : Fin r → FreeGroup (Fin r)) = g := by
      ext i; simp
    rw [hcomp, monodromyProd_freeGroup_of] at hmap
    rw [hmap, hg]

/-- Evaluating `PuncturedSphereGroup.lift g hg` at `gen i` gives `g i`. -/
@[simp, grind =]
theorem lift_gen {r : ℕ} {G : Type*} [Group G] (g : Fin r → G) (hg : monodromyProd g = 1)
    (i : Fin r) :
    lift g hg (gen i) = g i :=
  PresentedGroup.toGroup.of _

/-- Two homomorphisms out of `PuncturedSphereGroup r` are equal if they agree on all `gen i`. -/
@[ext]
theorem hom_ext {r : ℕ} {G : Type*} [Group G] {φ ψ : PuncturedSphereGroup r →* G}
    (h : ∀ i : Fin r, φ (gen i) = ψ (gen i)) : φ = ψ :=
  PresentedGroup.ext h

/-- The generators `gen i` generate `PuncturedSphereGroup r`. -/
@[simp]
theorem closure_range_gen (r : ℕ) :
    Subgroup.closure (Set.range (gen (r := r))) = ⊤ :=
  PresentedGroup.closure_range_of _

end PuncturedSphereGroup

/-- For `m : ℕ`, `PuncturedSphereGroup (m + 1)` is isomorphic to `FreeGroup (Fin m)` by sending
the first `m` generators to `FreeGroup.of i` and the last generator to `(orderedGenProd m)⁻¹`. -/
@[expose] def puncturedSphereSuccEquivFreeGroup (m : ℕ) :
    PuncturedSphereGroup (m + 1) ≃* FreeGroup (Fin m) := by
  let f : Fin (m + 1) → FreeGroup (Fin m) :=
    Fin.snoc (fun i : Fin m ↦ FreeGroup.of i) (orderedGenProd m)⁻¹
  have hf : monodromyProd f = 1 := by
    rw [monodromyProd_snoc]
    have hprod : monodromyProd (fun i : Fin m ↦ FreeGroup.of i) = orderedGenProd m := by
      rw [monodromyProd_def, orderedGenProd_def, List.ofFn_eq_map]
    rw [hprod, mul_inv_cancel]
  let toFree : PuncturedSphereGroup (m + 1) →* FreeGroup (Fin m) :=
    PuncturedSphereGroup.lift f hf
  let fromFree : FreeGroup (Fin m) →* PuncturedSphereGroup (m + 1) :=
    FreeGroup.lift fun i : Fin m ↦ PuncturedSphereGroup.gen i.castSucc
  refine MonoidHom.toMulEquiv toFree fromFree ?_ ?_
  · apply PuncturedSphereGroup.hom_ext
    intro k
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · simp only [MonoidHom.comp_apply, MonoidHom.id_apply, toFree, PuncturedSphereGroup.lift_gen,
        f, Fin.snoc_last, map_inv]
      have hmap : fromFree (orderedGenProd m) =
          monodromyProd (fun i : Fin m ↦ PuncturedSphereGroup.gen i.castSucc) := by
        rw [orderedGenProd_def, map_list_prod, List.map_map, monodromyProd_def, List.ofFn_eq_map]
        rfl
      rw [hmap]
      have htot := PuncturedSphereGroup.monodromyProd_gen (m + 1)
      rw [monodromyProd_def, List.ofFn_succ', List.prod_concat, ← monodromyProd_def] at htot
      exact inv_eq_of_mul_eq_one_right htot
    · simp [toFree, fromFree, f, Fin.snoc_castSucc]
  · ext i
    simp [toFree, fromFree, f, Fin.snoc_castSucc]

/-- For `1 ≤ r`, `PuncturedSphereGroup r` is isomorphic to the free group on `r - 1`
generators `FreeGroup (Fin (r - 1))`. -/
@[expose] def puncturedSphereGroupEquivFreeGroup {r : ℕ} (hr : 1 ≤ r) :
    PuncturedSphereGroup r ≃* FreeGroup (Fin (r - 1)) := by
  cases r with
  | zero => exact absurd hr (by decide)
  | succ m => exact puncturedSphereSuccEquivFreeGroup m

end PuncturedSphere

/-! ### 2. Right-Action 1-Cocycles, Parabolic Cohomology, and Mathlib Bridge -/

section RightCohomology

variable {G k V : Type*} [Group G] [Ring k] [AddCommGroup V] [Module k V]

/-- Predicate characterizing right-action `1`-cocycles (crossed homomorphisms)
`δ : G → V` for `ρ : G →* (V ≃ₗ[k] V)ᵐᵒᵖ`:
`δ (x * y) = rightAct (ρ y) (δ x) + δ y`. -/
@[expose] def IsRightCocycle₁ (ρ : G →* (V ≃ₗ[k] V)ᵐᵒᵖ) (δ : G → V) : Prop :=
  ∀ x y : G, δ (x * y) = rightAct (ρ y) (δ x) + δ y

/-- Definitional characterization of `IsRightCocycle₁`. -/
theorem isRightCocycle₁_def (ρ : G →* (V ≃ₗ[k] V)ᵐᵒᵖ) (δ : G → V) :
    IsRightCocycle₁ ρ δ ↔ ∀ x y : G, δ (x * y) = rightAct (ρ y) (δ x) + δ y := Iff.rfl

/-- Every right `1`-cocycle vanishes at `1`. -/
theorem IsRightCocycle₁.map_one {ρ : G →* (V ≃ₗ[k] V)ᵐᵒᵖ} {δ : G → V}
    (hδ : IsRightCocycle₁ ρ δ) : δ 1 = 0 := by
  have h := hδ 1 1
  rw [mul_one, _root_.map_one, rightAct_one] at h
  exact left_eq_add.mp h

/-- Value of a right `1`-cocycle on an inverse `x⁻¹`. -/
theorem IsRightCocycle₁.map_inv {ρ : G →* (V ≃ₗ[k] V)ᵐᵒᵖ} {δ : G → V}
    (hδ : IsRightCocycle₁ ρ δ) (x : G) :
    δ x⁻¹ = -rightAct (ρ x⁻¹) (δ x) := by
  have h := hδ x x⁻¹
  rw [mul_inv_cancel, IsRightCocycle₁.map_one hδ] at h
  exact eq_neg_of_add_eq_zero_right h.symm

/-- Value of a right `1`-cocycle on a conjugate `y⁻¹ * x * y`. -/
theorem IsRightCocycle₁.map_conj {ρ : G →* (V ≃ₗ[k] V)ᵐᵒᵖ} {δ : G → V}
    (hδ : IsRightCocycle₁ ρ δ) (x y : G) :
    δ (y⁻¹ * x * y) =
      rightAct (ρ y) (δ x) + δ y - rightAct (ρ (y⁻¹ * x * y)) (δ y) := by
  have hmul : y * (y⁻¹ * x * y) = x * y := by simp [mul_assoc]
  have h1 := hδ y (y⁻¹ * x * y)
  have h2 := hδ x y
  rw [hmul, h2] at h1
  rw [eq_sub_iff_add_eq, add_comm (δ (y⁻¹ * x * y))]
  exact h1.symm

/-- Two right `1`-cocycles agreeing on a generating set `S` with `Subgroup.closure S = ⊤`
are equal. -/
theorem IsRightCocycle₁.ext_of_closure_eq_top {ρ : G →* (V ≃ₗ[k] V)ᵐᵒᵖ} {δ₁ δ₂ : G → V}
    (h₁ : IsRightCocycle₁ ρ δ₁) (h₂ : IsRightCocycle₁ ρ δ₂) {S : Set G}
    (hS : Subgroup.closure S = ⊤) (heq : ∀ s ∈ S, δ₁ s = δ₂ s) : δ₁ = δ₂ := by
  let H : Subgroup G :=
    { carrier := {x | δ₁ x = δ₂ x}
      one_mem' := h₁.map_one.trans h₂.map_one.symm
      mul_mem' := fun {x y} hx hy ↦ by
        change δ₁ (x * y) = δ₂ (x * y)
        rw [h₁ x y, h₂ x y, hx, hy]
      inv_mem' := fun {x} hx ↦ by
        change δ₁ x⁻¹ = δ₂ x⁻¹
        rw [h₁.map_inv, h₂.map_inv, hx] }
  have hle : (⊤ : Subgroup G) ≤ H := hS ▸ Subgroup.closure_le H |>.mpr heq
  ext x
  exact hle (Subgroup.mem_top x)

/-- The `k`-submodule `Z¹(G, V)` of right `1`-cocycles for `ρ : G →* (V ≃ₗ[k] V)ᵐᵒᵖ`. -/
@[expose] def RightCocycles₁ (ρ : G →* (V ≃ₗ[k] V)ᵐᵒᵖ) : Submodule k (G → V) where
  carrier := {δ | IsRightCocycle₁ ρ δ}
  zero_mem' x y := by simp
  add_mem' {δ₁ δ₂} h₁ h₂ x y := by
    simp only [Pi.add_apply, h₁ x y, h₂ x y, rightAct_add]
    abel
  smul_mem' c {δ} hδ x y := by
    simp only [Pi.smul_apply, hδ x y, rightAct_smul, smul_add]

/-- Membership criterion for `RightCocycles₁ ρ`. -/
@[simp, grind =]
theorem mem_rightCocycles₁ {ρ : G →* (V ≃ₗ[k] V)ᵐᵒᵖ} {δ : G → V} :
    δ ∈ RightCocycles₁ ρ ↔ IsRightCocycle₁ ρ δ := Iff.rfl

/-- Principal coboundary linear map `V →ₗ[k] RightCocycles₁ ρ` sending
`w ↦ (x ↦ rightAct (ρ x) w - w)`. -/
@[expose] def rightCoboundaryLinear (ρ : G →* (V ≃ₗ[k] V)ᵐᵒᵖ) : V →ₗ[k] RightCocycles₁ ρ where
  toFun w := ⟨fun x ↦ rightAct (ρ x) w - w, fun x y ↦ by
    simp only [map_mul, rightAct_sub, rightAct_mul]
    abel⟩
  map_add' u v := Subtype.ext <| funext fun x ↦ by
    simp only [Submodule.coe_add, Pi.add_apply, rightAct_add]
    abel
  map_smul' c v := Subtype.ext <| funext fun x ↦ by
    simp only [RingHom.id_apply, SetLike.val_smul, Pi.smul_apply, rightAct_smul, smul_sub]

/-- Applying `rightCoboundaryLinear ρ w` at `x : G` gives `rightAct (ρ x) w - w`. -/
@[simp, grind =]
theorem rightCoboundaryLinear_apply (ρ : G →* (V ≃ₗ[k] V)ᵐᵒᵖ) (w : V) (x : G) :
    (rightCoboundaryLinear ρ w).1 x = rightAct (ρ x) w - w := rfl

/-- The submodule `B¹(G, V)` of right `1`-coboundaries inside `RightCocycles₁ ρ`. -/
@[expose] def RightCoboundaries₁ (ρ : G →* (V ≃ₗ[k] V)ᵐᵒᵖ) : Submodule k (RightCocycles₁ ρ) :=
  LinearMap.range (rightCoboundaryLinear ρ)

/-- Membership criterion for `RightCoboundaries₁ ρ`. -/
@[simp, grind =]
theorem mem_rightCoboundaries₁ {ρ : G →* (V ≃ₗ[k] V)ᵐᵒᵖ} {δ : RightCocycles₁ ρ} :
    δ ∈ RightCoboundaries₁ ρ ↔ ∃ w : V, ∀ x : G, rightAct (ρ x) w - w = δ.1 x := by
  simp only [RightCoboundaries₁, LinearMap.mem_range, Subtype.ext_iff, funext_iff,
    rightCoboundaryLinear_apply]

/-- First right-action group cohomology `H¹(G, V) = Z¹(G, V) / B¹(G, V)`. -/
abbrev RightH1 (ρ : G →* (V ≃ₗ[k] V)ᵐᵒᵖ) :=
  RightCocycles₁ ρ ⧸ RightCoboundaries₁ ρ

/-- A right `1`-cocycle `δ` restricts to a coboundary on the cyclic subgroup `Subgroup.zpowers s`
if and only if `δ s` lies in `LinearMap.range (rightActLinear (ρ s) - LinearMap.id)`. -/
theorem exists_coboundary_on_zpowers_iff {ρ : G →* (V ≃ₗ[k] V)ᵐᵒᵖ} {δ : G → V}
    (hδ : IsRightCocycle₁ ρ δ) (s : G) :
    (∃ w : V, ∀ x ∈ Subgroup.zpowers s, δ x = rightAct (ρ x) w - w) ↔
      δ s ∈ LinearMap.range (rightActLinear (ρ s) - LinearMap.id) := by
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w, ?_⟩
    simpa [rightActLinear_apply] using (hw s (Subgroup.mem_zpowers s)).symm
  · rintro ⟨w, hw⟩
    refine ⟨w, fun x hx ↦ ?_⟩
    let δ' : Subgroup.zpowers s → V := fun z ↦ δ z.1
    let δw : Subgroup.zpowers s → V := fun z ↦ rightAct (ρ z.1) w - w
    have hδ' : IsRightCocycle₁ (ρ.comp (Subgroup.zpowers s).subtype) δ' :=
      fun a b ↦ hδ a.1 b.1
    have hδw : IsRightCocycle₁ (ρ.comp (Subgroup.zpowers s).subtype) δw :=
      fun a b ↦ by simp only [δw, MonoidHom.comp_apply, Subgroup.coe_subtype, Subgroup.coe_mul,
        map_mul, rightAct_sub, rightAct_mul]; abel
    have hgen :
        Subgroup.closure ({⟨s, Subgroup.mem_zpowers s⟩} : Set (Subgroup.zpowers s)) = ⊤ := by
      rw [eq_top_iff]
      rintro ⟨x, ⟨n, rfl⟩⟩ _
      have hzpow : (⟨s ^ n, Subgroup.mem_zpowers_iff.mpr ⟨n, rfl⟩⟩ : Subgroup.zpowers s) =
          ⟨s, Subgroup.mem_zpowers s⟩ ^ n := Subtype.ext rfl
      rw [hzpow]
      exact Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_singleton _)) n
    have heq := hδ'.ext_of_closure_eq_top hδw hgen (by
      rintro z rfl
      exact hw.symm)
    exact congrFun heq ⟨x, hx⟩

/-- The `k`-submodule `Z¹_p(G, V)` of parabolic right `1`-cocycles relative to a peripheral set
`S : Set G`: cocycles whose values at every `s ∈ S` lie in `range (rightActLinear (ρ s) - id)`
(equivalently, coboundaries on each cyclic peripheral subgroup `Subgroup.zpowers s`). -/
@[expose] def RightParabolicCocycles₁ (ρ : G →* (V ≃ₗ[k] V)ᵐᵒᵖ) (S : Set G) :
    Submodule k (RightCocycles₁ ρ) where
  carrier := {δ | ∀ s ∈ S, δ.1 s ∈ LinearMap.range (rightActLinear (ρ s) - LinearMap.id)}
  zero_mem' _ _ := zero_mem _
  add_mem' h₁ h₂ s hs := add_mem (h₁ s hs) (h₂ s hs)
  smul_mem' c _ hδ s hs := Submodule.smul_mem _ c (hδ s hs)

/-- Membership criterion for `RightParabolicCocycles₁ ρ S`. -/
@[simp, grind =]
theorem mem_rightParabolicCocycles₁ {ρ : G →* (V ≃ₗ[k] V)ᵐᵒᵖ} {S : Set G}
    {δ : RightCocycles₁ ρ} :
    δ ∈ RightParabolicCocycles₁ ρ S ↔
      ∀ s ∈ S, δ.1 s ∈ LinearMap.range (rightActLinear (ρ s) - LinearMap.id) := Iff.rfl

/-- Every coboundary in `RightCoboundaries₁ ρ` is parabolic with respect to any set `S`. -/
theorem rightCoboundaries₁_le_rightParabolicCocycles₁ (ρ : G →* (V ≃ₗ[k] V)ᵐᵒᵖ) (S : Set G) :
    RightCoboundaries₁ ρ ≤ RightParabolicCocycles₁ ρ S := by
  rintro δ hδ s _
  rw [mem_rightCoboundaries₁] at hδ
  rcases hδ with ⟨w, hw⟩
  exact ⟨w, hw s⟩

/-- First parabolic right-action group cohomology `H¹_p(G, V) = Z¹_p(G, V) / B¹(G, V)`. -/
abbrev RightParabolicH1 (ρ : G →* (V ≃ₗ[k] V)ᵐᵒᵖ) (S : Set G) :=
  RightParabolicCocycles₁ ρ S ⧸
    (RightCoboundaries₁ ρ).comap (RightParabolicCocycles₁ ρ S).subtype

/-- Canonical left `k`-linear `G`-representation associated to a right representation
`ρ : G →* (V ≃ₗ[k] V)ᵐᵒᵖ`, defined by `g ↦ (ρ g⁻¹).unop.toLinearMap`. -/
@[expose] def leftRepOfRight (ρ : G →* (V ≃ₗ[k] V)ᵐᵒᵖ) : Representation k G V where
  toFun g := rightActLinear (ρ g⁻¹)
  map_one' := by
    rw [inv_one, map_one, rightActLinear_one]
    rfl
  map_mul' g₁ g₂ := by
    rw [mul_inv_rev, map_mul, rightActLinear_mul]
    rfl

/-- Evaluating `leftRepOfRight ρ g v` gives `rightAct (ρ g⁻¹) v`. -/
@[simp, grind =]
theorem leftRepOfRight_apply (ρ : G →* (V ≃ₗ[k] V)ᵐᵒᵖ) (g : G) (v : V) :
    leftRepOfRight ρ g v = rightAct (ρ g⁻¹) v := rfl

end RightCohomology

section MathlibCohomologyBridge

universe u

variable {k G V : Type u} [CommRing k] [Group G] [AddCommGroup V] [Module k V]

/-- Linear equivalence identifying right `1`-cocycles `RightCocycles₁ ρ` with Mathlib's
`groupCohomology.cocycles₁ (Rep.of (leftRepOfRight ρ))` via `δ ↦ (g ↦ δ g⁻¹)`. -/
@[expose] def rightCocycles₁EquivMathlib (ρ : G →* (V ≃ₗ[k] V)ᵐᵒᵖ) :
    RightCocycles₁ ρ ≃ₗ[k] groupCohomology.cocycles₁ (Rep.of (leftRepOfRight ρ)) where
  toFun δ := ⟨fun g ↦ δ.1 g⁻¹, by
    rw [groupCohomology.mem_cocycles₁_iff]
    intro g h
    change δ.1 (g * h)⁻¹ = rightAct (ρ g⁻¹) (δ.1 h⁻¹) + δ.1 g⁻¹
    rw [mul_inv_rev, δ.2 h⁻¹ g⁻¹]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨fun g ↦ f.1 g⁻¹, fun x y ↦ by
    have hf := (groupCohomology.mem_cocycles₁_iff _).mp f.2 y⁻¹ x⁻¹
    change f.1 (y⁻¹ * x⁻¹) = rightAct (ρ y⁻¹⁻¹) (f.1 x⁻¹) + f.1 y⁻¹ at hf
    simpa [mul_inv_rev] using hf⟩
  left_inv δ := Subtype.ext <| funext fun g ↦ by simp
  right_inv f := Subtype.ext <| funext fun g ↦ by simp

/-- Applying `rightCocycles₁EquivMathlib ρ δ` at `g` evaluates `δ.1 g⁻¹`. -/
@[simp, grind =]
theorem rightCocycles₁EquivMathlib_apply (ρ : G →* (V ≃ₗ[k] V)ᵐᵒᵖ) (δ : RightCocycles₁ ρ) (g : G) :
    (rightCocycles₁EquivMathlib ρ δ).1 g = δ.1 g⁻¹ := rfl

/-- Composite linear map from `RightCocycles₁ ρ` to Mathlib's
`groupCohomology.H1 (Rep.of (leftRepOfRight ρ))`. -/
@[expose] noncomputable def rightCocycles₁ToGroupCohomology (ρ : G →* (V ≃ₗ[k] V)ᵐᵒᵖ) :
    RightCocycles₁ ρ →ₗ[k] groupCohomology.H1 (Rep.of (leftRepOfRight ρ)) :=
  (groupCohomology.H1π (Rep.of (leftRepOfRight ρ))).hom.comp
    (rightCocycles₁EquivMathlib ρ).toLinearMap

/-- Kernel of `rightCocycles₁ToGroupCohomology ρ` equals `RightCoboundaries₁ ρ`. -/
theorem ker_rightCocycles₁ToGroupCohomology (ρ : G →* (V ≃ₗ[k] V)ᵐᵒᵖ) :
    LinearMap.ker (rightCocycles₁ToGroupCohomology ρ) = RightCoboundaries₁ ρ := by
  ext δ
  rw [LinearMap.mem_ker, rightCocycles₁ToGroupCohomology, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap]
  change groupCohomology.H1π (Rep.of (leftRepOfRight ρ)) (rightCocycles₁EquivMathlib ρ δ) = 0 ↔ _
  rw [groupCohomology.H1π_eq_zero_iff, mem_rightCoboundaries₁, groupCohomology.coboundaries₁,
    LinearMap.mem_range]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w, fun x ↦ ?_⟩
    have hx := congrFun hw x⁻¹
    change rightAct (ρ x⁻¹⁻¹) w - w = δ.1 x⁻¹⁻¹ at hx
    simpa using hx
  · rintro ⟨w, hw⟩
    refine ⟨w, funext fun g ↦ ?_⟩
    change rightAct (ρ g⁻¹) w - w = δ.1 g⁻¹
    exact hw g⁻¹

/-- `rightCocycles₁ToGroupCohomology ρ` is surjective onto
`groupCohomology.H1 (Rep.of (leftRepOfRight ρ))`. -/
theorem surjective_rightCocycles₁ToGroupCohomology (ρ : G →* (V ≃ₗ[k] V)ᵐᵒᵖ) :
    Function.Surjective (rightCocycles₁ToGroupCohomology ρ) := by
  intro x
  refine groupCohomology.H1_induction_on x fun f ↦ ?_
  refine ⟨(rightCocycles₁EquivMathlib ρ).symm f, ?_⟩
  simp [rightCocycles₁ToGroupCohomology]

/-- Linear equivalence identifying `RightH1 ρ` with Mathlib's first group cohomology
`groupCohomology.H1 (Rep.of (leftRepOfRight ρ))`. -/
@[expose] noncomputable def rightH1EquivGroupCohomology (ρ : G →* (V ≃ₗ[k] V)ᵐᵒᵖ) :
    RightH1 ρ ≃ₗ[k] groupCohomology.H1 (Rep.of (leftRepOfRight ρ)) :=
  (Submodule.quotEquivOfEq _ _ (ker_rightCocycles₁ToGroupCohomology ρ).symm).trans
    ((rightCocycles₁ToGroupCohomology ρ).quotKerEquivOfSurjective
      (surjective_rightCocycles₁ToGroupCohomology ρ))

end MathlibCohomologyBridge

/-! ### 3. Parabolic Evaluation Isomorphism `H¹_p(Π_r, V) ≃ₗ[k] ParabolicQuotient g` -/

section EvaluationIso

/-- Right-action affine semidirect group `(V ≃ₗ[k] V)ᵐᵒᵖ × V` with multiplication
`(a₁, v₁) * (a₂, v₂) = (a₁ * a₂, rightAct a₂ v₁ + v₂)`, used to lift right `1`-cocycles along
presented-group universal properties. -/
@[ext]
structure RightAffineGroup (k V : Type*) [Ring k] [AddCommGroup V] [Module k V] where
  /-- Linear automorphism component in `(V ≃ₗ[k] V)ᵐᵒᵖ`. -/
  lin : (V ≃ₗ[k] V)ᵐᵒᵖ
  /-- Translation vector component in `V`. -/
  vec : V

variable {r : ℕ} {k V : Type*} [Ring k] [AddCommGroup V] [Module k V]

namespace RightAffineGroup

instance : Group (RightAffineGroup k V) where
  mul p q := ⟨p.lin * q.lin, rightAct q.lin p.vec + q.vec⟩
  one := ⟨1, 0⟩
  inv p := ⟨p.lin⁻¹, -rightAct p.lin⁻¹ p.vec⟩
  mul_assoc p q s := by
    apply RightAffineGroup.ext
    · exact mul_assoc _ _ _
    · change rightAct s.lin (rightAct q.lin p.vec + q.vec) + s.vec =
        rightAct (q.lin * s.lin) p.vec + (rightAct s.lin q.vec + s.vec)
      rw [rightAct_add, rightAct_mul, add_assoc]
  one_mul p := by
    apply RightAffineGroup.ext
    · exact one_mul _
    · change rightAct p.lin 0 + p.vec = p.vec
      rw [rightAct_zero, zero_add]
  mul_one p := by
    apply RightAffineGroup.ext
    · exact mul_one _
    · change rightAct 1 p.vec + 0 = p.vec
      rw [rightAct_one, add_zero]
  inv_mul_cancel p := by
    apply RightAffineGroup.ext
    · exact inv_mul_cancel _
    · change rightAct p.lin (-rightAct p.lin⁻¹ p.vec) + p.vec = 0
      rw [rightAct_neg, rightAct_self_inv, neg_add_cancel]

@[simp]
theorem lin_one : (1 : RightAffineGroup k V).lin = 1 := rfl

@[simp]
theorem vec_one : (1 : RightAffineGroup k V).vec = 0 := rfl

@[simp]
theorem lin_mul (p q : RightAffineGroup k V) : (p * q).lin = p.lin * q.lin := rfl

@[simp]
theorem vec_mul (p q : RightAffineGroup k V) :
    (p * q).vec = rightAct q.lin p.vec + q.vec := rfl

private def projLin : RightAffineGroup k V →* (V ≃ₗ[k] V)ᵐᵒᵖ where
  toFun := RightAffineGroup.lin
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The linear component of `monodromyProd f` in `RightAffineGroup k V`. -/
theorem monodromyProd_lin (f : Fin r → RightAffineGroup k V) :
    (monodromyProd f).lin = monodromyProd (fun i ↦ (f i).lin) :=
  map_monodromyProd projLin f

/-- The vector component of `monodromyProd f` in `RightAffineGroup k V` equals `cocycleSum`. -/
theorem monodromyProd_vec :
    ∀ {r : ℕ} (f : Fin r → RightAffineGroup k V),
      (monodromyProd f).vec = cocycleSum (fun i ↦ (f i).lin) (fun i ↦ (f i).vec)
  | 0, f => by simp [cocycleSum_def]
  | m + 1, f => by
    rw [monodromyProd_succ, vec_mul, monodromyProd_lin,
      monodromyProd_vec (fun i : Fin m ↦ f i.succ)]
    rw [cocycleSum_def, cocycleSum_def, Fin.sum_univ_succ]
    congr 1
    · have hs0 : suffixProd (fun i ↦ (f i).lin) 0 =
          monodromyProd (fun i : Fin m ↦ (f i.succ).lin) := by
        simp [suffixProd_def, monodromyProd_def, List.ofFn_succ]
      rw [hs0]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsi : suffixProd (fun j : Fin m ↦ (f j.succ).lin) i =
          suffixProd (fun j : Fin (m + 1) ↦ (f j).lin) i.succ := by
        simp [suffixProd_def, List.ofFn_succ]
      rw [hsi]

end RightAffineGroup

/-- Evaluating a right `1`-cocycle `δ` on `PuncturedSphereGroup r` at the generators `gen i`
yields a vector with vanishing `cocycleSum`. -/
theorem cocycleSum_eval_gen {g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ} (hg : monodromyProd g = 1)
    (δ : RightCocycles₁ (PuncturedSphereGroup.lift g hg)) :
    cocycleSum g (fun i ↦ δ.1 (PuncturedSphereGroup.gen i)) = 0 := by
  let φ : PuncturedSphereGroup r →* RightAffineGroup k V :=
    { toFun := fun x ↦ ⟨PuncturedSphereGroup.lift g hg x, δ.1 x⟩
      map_one' := RightAffineGroup.ext (map_one _) δ.2.map_one
      map_mul' := fun x y ↦ RightAffineGroup.ext (map_mul _ x y) (δ.2 x y) }
  have h1 : φ (monodromyProd (PuncturedSphereGroup.gen (r := r))) = 1 := by
    rw [PuncturedSphereGroup.monodromyProd_gen, map_one]
  rw [map_monodromyProd] at h1
  have hv := congrArg RightAffineGroup.vec h1
  rw [RightAffineGroup.monodromyProd_vec, RightAffineGroup.vec_one] at hv
  simpa [φ] using hv

private lemma monodromyProd_liftParabolic {g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ} (hg : monodromyProd g = 1)
    (v : parabolicHSubmodule g) :
    monodromyProd (fun i : Fin r ↦ (⟨g i, v.1 i⟩ : RightAffineGroup k V)) = 1 := by
  apply RightAffineGroup.ext
  · rw [RightAffineGroup.monodromyProd_lin, hg, RightAffineGroup.lin_one]
  · rw [RightAffineGroup.monodromyProd_vec, RightAffineGroup.vec_one]
    exact (mem_parabolicHSubmodule.mp v.2).2

private lemma rightAffineGroup_lift_lin {g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ} (hg : monodromyProd g = 1)
    {v : Fin r → V}
    (hf : monodromyProd (fun i : Fin r ↦ (⟨g i, v i⟩ : RightAffineGroup k V)) = 1)
    (x : PuncturedSphereGroup r) :
    (PuncturedSphereGroup.lift (fun i ↦ (⟨g i, v i⟩ : RightAffineGroup k V)) hf x).lin =
      PuncturedSphereGroup.lift g hg x := by
  have heq : RightAffineGroup.projLin.comp
      (PuncturedSphereGroup.lift (fun i ↦ (⟨g i, v i⟩ : RightAffineGroup k V)) hf) =
      PuncturedSphereGroup.lift g hg := by
    apply PuncturedSphereGroup.hom_ext
    intro i
    simp [RightAffineGroup.projLin]
  exact DFunLike.congr_fun heq x

/-- Lift of a parabolic cocycle tuple `v : parabolicHSubmodule g` to a parabolic right `1`-cocycle
on `PuncturedSphereGroup r`. -/
@[expose] def liftParabolicCocycle {g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ} (hg : monodromyProd g = 1)
    (v : parabolicHSubmodule g) :
    RightParabolicCocycles₁ (PuncturedSphereGroup.lift g hg)
      (Set.range (PuncturedSphereGroup.gen (r := r))) :=
  ⟨⟨fun x ↦ (PuncturedSphereGroup.lift (fun i ↦ (⟨g i, v.1 i⟩ : RightAffineGroup k V))
      (by exact monodromyProd_liftParabolic hg v) x).vec, fun x y ↦ by
      dsimp only
      rw [map_mul, RightAffineGroup.vec_mul, rightAffineGroup_lift_lin]⟩, by
    rintro _ ⟨i, rfl⟩
    simp only [PuncturedSphereGroup.lift_gen]
    exact (mem_parabolicImageSubmodule.mp (mem_parabolicHSubmodule.mp v.2).1) i⟩

/-- Evaluating `liftParabolicCocycle hg v` at `gen i` recovers `v.1 i`. -/
@[simp, grind =]
theorem liftParabolicCocycle_apply_gen {g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ} (hg : monodromyProd g = 1)
    (v : parabolicHSubmodule g) (i : Fin r) :
    (liftParabolicCocycle hg v).1.1 (PuncturedSphereGroup.gen i) = v.1 i := by
  simp [liftParabolicCocycle]

/-- Linear equivalence between parabolic right `1`-cocycles on `PuncturedSphereGroup r` and
`parabolicHSubmodule g`, given by evaluation on generators `gen i`. -/
@[expose] def rightParabolicCocycles₁EquivParabolicHSubmodule {g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ}
    (hg : monodromyProd g = 1) :
    RightParabolicCocycles₁ (PuncturedSphereGroup.lift g hg)
        (Set.range (PuncturedSphereGroup.gen (r := r))) ≃ₗ[k]
      parabolicHSubmodule g where
  toFun δ := ⟨fun i ↦ δ.1.1 (PuncturedSphereGroup.gen i), by
    rw [mem_parabolicHSubmodule]
    refine ⟨?_, cocycleSum_eval_gen hg δ.1⟩
    rw [mem_parabolicImageSubmodule]
    intro i
    have hi := δ.2 (PuncturedSphereGroup.gen i) (Set.mem_range_self i)
    rwa [PuncturedSphereGroup.lift_gen, rightActLinear_def] at hi⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun := liftParabolicCocycle hg
  left_inv δ := by
    apply Subtype.ext
    apply Subtype.ext
    refine (liftParabolicCocycle hg _).1.2.ext_of_closure_eq_top δ.1.2
      (PuncturedSphereGroup.closure_range_gen r) ?_
    rintro _ ⟨i, rfl⟩
    exact liftParabolicCocycle_apply_gen hg _ i
  right_inv v := Subtype.ext <| funext fun i ↦ liftParabolicCocycle_apply_gen hg v i

/-- Evaluating `rightParabolicCocycles₁EquivParabolicHSubmodule hg δ` gives the generator tuple
`fun i ↦ δ.1.1 (gen i)`. -/
@[simp, grind =]
theorem rightParabolicCocycles₁EquivParabolicHSubmodule_apply {g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ}
    (hg : monodromyProd g = 1)
    (δ : RightParabolicCocycles₁ (PuncturedSphereGroup.lift g hg)
      (Set.range (PuncturedSphereGroup.gen (r := r))))
    (i : Fin r) :
    (rightParabolicCocycles₁EquivParabolicHSubmodule hg δ).1 i =
      δ.1.1 (PuncturedSphereGroup.gen i) := rfl

/-- Evaluation carries parabolic coboundaries in `Z¹_p(Π_r, V)` onto coboundaries `E_g` inside
`H_g`. -/
theorem comap_rightCoboundaries₁_map_eval {g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ} (hg : monodromyProd g = 1) :
    ((RightCoboundaries₁ (PuncturedSphereGroup.lift g hg)).comap
      (RightParabolicCocycles₁ (PuncturedSphereGroup.lift g hg)
        (Set.range (PuncturedSphereGroup.gen (r := r)))).subtype).map
      (rightParabolicCocycles₁EquivParabolicHSubmodule hg).toLinearMap =
      (parabolicESubmodule g).comap (parabolicHSubmodule g).subtype := by
  ext ⟨v, hv⟩
  simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, LinearEquiv.coe_coe,
    mem_rightCoboundaries₁, mem_parabolicESubmodule]
  constructor
  · rintro ⟨δ, ⟨w, hw⟩, heq⟩
    refine ⟨w, fun i ↦ ?_⟩
    have hi : δ.1.1 (PuncturedSphereGroup.gen i) = v i := by
      simpa using congrFun (congrArg Subtype.val heq) i
    rw [← hi, ← hw (PuncturedSphereGroup.gen i), PuncturedSphereGroup.lift_gen]
  · rintro ⟨w, hw⟩
    refine ⟨⟨rightCoboundaryLinear (PuncturedSphereGroup.lift g hg) w,
      rightCoboundaries₁_le_rightParabolicCocycles₁ _ _ ⟨w, rfl⟩⟩, ⟨w, fun _ ↦ rfl⟩, ?_⟩
    apply Subtype.ext
    ext i
    simp [hw i]

/-- **Evaluation isomorphism** `H¹_p(Π_r, V) ≃ₗ[k] ParabolicQuotient g` sending the class of a
parabolic right `1`-cocycle `δ` to `[fun i ↦ δ (gen i)] + E_g`. -/
@[expose] def rightParabolicH1EquivParabolicQuotient {g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ}
    (hg : monodromyProd g = 1) :
    RightParabolicH1 (PuncturedSphereGroup.lift g hg)
        (Set.range (PuncturedSphereGroup.gen (r := r))) ≃ₗ[k]
      ParabolicQuotient g :=
  Submodule.Quotient.equiv _ _ (rightParabolicCocycles₁EquivParabolicHSubmodule hg)
    (comap_rightCoboundaries₁_map_eval hg)

/-- Applying `rightParabolicH1EquivParabolicQuotient hg` to a quotient class `mk δ`. -/
@[simp, grind =]
theorem rightParabolicH1EquivParabolicQuotient_mk {g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ}
    (hg : monodromyProd g = 1)
    (δ : RightParabolicCocycles₁ (PuncturedSphereGroup.lift g hg)
      (Set.range (PuncturedSphereGroup.gen (r := r)))) :
    rightParabolicH1EquivParabolicQuotient hg (Submodule.Quotient.mk δ) =
      Submodule.Quotient.mk (rightParabolicCocycles₁EquivParabolicHSubmodule hg δ) := rfl

end EvaluationIso

/-! ### 4. Artin Automorphism Action on `Π_r` and Pullback Compatibility -/

section ArtinPullback

/-- Right-convention Artin homomorphism `BraidGroup r →* MulAut (FreeGroup (Fin r))` sending
each generator `sigma i` to `(artinAut i)⁻¹`, so `x_i ↦ x_{i+1}`,
`x_{i+1} ↦ x_{i+1}⁻¹ * x_i * x_{i+1}`, and all other generators are fixed, with composition
`artinRightHom r (b₁ * b₂) w = artinRightHom r b₁ (artinRightHom r b₂ w)`. -/
@[expose] def artinRightHom (r : ℕ) : BraidGroup r →* MulAut (FreeGroup (Fin r)) :=
  lift (fun i ↦ (artinAut i)⁻¹)
    (fun h ↦ by
      have hc := congrArg Inv.inv (artinAut_comm h)
      simpa [mul_inv_rev] using hc.symm)
    (fun h ↦ by
      have hb := congrArg Inv.inv (artinAut_braid h)
      simpa [mul_inv_rev, mul_assoc] using hb)

/-- Definitional formula for `artinRightHom`. -/
theorem artinRightHom_def (r : ℕ) :
    artinRightHom r =
      lift (fun i ↦ (artinAut i)⁻¹)
        (fun h ↦ by
          have hc := congrArg Inv.inv (artinAut_comm h)
          simpa [mul_inv_rev] using hc.symm)
        (fun h ↦ by
          have hb := congrArg Inv.inv (artinAut_braid h)
          simpa [mul_inv_rev, mul_assoc] using hb) := rfl

/-- Evaluating `artinRightHom r` at `sigma i` yields `(artinAut i)⁻¹`. -/
@[simp, grind =]
theorem artinRightHom_sigma {r : ℕ} (i : Fin (r - 1)) :
    artinRightHom r (sigma i) = (artinAut i)⁻¹ := by
  rw [artinRightHom_def, lift_sigma]

/-- Evaluating `artinRightHom r (sigma i)` at `FreeGroup.of (strand i)`. -/
@[grind =]
theorem artinRightHom_sigma_strand {r : ℕ} (i : Fin (r - 1)) :
    artinRightHom r (sigma i) (FreeGroup.of (strand i)) = FreeGroup.of (strandSucc i) := by
  rw [artinRightHom_sigma, MulAut.inv_def, artinAut_symm_of, artinInvGen_strand]

/-- Evaluating `artinRightHom r (sigma i)` at `FreeGroup.of (strandSucc i)`. -/
@[grind =]
theorem artinRightHom_sigma_strandSucc {r : ℕ} (i : Fin (r - 1)) :
    artinRightHom r (sigma i) (FreeGroup.of (strandSucc i)) =
      (FreeGroup.of (strandSucc i))⁻¹ * FreeGroup.of (strand i) * FreeGroup.of (strandSucc i) := by
  rw [artinRightHom_sigma, MulAut.inv_def, artinAut_symm_of, artinInvGen_strandSucc]

/-- `artinRightHom r (sigma i)` fixes generators distinct from `strand i` and `strandSucc i`. -/
theorem artinRightHom_sigma_of_ne {r : ℕ} (i : Fin (r - 1)) {q : Fin r}
    (hq₁ : q ≠ strand i) (hq₂ : q ≠ strandSucc i) :
    artinRightHom r (sigma i) (FreeGroup.of q) = FreeGroup.of q := by
  rw [artinRightHom_sigma, MulAut.inv_def, artinAut_symm_of, artinInvGen_of_ne i hq₁ hq₂]

/-- Every braid `b : BraidGroup r` fixes `puncturedSphereRelator r` under `artinRightHom r`. -/
@[simp]
theorem artinRightHom_puncturedSphereRelator (r : ℕ) (b : BraidGroup r) :
    artinRightHom r b (puncturedSphereRelator r) = puncturedSphereRelator r := by
  induction b using sigma_induction_on with
  | sigma i =>
    rw [artinRightHom_sigma, puncturedSphereRelator_def, ← artinRep_sigma, ← map_inv,
      artinRep_orderedGenProd]
  | one => simp
  | mul b₁ b₂ hb₁ hb₂ =>
    rw [map_mul, MulAut.mul_apply, hb₂, hb₁]
  | inv b hb =>
    rw [map_inv, MulAut.inv_def]
    exact (MulEquiv.symm_apply_eq _).mpr hb.symm

/-- Induced automorphism of `PuncturedSphereGroup r` attached to `b : BraidGroup r`, descending
from `artinRightHom r b` on `FreeGroup (Fin r)`. -/
@[expose] def artinPuncturedSphereAut (r : ℕ) (b : BraidGroup r) :
    MulAut (PuncturedSphereGroup r) :=
  MonoidHom.toMulEquiv
    (PresentedGroup.map (artinRightHom r b : FreeGroup (Fin r) →* FreeGroup (Fin r))
      (by
        rintro _ rfl
        rw [Set.mem_singleton_iff]
        exact artinRightHom_puncturedSphereRelator r b))
    (PresentedGroup.map (artinRightHom r b⁻¹ : FreeGroup (Fin r) →* FreeGroup (Fin r))
      (by
        rintro _ rfl
        rw [Set.mem_singleton_iff]
        exact artinRightHom_puncturedSphereRelator r b⁻¹))
    (by
      apply PuncturedSphereGroup.hom_ext
      intro q
      change PresentedGroup.mk _ (artinRightHom r b⁻¹ (artinRightHom r b (FreeGroup.of q))) =
        PresentedGroup.mk _ (FreeGroup.of q)
      rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply])
    (by
      apply PuncturedSphereGroup.hom_ext
      intro q
      change PresentedGroup.mk _ (artinRightHom r b (artinRightHom r b⁻¹ (FreeGroup.of q))) =
        PresentedGroup.mk _ (FreeGroup.of q)
      rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply])

/-- Applying `artinPuncturedSphereAut r b` to `PresentedGroup.mk _ w` lifts
`artinRightHom r b w`. -/
@[simp, grind =]
theorem artinPuncturedSphereAut_mk (r : ℕ) (b : BraidGroup r) (w : FreeGroup (Fin r)) :
    artinPuncturedSphereAut r b (PresentedGroup.mk {puncturedSphereRelator r} w) =
      PresentedGroup.mk {puncturedSphereRelator r} (artinRightHom r b w) := rfl

/-- Evaluation of `artinPuncturedSphereAut r (sigma i)` on `gen (strand i)`. -/
@[simp, grind =]
theorem artinPuncturedSphereAut_sigma_strand {r : ℕ} (i : Fin (r - 1)) :
    artinPuncturedSphereAut r (sigma i) (PuncturedSphereGroup.gen (strand i)) =
      PuncturedSphereGroup.gen (strandSucc i) := by
  change PresentedGroup.mk _ (artinRightHom r (sigma i) (FreeGroup.of (strand i))) =
    PresentedGroup.mk _ (FreeGroup.of (strandSucc i))
  rw [artinRightHom_sigma_strand]

/-- Evaluation of `artinPuncturedSphereAut r (sigma i)` on `gen (strandSucc i)`. -/
@[simp, grind =]
theorem artinPuncturedSphereAut_sigma_strandSucc {r : ℕ} (i : Fin (r - 1)) :
    artinPuncturedSphereAut r (sigma i) (PuncturedSphereGroup.gen (strandSucc i)) =
      (PuncturedSphereGroup.gen (strandSucc i))⁻¹ * PuncturedSphereGroup.gen (strand i) *
        PuncturedSphereGroup.gen (strandSucc i) := by
  change PresentedGroup.mk _ (artinRightHom r (sigma i) (FreeGroup.of (strandSucc i))) = _
  rw [artinRightHom_sigma_strandSucc, map_mul, map_mul, map_inv]
  rfl

/-- `artinPuncturedSphereAut r (sigma i)` fixes `gen q` for `q ≠ strand i, strandSucc i`. -/
theorem artinPuncturedSphereAut_sigma_of_ne {r : ℕ} (i : Fin (r - 1)) {q : Fin r}
    (hq₁ : q ≠ strand i) (hq₂ : q ≠ strandSucc i) :
    artinPuncturedSphereAut r (sigma i) (PuncturedSphereGroup.gen q) =
      PuncturedSphereGroup.gen q := by
  change PresentedGroup.mk _ (artinRightHom r (sigma i) (FreeGroup.of q)) =
    PresentedGroup.mk _ (FreeGroup.of q)
  rw [artinRightHom_sigma_of_ne i hq₁ hq₂]

/-- Group homomorphism `BraidGroup r →* MulAut (PuncturedSphereGroup r)` sending `b` to
`artinPuncturedSphereAut r b`. -/
@[expose] def artinPuncturedSphereHom (r : ℕ) :
    BraidGroup r →* MulAut (PuncturedSphereGroup r) where
  toFun := artinPuncturedSphereAut r
  map_one' := by
    apply MulEquiv.toMonoidHom_injective
    apply PuncturedSphereGroup.hom_ext
    intro q
    change PresentedGroup.mk _ (artinRightHom r 1 (FreeGroup.of q)) =
      PresentedGroup.mk _ (FreeGroup.of q)
    simp
  map_mul' b₁ b₂ := by
    apply MulEquiv.toMonoidHom_injective
    apply PuncturedSphereGroup.hom_ext
    intro q
    change PresentedGroup.mk _ (artinRightHom r (b₁ * b₂) (FreeGroup.of q)) =
      PresentedGroup.mk _ (artinRightHom r b₁ (artinRightHom r b₂ (FreeGroup.of q)))
    simp only [map_mul, MulAut.mul_apply]

/-- Composition law `artinPuncturedSphereAut r (b₁ * b₂) x =`
`artinPuncturedSphereAut r b₁ (artinPuncturedSphereAut r b₂ x)`. -/
@[simp, grind =]
theorem artinPuncturedSphereAut_mul (r : ℕ) (b₁ b₂ : BraidGroup r)
    (x : PuncturedSphereGroup r) :
    artinPuncturedSphereAut r (b₁ * b₂) x =
      artinPuncturedSphereAut r b₁ (artinPuncturedSphereAut r b₂ x) :=
  DFunLike.congr_fun ((artinPuncturedSphereHom r).map_mul b₁ b₂) x

/-- `artinPuncturedSphereAut r 1` is the identity automorphism. -/
@[simp]
theorem artinPuncturedSphereAut_one (r : ℕ) (x : PuncturedSphereGroup r) :
    artinPuncturedSphereAut r 1 x = x :=
  DFunLike.congr_fun (artinPuncturedSphereHom r).map_one x

/-- Precomposing `PuncturedSphereGroup.lift g hg` with `artinPuncturedSphereAut r b` yields
`PuncturedSphereGroup.lift (hurwitzRightAction g b) _`. -/
theorem lift_comp_artinPuncturedSphereAut {r : ℕ} {G : Type*} [Group G]
    (g : Fin r → G) (hg : monodromyProd g = 1) (b : BraidGroup r) :
    (PuncturedSphereGroup.lift g hg).comp (artinPuncturedSphereAut r b).toMonoidHom =
      PuncturedSphereGroup.lift (hurwitzRightAction g b)
        (by rwa [monodromyProd_hurwitzRightAction]) := by
  revert g hg
  induction b using sigma_induction_on with
  | sigma i =>
    intro g hg
    apply PuncturedSphereGroup.hom_ext
    intro q
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, PuncturedSphereGroup.lift_gen]
    by_cases hq₁ : q = strand i
    · subst hq₁; simp
    · by_cases hq₂ : q = strandSucc i
      · subst hq₂; simp
      · rw [artinPuncturedSphereAut_sigma_of_ne i hq₁ hq₂, PuncturedSphereGroup.lift_gen,
          hurwitzRightAction_sigma_of_ne i g hq₁ hq₂]
  | one =>
    intro g hg
    apply PuncturedSphereGroup.hom_ext
    intro q
    simp
  | mul b₁ b₂ hb₁ hb₂ =>
    intro g hg
    apply PuncturedSphereGroup.hom_ext
    intro q
    have hg1 : monodromyProd (hurwitzRightAction g b₁) = 1 := by
      rwa [monodromyProd_hurwitzRightAction]
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, artinPuncturedSphereAut_mul,
      PuncturedSphereGroup.lift_gen]
    have h1 :=
      DFunLike.congr_fun (hb₁ g hg) (artinPuncturedSphereAut r b₂ (PuncturedSphereGroup.gen q))
    have h2 :=
      DFunLike.congr_fun (hb₂ (hurwitzRightAction g b₁) hg1) (PuncturedSphereGroup.gen q)
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      PuncturedSphereGroup.lift_gen] at h1 h2
    rw [h1, h2, hurwitzRightAction_mul]
  | inv b hb =>
    intro g hg
    have hg' : monodromyProd (hurwitzRightAction g b⁻¹) = 1 := by
      rwa [monodromyProd_hurwitzRightAction]
    have h := hb (hurwitzRightAction g b⁻¹) hg'
    apply PuncturedSphereGroup.hom_ext
    intro q
    have hq := DFunLike.congr_fun h (artinPuncturedSphereAut r b⁻¹ (PuncturedSphereGroup.gen q))
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, ← artinPuncturedSphereAut_mul,
      mul_inv_cancel, artinPuncturedSphereAut_one, hurwitzRightAction_cancel_inv] at hq
    exact hq.symm

variable {r : ℕ} {k V : Type*} [Ring k] [AddCommGroup V] [Module k V]

/-- Every `artinPuncturedSphereAut r b (gen q)` is conjugate in `PuncturedSphereGroup r` to
`gen (permHom r b q)`. -/
private theorem isConj_artinPuncturedSphereAut_gen (b : BraidGroup r) (q : Fin r) :
    IsConj (artinPuncturedSphereAut r b (PuncturedSphereGroup.gen q))
      (PuncturedSphereGroup.gen (permHom r b q)) := by
  have hlift := lift_comp_artinPuncturedSphereAut (PuncturedSphereGroup.gen (r := r))
    (PuncturedSphereGroup.monodromyProd_gen r) b
  have hid : PuncturedSphereGroup.lift (PuncturedSphereGroup.gen (r := r))
      (PuncturedSphereGroup.monodromyProd_gen r) = MonoidHom.id _ := by
    apply PuncturedSphereGroup.hom_ext
    intro j; simp
  have heq : artinPuncturedSphereAut r b (PuncturedSphereGroup.gen q) =
      hurwitzRightAction (PuncturedSphereGroup.gen (r := r)) b q := by
    have h := DFunLike.congr_fun hlift (PuncturedSphereGroup.gen q)
    simpa [hid] using h
  rw [heq]
  exact isConj_hurwitzRightAction_apply (PuncturedSphereGroup.gen (r := r)) b q

private theorem parabolic_preserved_by_conj {G : Type*} [Group G]
    {ρ : G →* (V ≃ₗ[k] V)ᵐᵒᵖ} {δ : G → V} (hδ : IsRightCocycle₁ ρ δ)
    {x y : G} (hxy : IsConj x y)
    (hy : δ y ∈ LinearMap.range (rightActLinear (ρ y) - LinearMap.id)) :
    δ x ∈ LinearMap.range (rightActLinear (ρ x) - LinearMap.id) := by
  rcases isConj_iff.mp hxy with ⟨c, hc⟩
  rcases hy with ⟨w, hw⟩
  change rightAct (ρ y) w - w = δ y at hw
  have hx : x = c⁻¹ * y * c := by
    have h := congrArg (fun t ↦ c⁻¹ * t * c) hc.symm
    simpa [mul_assoc] using h.symm
  rw [hx, hδ.map_conj y c]
  refine ⟨rightAct (ρ c) w - δ c, ?_⟩
  change rightAct (ρ (c⁻¹ * y * c)) (rightAct (ρ c) w - δ c) - (rightAct (ρ c) w - δ c) =
    rightAct (ρ c) (δ y) + δ c - rightAct (ρ (c⁻¹ * y * c)) (δ c)
  have h1 : ρ c * ρ (c⁻¹ * y * c) = ρ y * ρ c := by
    rw [← map_mul, ← map_mul]
    congr 1
    simp [mul_assoc]
  rw [rightAct_sub, ← rightAct_mul, h1, rightAct_mul]
  have hw' := congrArg (rightAct (ρ c)) hw
  rw [rightAct_sub] at hw'
  rw [← hw']
  abel

private lemma lift_hurwitzRightAction_apply {g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ}
    (hg : monodromyProd g = 1) (b : BraidGroup r) (x : PuncturedSphereGroup r) :
    PuncturedSphereGroup.lift (hurwitzRightAction g b)
        (by rwa [monodromyProd_hurwitzRightAction]) x =
      PuncturedSphereGroup.lift g hg (artinPuncturedSphereAut r b x) :=
  (DFunLike.congr_fun (lift_comp_artinPuncturedSphereAut g hg b) x).symm

private lemma lift_apply_eq_hurwitzRightAction_inv {g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ}
    (hg : monodromyProd g = 1) (b : BraidGroup r) (x : PuncturedSphereGroup r) :
    PuncturedSphereGroup.lift g hg x =
      PuncturedSphereGroup.lift (hurwitzRightAction g b)
        (by rwa [monodromyProd_hurwitzRightAction]) (artinPuncturedSphereAut r b⁻¹ x) := by
  rw [lift_hurwitzRightAction_apply hg b, ← artinPuncturedSphereAut_mul, mul_inv_cancel,
    artinPuncturedSphereAut_one]

/-- Pullback linear equivalence on parabolic `1`-cocycles along `artinPuncturedSphereAut r b`. -/
@[expose] def pullbackParabolicCocycles₁ {g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ} (hg : monodromyProd g = 1)
    (b : BraidGroup r) :
    RightParabolicCocycles₁ (PuncturedSphereGroup.lift g hg)
        (Set.range (PuncturedSphereGroup.gen (r := r))) ≃ₗ[k]
      RightParabolicCocycles₁
        (PuncturedSphereGroup.lift (hurwitzRightAction g b)
          (by rwa [monodromyProd_hurwitzRightAction]))
        (Set.range (PuncturedSphereGroup.gen (r := r))) where
  toFun δ :=
    ⟨⟨fun x ↦ δ.1.1 (artinPuncturedSphereAut r b x), fun x y ↦ by
        dsimp only
        rw [map_mul, δ.1.2, lift_hurwitzRightAction_apply hg b]⟩, by
      rintro _ ⟨q, rfl⟩
      have hconj := isConj_artinPuncturedSphereAut_gen b q
      have hmem := δ.2 _ (Set.mem_range_self (permHom r b q))
      have hpar := parabolic_preserved_by_conj δ.1.2 hconj hmem
      rw [← lift_hurwitzRightAction_apply hg b, PuncturedSphereGroup.lift_gen] at hpar
      simpa only [PuncturedSphereGroup.lift_gen] using hpar⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun δ :=
    ⟨⟨fun x ↦ δ.1.1 (artinPuncturedSphereAut r b⁻¹ x), fun x y ↦ by
        dsimp only
        rw [map_mul, δ.1.2, lift_apply_eq_hurwitzRightAction_inv hg b]⟩, by
      rintro _ ⟨q, rfl⟩
      have hconj := isConj_artinPuncturedSphereAut_gen b⁻¹ q
      have hmem := δ.2 _ (Set.mem_range_self (permHom r b⁻¹ q))
      have hpar := parabolic_preserved_by_conj δ.1.2 hconj hmem
      rw [← lift_apply_eq_hurwitzRightAction_inv hg b, PuncturedSphereGroup.lift_gen] at hpar
      simpa only [PuncturedSphereGroup.lift_gen] using hpar⟩
  left_inv δ := Subtype.ext <| Subtype.ext <| funext fun x ↦ by
    simp [← artinPuncturedSphereAut_mul]
  right_inv δ := Subtype.ext <| Subtype.ext <| funext fun x ↦ by
    simp [← artinPuncturedSphereAut_mul]

/-- Evaluating `pullbackParabolicCocycles₁ hg b δ` at `x : PuncturedSphereGroup r`. -/
@[simp, grind =]
theorem pullbackParabolicCocycles₁_apply {g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ} (hg : monodromyProd g = 1)
    (b : BraidGroup r)
    (δ : RightParabolicCocycles₁ (PuncturedSphereGroup.lift g hg)
      (Set.range (PuncturedSphereGroup.gen (r := r))))
    (x : PuncturedSphereGroup r) :
    (pullbackParabolicCocycles₁ hg b δ).1.1 x = δ.1.1 (artinPuncturedSphereAut r b x) := rfl

/-- Evaluation intertwines `pullbackParabolicCocycles₁ hg b` with
`parabolicHSubmoduleBraidEquiv g b`. -/
theorem eval_pullbackParabolicCocycles₁ {g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ} (hg : monodromyProd g = 1)
    (b : BraidGroup r)
    (δ : RightParabolicCocycles₁ (PuncturedSphereGroup.lift g hg)
      (Set.range (PuncturedSphereGroup.gen (r := r)))) :
    rightParabolicCocycles₁EquivParabolicHSubmodule
        (by rwa [monodromyProd_hurwitzRightAction] : monodromyProd (hurwitzRightAction g b) = 1)
        (pullbackParabolicCocycles₁ hg b δ) =
      parabolicHSubmoduleBraidEquiv g b
        (rightParabolicCocycles₁EquivParabolicHSubmodule hg δ) := by
  induction b using sigma_induction_on generalizing g with
  -- Step 1: verify compatibility on each Artin generator `sigma i` by evaluating on `gen q`.
  | sigma i =>
    apply Subtype.ext
    ext q
    rw [rightParabolicCocycles₁EquivParabolicHSubmodule_apply, pullbackParabolicCocycles₁_apply,
      parabolicHSubmoduleBraidEquiv_apply_val, ambientBraidEquiv_sigma]
    by_cases hq₁ : q = strand i
    · subst hq₁
      rw [artinPuncturedSphereAut_sigma_strand, ambientBraidGenMap_strand,
        rightParabolicCocycles₁EquivParabolicHSubmodule_apply]
    · by_cases hq₂ : q = strandSucc i
      · subst hq₂
        rw [artinPuncturedSphereAut_sigma_strandSucc, ambientBraidGenMap_strandSucc,
          δ.1.2.map_conj, rightParabolicCocycles₁EquivParabolicHSubmodule_apply,
          rightParabolicCocycles₁EquivParabolicHSubmodule_apply]
        simp only [PuncturedSphereGroup.lift_gen, map_mul, map_inv]
      · rw [artinPuncturedSphereAut_sigma_of_ne i hq₁ hq₂, ambientBraidGenMap_of_ne _ i _ hq₁ hq₂,
          rightParabolicCocycles₁EquivParabolicHSubmodule_apply]
  -- Step 2: trivial braid `1`.
  | one =>
    apply Subtype.ext
    ext q
    simp
  -- Step 3: composition `b₁ * b₂`, combining the inductive hypotheses via Hurwitz composition.
  | mul b₁ b₂ hb₁ hb₂ =>
    have h1 := hb₁ hg δ
    have hg1 : monodromyProd (hurwitzRightAction g b₁) = 1 := by
      rwa [monodromyProd_hurwitzRightAction]
    have h2 := hb₂ hg1 (pullbackParabolicCocycles₁ hg b₁ δ)
    apply Subtype.ext
    ext q
    have hval1 := congrArg Subtype.val h1
    have hval2 := congrFun (congrArg Subtype.val h2) q
    simp only [rightParabolicCocycles₁EquivParabolicHSubmodule_apply,
      pullbackParabolicCocycles₁_apply, parabolicHSubmoduleBraidEquiv_apply_val,
      artinPuncturedSphereAut_mul, ambientBraidEquiv_mul, LinearEquiv.trans_apply] at hval1 hval2 ⊢
    rw [← hval1]
    exact hval2
  -- Step 4: inverse `b⁻¹`, inverting the inductive step for `b` at `hurwitzRightAction g b⁻¹`.
  | inv b hb =>
    have hg' : monodromyProd (hurwitzRightAction g b⁻¹) = 1 := by
      rwa [monodromyProd_hurwitzRightAction]
    have h := hb hg' (pullbackParabolicCocycles₁ hg b⁻¹ δ)
    apply Subtype.ext
    ext q
    have hpull :
        (rightParabolicCocycles₁EquivParabolicHSubmodule
            (by rw [hurwitzRightAction_cancel_inv]; exact hg)
            (pullbackParabolicCocycles₁ hg' b (pullbackParabolicCocycles₁ hg b⁻¹ δ))).1 =
          (rightParabolicCocycles₁EquivParabolicHSubmodule hg δ).1 := by
      ext j
      simp [← artinPuncturedSphereAut_mul]
    have hval := congrArg Subtype.val h
    rw [hpull] at hval
    have hback := congrFun (congrArg (ambientBraidEquiv g b⁻¹) hval) q
    have hcan :
        ambientBraidEquiv g b⁻¹
            ((parabolicHSubmoduleBraidEquiv (hurwitzRightAction g b⁻¹) b
              (rightParabolicCocycles₁EquivParabolicHSubmodule hg'
                (pullbackParabolicCocycles₁ hg b⁻¹ δ))).1) =
          (rightParabolicCocycles₁EquivParabolicHSubmodule hg'
            (pullbackParabolicCocycles₁ hg b⁻¹ δ)).1 := by
      rw [parabolicHSubmoduleBraidEquiv_apply_val]
      have hsymm := (ambientBraidEquiv (hurwitzRightAction g b⁻¹) b).symm_apply_apply
        (rightParabolicCocycles₁EquivParabolicHSubmodule hg'
          (pullbackParabolicCocycles₁ hg b⁻¹ δ)).1
      rwa [ambientBraidEquiv_symm, hurwitzRightAction_cancel_inv] at hsymm
    rw [hcan] at hback
    exact hback.symm

/-- `pullbackParabolicCocycles₁ hg b` maps coboundaries onto coboundaries. -/
theorem comap_rightCoboundaries₁_map_pullback {g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ}
    (hg : monodromyProd g = 1) (b : BraidGroup r) :
    ((RightCoboundaries₁ (PuncturedSphereGroup.lift g hg)).comap
      (RightParabolicCocycles₁ (PuncturedSphereGroup.lift g hg)
        (Set.range (PuncturedSphereGroup.gen (r := r)))).subtype).map
      (pullbackParabolicCocycles₁ hg b).toLinearMap =
      (RightCoboundaries₁ (PuncturedSphereGroup.lift (hurwitzRightAction g b)
          (by rwa [monodromyProd_hurwitzRightAction]))).comap
        (RightParabolicCocycles₁ (PuncturedSphereGroup.lift (hurwitzRightAction g b)
            (by rwa [monodromyProd_hurwitzRightAction]))
          (Set.range (PuncturedSphereGroup.gen (r := r)))).subtype := by
  ext δ
  simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, LinearEquiv.coe_coe,
    mem_rightCoboundaries₁]
  constructor
  · rintro ⟨δ₀, ⟨w, hw⟩, rfl⟩
    refine ⟨w, fun x ↦ ?_⟩
    rw [pullbackParabolicCocycles₁_apply, lift_hurwitzRightAction_apply hg b, hw]
  · rintro ⟨w, hw⟩
    refine ⟨(pullbackParabolicCocycles₁ hg b).symm δ, ⟨w, fun x ↦ ?_⟩,
      (pullbackParabolicCocycles₁ hg b).apply_symm_apply δ⟩
    have hx := hw (artinPuncturedSphereAut r b⁻¹ x)
    rwa [lift_hurwitzRightAction_apply hg b, ← artinPuncturedSphereAut_mul, mul_inv_cancel,
      artinPuncturedSphereAut_one] at hx

/-- Induced pullback linear isomorphism on parabolic first cohomology `H¹_p(Π_r, V)` along
`artinPuncturedSphereAut r b`. -/
@[expose] def pullbackParabolicH1 {g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ} (hg : monodromyProd g = 1)
    (b : BraidGroup r) :
    RightParabolicH1 (PuncturedSphereGroup.lift g hg)
        (Set.range (PuncturedSphereGroup.gen (r := r))) ≃ₗ[k]
      RightParabolicH1
        (PuncturedSphereGroup.lift (hurwitzRightAction g b)
          (by rwa [monodromyProd_hurwitzRightAction]))
        (Set.range (PuncturedSphereGroup.gen (r := r))) :=
  Submodule.Quotient.equiv _ _ (pullbackParabolicCocycles₁ hg b)
    (comap_rightCoboundaries₁_map_pullback hg b)

/-- Applying `pullbackParabolicH1 hg b` to a quotient class `mk δ`. -/
@[simp, grind =]
theorem pullbackParabolicH1_mk {g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ} (hg : monodromyProd g = 1)
    (b : BraidGroup r)
    (δ : RightParabolicCocycles₁ (PuncturedSphereGroup.lift g hg)
      (Set.range (PuncturedSphereGroup.gen (r := r)))) :
    pullbackParabolicH1 hg b (Submodule.Quotient.mk δ) =
      Submodule.Quotient.mk (pullbackParabolicCocycles₁ hg b δ) := rfl

/-- **Artin pullback compatibility theorem**: under the evaluation isomorphism
`rightParabolicH1EquivParabolicQuotient`, pullback along `artinPuncturedSphereAut r b`
coincides with the Dettweiler--Wewers braid cocycle operator `parabolicBraidEquiv g b`. -/
theorem rightParabolicH1EquivParabolicQuotient_pullback {g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ}
    (hg : monodromyProd g = 1) (b : BraidGroup r) :
    (pullbackParabolicH1 hg b).trans
        (rightParabolicH1EquivParabolicQuotient
          (by rwa [monodromyProd_hurwitzRightAction])) =
      (rightParabolicH1EquivParabolicQuotient hg).trans (parabolicBraidEquiv g b) := by
  refine LinearEquiv.ext fun x ↦ ?_
  obtain ⟨δ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  simp only [LinearEquiv.trans_apply, pullbackParabolicH1_mk,
    rightParabolicH1EquivParabolicQuotient_mk, parabolicBraidEquiv_mk]
  rw [eval_pullbackParabolicCocycles₁ hg b δ]

end ArtinPullback

end TauCeti.BraidGroup
