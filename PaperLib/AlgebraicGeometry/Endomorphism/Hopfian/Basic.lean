module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections

/-!
# Endomorphism Iteration, Global-Section Anti-Homomorphisms, and Closed-Immersion Rigidity Classes

Iteration of scheme endomorphisms `f.iterateHom n`, contravariant global-section anti-homomorphisms
from `End X`, `Aut X`, `End (X.asOver (Spec (.of R)))`, and `Aut (X.asOver (Spec (.of R)))` to
opposite ring- and algebra-endomorphism/automorphism monoids and groups on `Γ(X, ⊤)`, together with
the absolute and relative closed-immersion rigidity classes `IsClosedImmersionRigid` and
`Scheme.Hom.IsRelClosedImmersionRigid` and Zariski-local ascent at the target.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.iterateHom`: the `n`-th categorical iterate `((End.of f) ^ n).asHom`
  with compatibility lemmas (`base_iterateHom`, `appTop_iterateHom`, `appTop_hom_iterateHom`,
  `iterateHom_comp_eq`, `instIsClosedImmersionIterateHom`, `ker_iterateHom_mono`).
* `AlgebraicGeometry.Scheme.endAppTopMulHom`, `AlgebraicGeometry.Scheme.autAppTopMulHom`,
  `AlgebraicGeometry.Scheme.baseRingGlobalSectionsAlgebra`,
  `AlgebraicGeometry.Scheme.Hom.endAppTopAlgHom`,
  `AlgebraicGeometry.Scheme.overEndAppTopMulHom`, and
  `AlgebraicGeometry.Scheme.overAutAppTopMulHom`: global-section anti-homomorphisms for absolute
  and `R`-relative scheme endomorphisms and automorphisms.
* `AlgebraicGeometry.IsClosedImmersionRigid` and
  `AlgebraicGeometry.Scheme.Hom.IsRelClosedImmersionRigid`: closed-immersion rigidity classes,
  invariance under isomorphism (`of_iso`, `isClosedImmersionRigid_congr`, `of_overIso`,
  `isRelClosedImmersionRigid_congr_overIso`), and Zariski-local ascent at the target
  (`isIso_iff_forall_resLE_of_iSup_eq_top`, `IsRelClosedImmersionRigid.of_iSup_eq_top`,
  `IsRelClosedImmersionRigid.of_openCover`).
-/

@[expose] public section
open CategoryTheory Limits TopologicalSpace AlgebraicGeometry
universe u
noncomputable section

/-! ### 1. Endomorphism Iteration and Compatibility -/

namespace AlgebraicGeometry.Scheme.Hom
section Iterate
variable {X S : Scheme.{u}}
/-- The `n`-th categorical iterate `f.iterateHom n : X ⟶ X` of a scheme endomorphism `f : X ⟶ X`,
defined as `((End.of f) ^ n).asHom`. Since `(g * h).asHom = h.asHom ≫ g.asHom` in `End X`, one has
`f.iterateHom 0 = 𝟙 X` and `f.iterateHom (n + 1) = f.iterateHom n ≫ f`. -/
def iterateHom (f : X ⟶ X) : ℕ → (X ⟶ X) := fun n ↦ ((End.of f) ^ n).asHom

/-- Explicit unfolding equation for `Scheme.Hom.iterateHom`. -/
theorem iterateHom_def (f : X ⟶ X) (n : ℕ) : f.iterateHom n = ((End.of f) ^ n).asHom := rfl

/-- The underlying scheme morphism of `(End.of f) ^ n` equals `f.iterateHom n`. -/
@[simp, grind =]
theorem End_pow_asHom (f : X ⟶ X) (n : ℕ) : ((End.of f) ^ n).asHom = f.iterateHom n := rfl

/-- The `0`-th iterate of a scheme endomorphism `f : X ⟶ X` is `𝟙 X`. -/
@[simp, grind =] theorem iterateHom_zero (f : X ⟶ X) : f.iterateHom 0 = 𝟙 X := rfl

/-- The `1`-st iterate of a scheme endomorphism `f : X ⟶ X` is `f`. -/
@[grind =]
theorem iterateHom_one (f : X ⟶ X) : f.iterateHom 1 = f := by rw [iterateHom_def, pow_one]

/-- Postcomposition recursion for `iterateHom`: `f.iterateHom (n + 1) = f.iterateHom n ≫ f`. -/
@[simp, grind =]
theorem iterateHom_succ (f : X ⟶ X) (n : ℕ) : f.iterateHom (n + 1) = f.iterateHom n ≫ f := by
  rw [iterateHom_def, pow_succ', End.mul_asHom, iterateHom_def]

/-- Precomposition form of `iterateHom_succ`: `f.iterateHom (n + 1) = f ≫ f.iterateHom n`. -/
theorem iterateHom_succ' (f : X ⟶ X) (n : ℕ) : f.iterateHom (n + 1) = f ≫ f.iterateHom n := by
  rw [iterateHom_def, pow_succ, End.mul_asHom, iterateHom_def]

/-- Additive composition law for `iterateHom`:
`f.iterateHom (m + n) = f.iterateHom n ≫ f.iterateHom m`. -/
@[simp, grind =] theorem iterateHom_add (f : X ⟶ X) (m n : ℕ) :
    f.iterateHom (m + n) = f.iterateHom n ≫ f.iterateHom m := by
  rw [iterateHom_def, pow_add, End.mul_asHom, iterateHom_def, iterateHom_def]

/-- Iterates of a single endomorphism commute under categorical composition. -/
theorem iterateHom_comp_iterateHom (f : X ⟶ X) (m n : ℕ) :
    f.iterateHom m ≫ f.iterateHom n = f.iterateHom (m + n) := by
  rw [Nat.add_comm, iterateHom_add]

/-- Multiplicative iteration law: `f.iterateHom (m * n) = (f.iterateHom m).iterateHom n`. -/
@[simp, grind =] theorem iterateHom_mul (f : X ⟶ X) (m n : ℕ) :
    f.iterateHom (m * n) = (f.iterateHom m).iterateHom n := by
  rw [iterateHom_def, iterateHom_def, pow_mul]; rfl

/-- Every iterate of the identity morphism `𝟙 X` is `𝟙 X`. -/
@[simp, grind =] theorem iterateHom_id (n : ℕ) : (𝟙 X : X ⟶ X).iterateHom n = 𝟙 X := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterateHom_succ, ih, Category.id_comp]

/-- On underlying topological points, `⇑(f.iterateHom n)` equals `(⇑f)^[n]`. -/
@[simp, grind =] theorem base_iterateHom (f : X ⟶ X) (n : ℕ) :
    (⇑(f.iterateHom n) : X → X) = (⇑f : X → X)^[n] := by
  induction n with
  | zero => ext x; simp
  | succ n ih =>
    ext x
    rw [iterateHom_succ, Scheme.Hom.comp_apply, Function.iterate_succ_apply', congrFun ih x]

/-- Pointwise evaluation of `f.iterateHom n` on `X`. -/
theorem iterateHom_apply (f : X ⟶ X) (n : ℕ) (x : X) : f.iterateHom n x = (⇑f : X → X)^[n] x :=
  congrFun (f.base_iterateHom n) x

/-- On global sections `Γ(X, ⊤)`, `⇑(f.iterateHom n).appTop.hom` equals `(⇑f.appTop.hom)^[n]`. -/
@[simp, grind =] theorem appTop_iterateHom (f : X ⟶ X) (n : ℕ) :
    ⇑(f.iterateHom n).appTop.hom = (⇑f.appTop.hom : Γ(X, ⊤) → Γ(X, ⊤))^[n] := by
  induction n with
  | zero => ext s; rw [iterateHom_zero, Scheme.Hom.id_appTop]; rfl
  | succ n ih =>
    ext s
    rw [iterateHom_succ, Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.coe_comp,
      Function.comp_apply, Function.iterate_succ_apply, congrFun ih (f.appTop.hom s)]

/-- Ring-homomorphism power form of `appTop_iterateHom`:
`(f.iterateHom n).appTop.hom = f.appTop.hom ^ n`. -/
theorem appTop_hom_iterateHom (f : X ⟶ X) (n : ℕ) :
    (f.iterateHom n).appTop.hom = f.appTop.hom ^ n :=
  RingHom.ext fun s ↦ (congrFun (f.appTop_iterateHom n) s).trans (by rw [RingHom.coe_pow])

/-- Any `S`-endomorphism (`f ≫ π = π`) remains an `S`-endomorphism under arbitrary iteration. -/
theorem iterateHom_comp_eq (f : X ⟶ X) {π : X ⟶ S} (hf : f ≫ π = π) (n : ℕ) :
    f.iterateHom n ≫ π = π := by
  induction n with
  | zero => rw [iterateHom_zero, Category.id_comp]
  | succ n ih => rw [iterateHom_succ, Category.assoc, hf, ih]

/-- Every iterate of a closed immersion `f : X ⟶ X` is a closed immersion. -/
instance instIsClosedImmersionIterateHom (f : X ⟶ X) [IsClosedImmersion f] (n : ℕ) :
    IsClosedImmersion (f.iterateHom n) := by
  induction n with
  | zero => rw [iterateHom_zero]; infer_instance
  | succ _ _ => rw [iterateHom_succ]; infer_instance

/-- The kernel ideal sheaves `(f.iterateHom n).ker` form an ascending chain in `X.IdealSheafData`.
-/
theorem ker_iterateHom_le_succ (f : X ⟶ X) (n : ℕ) :
    (f.iterateHom n).ker ≤ (f.iterateHom (n + 1)).ker := by
  rw [iterateHom_succ']; exact f.le_ker_comp (f.iterateHom n)

/-- Monotonicity of `n ↦ (f.iterateHom n).ker` in `X.IdealSheafData`. -/
theorem ker_iterateHom_mono (f : X ⟶ X) : Monotone (fun n : ℕ ↦ (f.iterateHom n).ker) :=
  monotone_nat_of_le_succ (ker_iterateHom_le_succ f)
end Iterate
end AlgebraicGeometry.Scheme.Hom

/-! ### 2. Global-Section Anti-Homomorphisms and Closed-Immersion Rigidity Classes -/

namespace AlgebraicGeometry.Scheme
/-- The **global-section anti-homomorphism** `End X →* (Γ(X, ⊤) →+* Γ(X, ⊤))ᵐᵒᵖ` sending `f` to
`MulOpposite.op f.asHom.appTop.hom`. -/
def endAppTopMulHom (X : Scheme.{u}) : End X →* (Γ(X, ⊤) →+* Γ(X, ⊤))ᵐᵒᵖ where
  toFun f := MulOpposite.op f.asHom.appTop.hom
  map_one' := MulOpposite.unop_injective <| RingHom.ext fun s ↦ by
    change (𝟙 X : X ⟶ X).appTop s = s; rw [Scheme.Hom.id_appTop]; rfl
  map_mul' f g := MulOpposite.unop_injective <| RingHom.ext fun s ↦ by
    change (g.asHom ≫ f.asHom).appTop s = _; rw [Scheme.Hom.comp_appTop]; rfl

/-- Explicit unfolding equation for `Scheme.endAppTopMulHom`. -/
theorem endAppTopMulHom_def (X : Scheme.{u}) (f : End X) :
    endAppTopMulHom X f = MulOpposite.op f.asHom.appTop.hom := rfl

/-- Evaluation of `(endAppTopMulHom X f).unop` on a global section `s : Γ(X, ⊤)`. -/
@[simp, grind =] theorem unop_endAppTopMulHom_apply (X : Scheme.{u}) (f : End X) (s : Γ(X, ⊤)) :
    (endAppTopMulHom X f).unop s = f.asHom.appTop s := rfl

/-- The **global-section automorphism anti-homomorphism** `Aut X →* (Γ(X, ⊤) ≃+* Γ(X, ⊤))ᵐᵒᵖ`
sending `f : Aut X` to the opposite of the ring automorphism induced by `f.asIso` on `Γ(X, ⊤)`. -/
def autAppTopMulHom (X : Scheme.{u}) : Aut X →* (Γ(X, ⊤) ≃+* Γ(X, ⊤))ᵐᵒᵖ where
  toFun f := MulOpposite.op
    { toFun := f.asIso.hom.appTop.hom
      invFun := f.asIso.inv.appTop.hom
      left_inv := fun s ↦ by
        rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, ← Scheme.Hom.comp_appTop, Iso.inv_hom_id,
          Scheme.Hom.id_appTop]; rfl
      right_inv := fun s ↦ by
        rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, ← Scheme.Hom.comp_appTop, Iso.hom_inv_id,
          Scheme.Hom.id_appTop]; rfl
      map_mul' := map_mul _
      map_add' := map_add _ }
  map_one' := MulOpposite.unop_injective <| RingEquiv.ext fun s ↦ by
    change (𝟙 X : X ⟶ X).appTop s = s; rw [Scheme.Hom.id_appTop]; rfl
  map_mul' f g := MulOpposite.unop_injective <| RingEquiv.ext fun s ↦ by
    change (g.asIso.hom ≫ f.asIso.hom).appTop s = _; rw [Scheme.Hom.comp_appTop]; rfl

/-- Explicit unfolding equation for `(Scheme.autAppTopMulHom X f).unop.toRingHom`. -/
theorem autAppTopMulHom_def (X : Scheme.{u}) (f : Aut X) :
    (autAppTopMulHom X f).unop.toRingHom = f.asIso.hom.appTop.hom := rfl

/-- Evaluation of `(autAppTopMulHom X f).unop` on a global section `s : Γ(X, ⊤)`. -/
@[simp, grind =] theorem unop_autAppTopMulHom_apply (X : Scheme.{u}) (f : Aut X) (s : Γ(X, ⊤)) :
    (autAppTopMulHom X f).unop s = f.asIso.hom.appTop s := rfl

/-- Evaluation of the inverse `(autAppTopMulHom X f).unop.symm` on `s : Γ(X, ⊤)`. -/
@[simp, grind =]
theorem unop_autAppTopMulHom_symm_apply (X : Scheme.{u}) (f : Aut X) (s : Γ(X, ⊤)) :
    (autAppTopMulHom X f).unop.symm s = f.asIso.inv.appTop s := rfl

/-- Canonical `R`-algebra structure on global sections `Γ(X, ⊤)` of an `R`-scheme `X`
(`[X.Over (Spec (.of R))]`), induced by `Scheme.Modules.baseRingToGlobalSections R X` at priority
`900` (so `Algebra.id Γ(X, ⊤)` takes precedence when `R = Γ(X, ⊤)`). -/
instance (priority := 900) baseRingGlobalSectionsAlgebra
    (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))] :
    Algebra R Γ(X, ⊤) :=
  (Scheme.Modules.baseRingToGlobalSections R X).toAlgebra

/-- Explicit identification of `algebraMap R Γ(X, ⊤)` with
`Scheme.Modules.baseRingToGlobalSections`. -/
theorem algebraMap_globalSections_eq (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] :
    algebraMap R Γ(X, ⊤) = Scheme.Modules.baseRingToGlobalSections R X := rfl

/-- Pullback of global sections along an `R`-endomorphism `f : X ⟶ X` (`f ≫ (X ↘ Spec (.of R)) =
X ↘ Spec (.of R)`), bundled as an `R`-algebra endomorphism `Γ(X, ⊤) →ₐ[R] Γ(X, ⊤)`. -/
def Hom.endAppTopAlgHom (R : Type u) [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    (f : X ⟶ X) (hf : f ≫ (X ↘ Spec (.of R)) = X ↘ Spec (.of R)) :
    Γ(X, ⊤) →ₐ[R] Γ(X, ⊤) where
  toRingHom := f.appTop.hom
  commutes' r := by
    rw [algebraMap_globalSections_eq, Scheme.Modules.baseRingToGlobalSections_apply]
    have h := congrArg (fun g : X ⟶ Spec (.of R) ↦ g.appTop ((Scheme.ΓSpecIso (.of R)).inv r)) hf
    rwa [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at h

/-- Explicit unfolding equation for `(f.endAppTopAlgHom R hf).toRingHom`. -/
theorem Hom.endAppTopAlgHom_def (R : Type u) [CommRing R] {X : Scheme.{u}}
    [X.Over (Spec (.of R))] (f : X ⟶ X) (hf : f ≫ (X ↘ Spec (.of R)) = X ↘ Spec (.of R)) :
    (f.endAppTopAlgHom R hf).toRingHom = f.appTop.hom := rfl

/-- Evaluation of `f.endAppTopAlgHom R hf` on a global section `s : Γ(X, ⊤)`. -/
@[simp, grind =] theorem Hom.endAppTopAlgHom_apply (R : Type u) [CommRing R] {X : Scheme.{u}}
    [X.Over (Spec (.of R))] (f : X ⟶ X) (hf : f ≫ (X ↘ Spec (.of R)) = X ↘ Spec (.of R))
    (s : Γ(X, ⊤)) :
    f.endAppTopAlgHom R hf s = f.appTop s := rfl

/-- The **relative global-section anti-homomorphism**
`End (X.asOver (Spec (.of R))) →* (Γ(X, ⊤) →ₐ[R] Γ(X, ⊤))ᵐᵒᵖ` sending an `R`-endomorphism `f` of `X`
to the opposite of its induced `R`-algebra endomorphism on `Γ(X, ⊤)`. -/
def overEndAppTopMulHom (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))] :
    End (X.asOver (Spec (.of R))) →* (Γ(X, ⊤) →ₐ[R] Γ(X, ⊤))ᵐᵒᵖ where
  toFun f := MulOpposite.op <|
    Hom.endAppTopAlgHom R (f.asHom.left : X ⟶ X)
      (show (f.asHom.left : X ⟶ X) ≫ (X ↘ Spec (.of R)) = X ↘ Spec (.of R) from f.asHom.w)
  map_one' := MulOpposite.unop_injective <| AlgHom.ext fun s ↦ by
    change (𝟙 X : X ⟶ X).appTop s = s; rw [Scheme.Hom.id_appTop]; rfl
  map_mul' f g := MulOpposite.unop_injective <| AlgHom.ext fun s ↦ by
    change ((g.asHom.left : X ⟶ X) ≫ (f.asHom.left : X ⟶ X)).appTop s = _
    rw [Scheme.Hom.comp_appTop]; rfl

/-- Explicit unfolding equation for `Scheme.overEndAppTopMulHom`. -/
theorem overEndAppTopMulHom_def (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] (f : End (X.asOver (Spec (.of R)))) :
    (overEndAppTopMulHom R X f).unop.toRingHom = (f.asHom.left : X ⟶ X).appTop.hom := rfl

/-- Evaluation of `(overEndAppTopMulHom R X f).unop` on a global section `s : Γ(X, ⊤)`. -/
@[simp, grind =] theorem unop_overEndAppTopMulHom_apply (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] (f : End (X.asOver (Spec (.of R)))) (s : Γ(X, ⊤)) :
    (overEndAppTopMulHom R X f).unop s = (f.asHom.left : X ⟶ X).appTop s := rfl

/-- The **relative global-section automorphism anti-homomorphism**
`Aut (X.asOver (Spec (.of R))) →* (Γ(X, ⊤) ≃ₐ[R] Γ(X, ⊤))ᵐᵒᵖ` sending an `R`-automorphism `f` of `X`
to the opposite of its induced `R`-algebra automorphism on `Γ(X, ⊤)`. -/
def overAutAppTopMulHom (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))] :
    Aut (X.asOver (Spec (.of R))) →* (Γ(X, ⊤) ≃ₐ[R] Γ(X, ⊤))ᵐᵒᵖ where
  toFun f := MulOpposite.op <|
    let homX : X ⟶ X := f.asIso.hom.left
    let invX : X ⟶ X := f.asIso.inv.left
    AlgEquiv.ofAlgHom
      (Hom.endAppTopAlgHom R homX
        (show homX ≫ (X ↘ Spec (.of R)) = X ↘ Spec (.of R) from f.asIso.hom.w))
      (Hom.endAppTopAlgHom R invX
        (show invX ≫ (X ↘ Spec (.of R)) = X ↘ Spec (.of R) from f.asIso.inv.w))
      (AlgHom.ext fun s ↦ by
        have h : homX ≫ invX = 𝟙 X := congrArg Over.Hom.left f.asIso.hom_inv_id
        change homX.appTop (invX.appTop s) = s
        rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, h, Scheme.Hom.id_appTop]; rfl)
      (AlgHom.ext fun s ↦ by
        have h : invX ≫ homX = 𝟙 X := congrArg Over.Hom.left f.asIso.inv_hom_id
        change invX.appTop (homX.appTop s) = s
        rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, h, Scheme.Hom.id_appTop]; rfl)
  map_one' := MulOpposite.unop_injective <| AlgEquiv.ext fun s ↦ by
    change (𝟙 X : X ⟶ X).appTop s = s; rw [Scheme.Hom.id_appTop]; rfl
  map_mul' f g := MulOpposite.unop_injective <| AlgEquiv.ext fun s ↦ by
    change ((g.asIso.hom.left : X ⟶ X) ≫ (f.asIso.hom.left : X ⟶ X)).appTop s = _
    rw [Scheme.Hom.comp_appTop]; rfl

/-- Explicit unfolding equation for `Scheme.overAutAppTopMulHom`. -/
theorem overAutAppTopMulHom_def (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] (f : Aut (X.asOver (Spec (.of R)))) :
    (overAutAppTopMulHom R X f).unop.toRingHom = (f.asIso.hom.left : X ⟶ X).appTop.hom := rfl

/-- Evaluation of `(overAutAppTopMulHom R X f).unop` on a global section `s : Γ(X, ⊤)`. -/
@[simp, grind =] theorem unop_overAutAppTopMulHom_apply (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] (f : Aut (X.asOver (Spec (.of R)))) (s : Γ(X, ⊤)) :
    (overAutAppTopMulHom R X f).unop s = (f.asIso.hom.left : X ⟶ X).appTop s := rfl

/-- Evaluation of the inverse `(overAutAppTopMulHom R X f).unop.symm` on `s : Γ(X, ⊤)`. -/
@[simp, grind =]
theorem unop_overAutAppTopMulHom_symm_apply (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] (f : Aut (X.asOver (Spec (.of R)))) (s : Γ(X, ⊤)) :
    (overAutAppTopMulHom R X f).unop.symm s = (f.asIso.inv.left : X ⟶ X).appTop s := rfl
end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry
/-- A scheme `X` is **closed-immersion rigid** if every closed immersion `f : X ⟶ X` from `X` to
itself is an isomorphism of schemes. -/
class IsClosedImmersionRigid (X : Scheme.{u}) : Prop where
  /-- Every closed-immersion endomorphism of `X` is an isomorphism. -/
  isIso_of_isClosedImmersion : ∀ (f : X ⟶ X) [IsClosedImmersion f], IsIso f

/-- Characterization of `IsClosedImmersionRigid` via closed-immersion endomorphisms. -/
@[grind =] theorem isClosedImmersionRigid_iff {X : Scheme.{u}} :
    IsClosedImmersionRigid X ↔ ∀ (f : X ⟶ X) [IsClosedImmersion f], IsIso f :=
  ⟨fun h ↦ h.isIso_of_isClosedImmersion, fun h ↦ ⟨h⟩⟩

/-- Closed-immersion rigidity transfers across scheme isomorphisms `X ≅ Y`. -/
theorem IsClosedImmersionRigid.of_iso {X Y : Scheme.{u}} [IsClosedImmersionRigid X] (e : X ≅ Y) :
    IsClosedImmersionRigid Y where
  isIso_of_isClosedImmersion g _ := by
    let f : X ⟶ X := e.hom ≫ g ≫ e.inv
    have : IsClosedImmersion f := inferInstance
    have : IsIso f := IsClosedImmersionRigid.isIso_of_isClosedImmersion f
    have hg : g = e.inv ≫ f ≫ e.hom := by simp [f]
    rw [hg]; infer_instance

/-- Isomorphic schemes satisfy `IsClosedImmersionRigid` simultaneously. -/
theorem isClosedImmersionRigid_congr {X Y : Scheme.{u}} (e : X ≅ Y) :
    IsClosedImmersionRigid X ↔ IsClosedImmersionRigid Y :=
  ⟨fun _ ↦ IsClosedImmersionRigid.of_iso e, fun _ ↦ IsClosedImmersionRigid.of_iso e.symm⟩

namespace Scheme.Hom
/-- An `S`-scheme `π : X ⟶ S` is **relatively closed-immersion rigid** over `S` if every
`S`-endomorphism `f : X ⟶ X` (`f ≫ π = π`) that is a closed immersion is an isomorphism of schemes.
-/
class IsRelClosedImmersionRigid {X S : Scheme.{u}} (π : X ⟶ S) : Prop where
  /-- Every closed `S`-immersion endomorphism of `X` is an isomorphism. -/
  isIso_of_isClosedImmersion : ∀ (f : X ⟶ X) [IsClosedImmersion f], f ≫ π = π → IsIso f

/-- Characterization of `IsRelClosedImmersionRigid` via closed `S`-immersion endomorphisms. -/
@[grind =] theorem isRelClosedImmersionRigid_iff {X S : Scheme.{u}} (π : X ⟶ S) :
    π.IsRelClosedImmersionRigid ↔
      ∀ (f : X ⟶ X) [IsClosedImmersion f], f ≫ π = π → IsIso f :=
  ⟨fun h ↦ h.isIso_of_isClosedImmersion, fun h ↦ ⟨h⟩⟩

/-- Every absolutely closed-immersion rigid scheme `X` is relatively closed-immersion rigid over
any base scheme `S`. -/
instance instIsRelClosedImmersionRigidOfIsClosedImmersionRigid {X S : Scheme.{u}} (π : X ⟶ S)
    [IsClosedImmersionRigid X] : π.IsRelClosedImmersionRigid where
  isIso_of_isClosedImmersion f _ _ := IsClosedImmersionRigid.isIso_of_isClosedImmersion f

/-- Relative closed-immersion rigidity transfers across isomorphisms in `Over S`. -/
theorem IsRelClosedImmersionRigid.of_overIso {S X Y : Scheme.{u}} {πX : X ⟶ S} {πY : Y ⟶ S}
    [πX.IsRelClosedImmersionRigid] (e : Over.mk πX ≅ Over.mk πY) :
    πY.IsRelClosedImmersionRigid where
  isIso_of_isClosedImmersion g _ hg := by
    let e' : X ≅ Y := (Over.forget S).mapIso e
    let f : X ⟶ X := e'.hom ≫ g ≫ e'.inv
    have : IsClosedImmersion f := inferInstance
    have hfπ : f ≫ πX = πX := by
      have he_hom : e'.hom ≫ πY = πX := e.hom.w
      have he_inv : e'.inv ≫ πX = πY := e.inv.w
      simp [f, Category.assoc, he_inv, hg, he_hom]
    have : IsIso f := IsRelClosedImmersionRigid.isIso_of_isClosedImmersion (π := πX) f hfπ
    have hg_eq : g = e'.inv ≫ f ≫ e'.hom := by simp [f]
    rw [hg_eq]; infer_instance

/-- Isomorphic objects in `Over S` satisfy `IsRelClosedImmersionRigid` simultaneously. -/
theorem isRelClosedImmersionRigid_congr_overIso {S X Y : Scheme.{u}} {πX : X ⟶ S} {πY : Y ⟶ S}
    (e : Over.mk πX ≅ Over.mk πY) :
    πX.IsRelClosedImmersionRigid ↔ πY.IsRelClosedImmersionRigid :=
  ⟨fun _ ↦ IsRelClosedImmersionRigid.of_overIso e,
    fun _ ↦ IsRelClosedImmersionRigid.of_overIso e.symm⟩

/-- An `S`-endomorphism `f : X ⟶ X` (`f ≫ π = π`) is an isomorphism on `X` if and only if its
restriction to `π ⁻¹ᵁ U i` is an isomorphism across an open cover `⨆ i, U i = ⊤` of `S`. -/
theorem isIso_iff_forall_resLE_of_iSup_eq_top {X S : Scheme.{u}} (π : X ⟶ S) (f : X ⟶ X)
    (hfπ : f ≫ π = π) {ι : Type*} (U : ι → S.Opens) (hU : ⨆ i, U i = ⊤) :
    IsIso f ↔ ∀ i, IsIso (f.resLE (π ⁻¹ᵁ U i) (π ⁻¹ᵁ U i)
      (by rw [← Scheme.Hom.comp_preimage, hfπ])) := by
  have hcov : (⨆ i, π ⁻¹ᵁ U i) = ⊤ := by
    rw [← Scheme.Hom.preimage_iSup, hU, Scheme.Hom.preimage_top]
  rw [← MorphismProperty.isomorphisms.iff,
    IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme)
      (fun i ↦ π ⁻¹ᵁ U i) hcov]
  refine forall_congr' fun i ↦ ?_
  rw [MorphismProperty.isomorphisms.iff]
  have heq : f ⁻¹ᵁ (π ⁻¹ᵁ U i) = π ⁻¹ᵁ U i := by rw [← Scheme.Hom.comp_preimage, hfπ]
  have hfac : f ∣_ (π ⁻¹ᵁ U i) =
      (X.isoOfEq heq).hom ≫ f.resLE (π ⁻¹ᵁ U i) (π ⁻¹ᵁ U i) heq.ge := by
    rw [← cancel_mono (π ⁻¹ᵁ U i).ι]; simp [Scheme.Hom.resLE]
  rw [hfac]
  exact ⟨fun _ ↦ by
      have hinv : f.resLE (π ⁻¹ᵁ U i) (π ⁻¹ᵁ U i) heq.ge =
          (X.isoOfEq heq).inv ≫ ((X.isoOfEq heq).hom ≫
            f.resLE (π ⁻¹ᵁ U i) (π ⁻¹ᵁ U i) heq.ge) := by simp
      rw [hinv]; infer_instance,
    fun _ ↦ inferInstance⟩

/-- **Zariski-local ascent at the target** for relative closed-immersion rigidity along an open
cover `⨆ i, U i = ⊤` of `S`. -/
theorem IsRelClosedImmersionRigid.of_iSup_eq_top {X S : Scheme.{u}} {π : X ⟶ S}
    {ι : Type*} (U : ι → S.Opens) (hU : ⨆ i, U i = ⊤)
    (h : ∀ i, (π ∣_ U i).IsRelClosedImmersionRigid) :
    π.IsRelClosedImmersionRigid where
  isIso_of_isClosedImmersion f _ hfπ := by
    rw [isIso_iff_forall_resLE_of_iSup_eq_top π f hfπ U hU]
    intro i
    have heq : f ⁻¹ᵁ (π ⁻¹ᵁ U i) = π ⁻¹ᵁ U i := by rw [← Scheme.Hom.comp_preimage, hfπ]
    let fU := f.resLE (π ⁻¹ᵁ U i) (π ⁻¹ᵁ U i) heq.ge
    have hfac : fU = (X.isoOfEq heq).inv ≫ (f ∣_ (π ⁻¹ᵁ U i)) := by
      rw [← cancel_mono (π ⁻¹ᵁ U i).ι]; simp [fU, Scheme.Hom.resLE]
    have : IsClosedImmersion fU := by rw [hfac]; infer_instance
    have hfU_π : fU ≫ (π ∣_ U i) = π ∣_ U i := by
      rw [← cancel_mono (U i).ι, Category.assoc, morphismRestrict_ι,
        Scheme.Hom.resLE_comp_ι_assoc, hfπ]
    exact (h i).isIso_of_isClosedImmersion fU hfU_π

/-- Open-cover form of `IsRelClosedImmersionRigid.of_iSup_eq_top`. -/
theorem IsRelClosedImmersionRigid.of_openCover {X S : Scheme.{u}} {π : X ⟶ S}
    (𝒰 : S.OpenCover) (h : ∀ i : 𝒰.I₀, (π ∣_ (𝒰.f i).opensRange).IsRelClosedImmersionRigid) :
    π.IsRelClosedImmersionRigid :=
  IsRelClosedImmersionRigid.of_iSup_eq_top (fun i : 𝒰.I₀ ↦ (𝒰.f i).opensRange) 𝒰.iSup_opensRange h
end Scheme.Hom
end AlgebraicGeometry
end
