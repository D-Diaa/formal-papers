module

public import PaperLib.RingTheory.QuasiFrobenius.Nakayama
public import Mathlib.SetTheory.Cardinal.Finite

import PaperLib.RingTheory.LocalRing.Semilocal.Basic
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Quotient.Card
import Mathlib.RingTheory.Ideal.Prod
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.RingTheory.SimpleRing.Matrix
import TauCeti.RingTheory.Idempotents.Simple.Basic
import TauCeti.RingTheory.Semisimple.MatrixDivisionRing

/-!
# Frobenius Rings, Dual Cardinality, and Sesquilinear Submodule Duality

An Artinian self-injective (quasi-Frobenius) ring `R` is **Frobenius** (`Ring.IsFrobenius R`) when
its left socle `TauCeti.socle R R` is isomorphic as a left `R`-module to the radical quotient
`R ⧸ Ring.jacobson R`. For a Frobenius ring `R` and a finite left `R`-module `M`, the `R`-dual
`M →ₗ[R] R` has the same cardinality as `M`, and every nondegenerate sesquilinear pairing satisfies
the double-orthogonal and cardinality-product duality of Szabo and Wood.

## Main declarations

* `Ring.IsFrobenius`, `Ring.isFrobenius_iff`, `Ring.IsFrobenius.of_isSemisimpleRing`,
  `Ring.IsFrobenius.of_divisionRing`, `RingEquiv.isFrobenius`, `RingEquiv.isFrobenius_iff`,
  `Ring.IsFrobenius.prod`, `Ring.isFrobenius_prod_iff`: definition and permanence of Frobenius
  rings.
* `CommRing.isFrobenius_of_isQuasiFrobenius`, `CommRing.isFrobenius_iff_isQuasiFrobenius`,
  `Ring.instIsFrobeniusZMod`, `AdjoinRoot.isFrobenius`, `Matrix.isFrobenius`: every commutative
  quasi-Frobenius ring (in particular `ZMod n` and `AdjoinRoot g`) and every matrix ring over a
  division ring is Frobenius, plus concrete positive and negative witnesses.
* `IsSemisimpleRing.natCard_linearMap_self_of_isSimpleModule`,
  `Ring.IsFrobenius.natCard_linearMap_of_isSimpleModule`,
  `Ring.linearMapQuotientEquivSubmoduleVanish`,
  `Ring.natCard_linearMap_eq_mul_of_isLeftSelfInjective`, `Ring.IsFrobenius.natCard_linearMap_eq`:
  Wedderburn--Artin dual cardinality for simple modules and the full dual-cardinality equality
  `Nat.card (M →ₗ[R] R) = Nat.card M` for finite modules over a Frobenius ring.
* `Ring.leftOrtho`, `Ring.rightOrtho`, `Ring.IsFrobenius.sesquilinearDual_eq_and_card_mul`,
  `Ring.sesquilinearDual_zmod_four_witness`: left and right orthogonals for a `ζ`-sesquilinear
  pairing, the Szabo--Wood double-orthogonal and product-cardinality theorem, and a concrete
  witness over `ZMod 4`.
-/

@[expose] public section

open scoped Pointwise

universe u v w

/-! ### Frobenius rings and basic permanence properties -/

namespace Ring

section Defs

variable (R : Type u) [Ring R]

/-- A ring `R` is **Frobenius** if it is quasi-Frobenius and its left socle is isomorphic as a
left `R`-module to the radical quotient `R ⧸ Ring.jacobson R`. -/
class IsFrobenius : Prop extends IsQuasiFrobenius R where
  /-- The left socle of `R` is `R`-linearly isomorphic to `R ⧸ Ring.jacobson R`. -/
  socle_equiv_quotient_jacobson :
    Nonempty (TauCeti.socle R R ≃ₗ[R] (R ⧸ Ring.jacobson R))

end Defs

section BasicAPI

variable {R : Type u} [Ring R]

/-- A ring `R` is Frobenius if and only if it is quasi-Frobenius and `TauCeti.socle R R` is
`R`-linearly isomorphic to `R ⧸ Ring.jacobson R`. -/
@[simp, grind =]
theorem isFrobenius_iff :
    IsFrobenius R ↔
      IsQuasiFrobenius R ∧ Nonempty (TauCeti.socle R R ≃ₗ[R] (R ⧸ Ring.jacobson R)) :=
  ⟨fun h ↦ ⟨h.toIsQuasiFrobenius, h.socle_equiv_quotient_jacobson⟩,
    fun ⟨hQF, hIso⟩ ↦ { toIsQuasiFrobenius := hQF, socle_equiv_quotient_jacobson := hIso }⟩

variable (R) in
/-- Every semisimple ring is Frobenius: it is quasi-Frobenius with `socle R R = ⊤` and
`Ring.jacobson R = ⊥`. -/
theorem IsFrobenius.of_isSemisimpleRing [IsSemisimpleRing R] : IsFrobenius R :=
  { toIsQuasiFrobenius := IsQuasiFrobenius.of_isSemisimpleRing R
    socle_equiv_quotient_jacobson := ⟨by
      have hs : TauCeti.socle R R = ⊤ := TauCeti.socle_eq_top
      have hj : Ring.jacobson R = ⊥ := IsSemisimpleRing.jacobson_eq_bot R
      have eq₁ : TauCeti.socle R R ≃ₗ[R] R :=
        LinearEquiv.trans (LinearEquiv.ofEq _ _ hs) Submodule.topEquiv
      have eq₂ : R ≃ₗ[R] (R ⧸ Ring.jacobson R) :=
        LinearEquiv.trans (Submodule.quotEquivOfEqBot ⊥ rfl).symm
          (Submodule.quotEquivOfEq _ _ hj).symm
      exact LinearEquiv.trans eq₁ eq₂⟩ }

/-- Low-priority instance promoting any semisimple ring (and hence any division ring or subsingleton
ring) to a Frobenius ring. -/
instance (priority := 100) instIsFrobeniusOfIsSemisimpleRing [IsSemisimpleRing R] :
    IsFrobenius R :=
  IsFrobenius.of_isSemisimpleRing R

/-- Every division ring is Frobenius. -/
theorem IsFrobenius.of_divisionRing (D : Type u) [DivisionRing D] : IsFrobenius D :=
  inferInstance

end BasicAPI

end Ring

/-! ### Ring-isomorphism invariance and binary direct products -/

namespace RingEquiv

/-- Transport `Ring.IsFrobenius` along a ring isomorphism `e : R ≃+* S`. -/
protected theorem isFrobenius {R : Type u} {S : Type v} [Ring R] [Ring S]
    (e : R ≃+* S) [h : Ring.IsFrobenius R] : Ring.IsFrobenius S := by
  have hinv : RingHomInvPair (e : R →+* S) (e.symm : S →+* R) := RingHomInvPair.of_ringEquiv e
  have hinvsym : RingHomInvPair (e.symm : S →+* R) (e : R →+* S) := hinv.symm
  let l : R ≃ₛₗ[(e : R →+* S)] S := e.toSemilinearEquiv
  have hsoc_eq : (TauCeti.socle R R).map l.toLinearMap = TauCeti.socle S S := by
    refine le_antisymm ?_ ?_
    · rw [TauCeti.le_socle_iff_isSemisimpleModule]
      exact (l.submoduleMap (TauCeti.socle R R) :
        TauCeti.socle R R ≃ₛₗ[(e : R →+* S)]
          (TauCeti.socle R R).map l.toLinearMap).toLinearMap.isSemisimpleModule_iff_of_bijective
        (LinearEquiv.bijective _) |>.mp TauCeti.isSemisimpleModule_socle
    · rw [TauCeti.socle_le_iff]
      intro M hM
      let N : Submodule R R := M.comap l.toLinearMap
      have hNmap : N.map l.toLinearMap = M := Submodule.map_comap_eq_self
        (by rw [LinearMap.range_eq_top.mpr l.surjective]; exact le_top)
      have hNsimple : IsSimpleModule R N := by
        let eqN : N ≃ₛₗ[(e : R →+* S)] M :=
          (l.submoduleMap N).trans (LinearEquiv.ofEq _ _ hNmap)
        exact (eqN.toLinearMap.isSimpleModule_iff_of_bijective eqN.bijective).mpr hM
      rw [← hNmap]
      exact Submodule.map_mono (TauCeti.le_socle hNsimple)
  obtain ⟨α⟩ := h.socle_equiv_quotient_jacobson
  let eSoc : TauCeti.socle R R ≃ₛₗ[(e : R →+* S)] TauCeti.socle S S :=
    (l.submoduleMap (TauCeti.socle R R)).trans (LinearEquiv.ofEq _ _ hsoc_eq)
  let q := PaperLib.RingEquiv.quotientJacobson e
  let β : TauCeti.socle S S ≃ₗ[S] (S ⧸ Ring.jacobson S) :=
    { toFun := fun y ↦ q (α (eSoc.symm y))
      invFun := fun z ↦ eSoc (α.symm (q.symm z))
      left_inv := fun y ↦ by simp
      right_inv := fun z ↦ by simp
      map_add' := fun y₁ y₂ ↦ by simp [map_add]
      map_smul' := fun s y ↦ by
        change q (α (eSoc.symm (s • y))) = s • q (α (eSoc.symm y))
        have h1 : eSoc.symm (s • y) = e.symm s • eSoc.symm y := by
          apply eSoc.injective
          apply Subtype.ext
          change (eSoc (eSoc.symm (s • y))).1 = (eSoc (e.symm s • eSoc.symm y)).1
          rw [eSoc.apply_symm_apply]
          have h2 : (eSoc (e.symm s • eSoc.symm y)).1 =
              e (e.symm s * (eSoc.symm y).1) := rfl
          have hy : e (eSoc.symm y).1 = y.1 := by
            rw [show e (eSoc.symm y).1 = (eSoc (eSoc.symm y)).1 from rfl, eSoc.apply_symm_apply]
          rw [h2, map_mul, e.apply_symm_apply, hy]
          rfl
        rw [h1, α.map_smul]
        obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (α (eSoc.symm y))
        rw [← hr]
        change q (e.symm s • Ideal.Quotient.mk (Ring.jacobson R) r) =
          s • q (Ideal.Quotient.mk (Ring.jacobson R) r)
        have hmk : e.symm s • Ideal.Quotient.mk (Ring.jacobson R) r =
            Ideal.Quotient.mk (Ring.jacobson R) (e.symm s * r) := rfl
        rw [hmk, PaperLib.RingEquiv.quotientJacobson_mk, PaperLib.RingEquiv.quotientJacobson_mk,
          map_mul, e.apply_symm_apply]
        rfl }
  exact { toIsQuasiFrobenius := e.isQuasiFrobenius, socle_equiv_quotient_jacobson := ⟨β⟩ }

/-- Being Frobenius is invariant under ring isomorphism. -/
theorem isFrobenius_iff {R : Type u} {S : Type v} [Ring R] [Ring S] (e : R ≃+* S) :
    Ring.IsFrobenius R ↔ Ring.IsFrobenius S :=
  ⟨fun _ ↦ e.isFrobenius, fun _ ↦ e.symm.isFrobenius⟩

end RingEquiv

namespace Ring

section Prod

private theorem socle_prod_self (R : Type u) (S : Type v) [Ring R] [Ring S] :
    TauCeti.socle (R × S) (R × S) = Ideal.prod (TauCeti.socle R R) (TauCeti.socle S S) := by
  let _ : Module (R × S) (TauCeti.socle R R) := Module.compHom _ (RingHom.fst R S)
  let _ : Module (R × S) (TauCeti.socle S S) := Module.compHom _ (RingHom.snd R S)
  have hsurj₁ : RingHomSurjective (RingHom.fst R S) := ⟨Prod.fst_surjective⟩
  have hsurj₂ : RingHomSurjective (RingHom.snd R S) := ⟨Prod.snd_surjective⟩
  have hsemi₁ : IsSemisimpleModule (R × S) (TauCeti.socle R R) := by
    let f : TauCeti.socle R R →ₛₗ[RingHom.fst R S] TauCeti.socle R R :=
      { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    exact (f.isSemisimpleModule_iff_of_bijective Function.bijective_id).mpr
      TauCeti.isSemisimpleModule_socle
  have hsemi₂ : IsSemisimpleModule (R × S) (TauCeti.socle S S) := by
    let f : TauCeti.socle S S →ₛₗ[RingHom.snd R S] TauCeti.socle S S :=
      { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    exact (f.isSemisimpleModule_iff_of_bijective Function.bijective_id).mpr
      TauCeti.isSemisimpleModule_socle
  have hinl : IsSemisimpleModule (R × S)
      (LinearMap.range (LinearMap.inl (R × S) (TauCeti.socle R R) (TauCeti.socle S S))) :=
    IsSemisimpleModule.range _
  have hinr : IsSemisimpleModule (R × S)
      (LinearMap.range (LinearMap.inr (R × S) (TauCeti.socle R R) (TauCeti.socle S S))) :=
    IsSemisimpleModule.range _
  have htop : IsSemisimpleModule (R × S)
      (⊤ : Submodule (R × S) (TauCeti.socle R R × TauCeti.socle S S)) := by
    rw [← LinearMap.sup_range_inl_inr]
    exact IsSemisimpleModule.sup hinl hinr
  have hsemiProd : IsSemisimpleModule (R × S) (TauCeti.socle R R × TauCeti.socle S S) :=
    IsSemisimpleModule.congr Submodule.topEquiv.symm
  have hle₁ : Ideal.prod (TauCeti.socle R R) (TauCeti.socle S S) ≤
      TauCeti.socle (R × S) (R × S) := by
    rw [TauCeti.le_socle_iff_isSemisimpleModule]
    let e : Ideal.prod (TauCeti.socle R R) (TauCeti.socle S S) ≃ₗ[R × S]
        (TauCeti.socle R R × TauCeti.socle S S) :=
      { toFun := fun q ↦ (⟨q.1.1, q.2.1⟩, ⟨q.1.2, q.2.2⟩)
        invFun := fun p ↦ ⟨(p.1.1, p.2.1), ⟨p.1.2, p.2.2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact IsSemisimpleModule.congr e
  refine le_antisymm ?_ hle₁
  let soc := TauCeti.socle (R × S) (R × S)
  let I₁ : Ideal R := Ideal.map (RingHom.fst R S) soc
  let I₂ : Ideal S := Ideal.map (RingHom.snd R S) soc
  have hprod : soc = Ideal.prod I₁ I₂ := Ideal.ideal_prod_eq soc
  have hmem_fst : ∀ x : I₁, (x.1, (0 : S)) ∈ soc := fun x ↦ by
    rw [hprod]
    exact ⟨x.2, Ideal.zero_mem I₂⟩
  have hmem_snd : ∀ y : I₂, ((0 : R), y.1) ∈ soc := fun y ↦ by
    rw [hprod]
    exact ⟨Ideal.zero_mem I₁, y.2⟩
  have hI₁ : I₁ ≤ TauCeti.socle R R := by
    rw [TauCeti.le_socle_iff_isSemisimpleModule]
    let _ : Module (R × S) I₁ := Module.compHom _ (RingHom.fst R S)
    let ι : I₁ →ₗ[R × S] soc :=
      { toFun := fun x ↦ ⟨(x.1, 0), hmem_fst x⟩
        map_add' := fun a b ↦ Subtype.ext (Prod.ext rfl (add_zero 0).symm)
        map_smul' := fun r x ↦ Subtype.ext (Prod.ext rfl (mul_zero r.2).symm) }
    have hι : Function.Injective ι := fun a b hab ↦
      Subtype.ext (congrArg (fun z : soc ↦ z.1.1) hab)
    have hsemiI₁ : IsSemisimpleModule (R × S) I₁ := IsSemisimpleModule.of_injective ι hι
    let f : I₁ →ₛₗ[RingHom.fst R S] I₁ :=
      { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    exact (f.isSemisimpleModule_iff_of_bijective Function.bijective_id).mp hsemiI₁
  have hI₂ : I₂ ≤ TauCeti.socle S S := by
    rw [TauCeti.le_socle_iff_isSemisimpleModule]
    let _ : Module (R × S) I₂ := Module.compHom _ (RingHom.snd R S)
    let ι : I₂ →ₗ[R × S] soc :=
      { toFun := fun y ↦ ⟨(0, y.1), hmem_snd y⟩
        map_add' := fun a b ↦ Subtype.ext (Prod.ext (add_zero 0).symm rfl)
        map_smul' := fun r y ↦ Subtype.ext (Prod.ext (mul_zero r.1).symm rfl) }
    have hι : Function.Injective ι := fun a b hab ↦
      Subtype.ext (congrArg (fun z : soc ↦ z.1.2) hab)
    have hsemiI₂ : IsSemisimpleModule (R × S) I₂ := IsSemisimpleModule.of_injective ι hι
    let f : I₂ →ₛₗ[RingHom.snd R S] I₂ :=
      { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    exact (f.isSemisimpleModule_iff_of_bijective Function.bijective_id).mp hsemiI₂
  change soc ≤ Ideal.prod (TauCeti.socle R R) (TauCeti.socle S S)
  rw [hprod]
  exact Ideal.prod_mono hI₁ hI₂

private theorem mem_socle_prod_iff_components {R : Type u} {S : Type v} [Ring R] [Ring S]
    {x : R × S} :
    x ∈ TauCeti.socle (R × S) (R × S) ↔
      x.1 ∈ TauCeti.socle R R ∧ x.2 ∈ TauCeti.socle S S := by
  rw [socle_prod_self R S, Ideal.mem_prod]

private theorem quotientJacobsonProdEquiv_smul {R : Type u} {S : Type v} [Ring R] [Ring S]
    (r : R) (s : S) (q : (R × S) ⧸ Ring.jacobson (R × S)) :
    PaperLib.Ring.quotientJacobsonProdEquiv R S ((r, s) • q) =
      (r • (PaperLib.Ring.quotientJacobsonProdEquiv R S q).1,
        s • (PaperLib.Ring.quotientJacobsonProdEquiv R S q).2) := by
  obtain ⟨⟨a, b⟩, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [PaperLib.Ring.quotientJacobsonProdEquiv_mk]
  change PaperLib.Ring.quotientJacobsonProdEquiv R S
      (Ideal.Quotient.mk (Ring.jacobson (R × S)) (r * a, s * b)) =
    (r • Ideal.Quotient.mk (Ring.jacobson R) a, s • Ideal.Quotient.mk (Ring.jacobson S) b)
  rw [PaperLib.Ring.quotientJacobsonProdEquiv_mk]
  rfl

/-- A binary product `R × S` of Frobenius rings is Frobenius. -/
theorem IsFrobenius.prod {R : Type u} {S : Type v} [Ring R] [Ring S]
    [hR : IsFrobenius R] [hS : IsFrobenius S] : IsFrobenius (R × S) := by
  obtain ⟨e₁⟩ := hR.socle_equiv_quotient_jacobson
  obtain ⟨e₂⟩ := hS.socle_equiv_quotient_jacobson
  let eqv : TauCeti.socle (R × S) (R × S) ≃ₗ[R × S] ((R × S) ⧸ Ring.jacobson (R × S)) :=
    { toFun := fun x ↦
        let hx := mem_socle_prod_iff_components.mp x.2
        (PaperLib.Ring.quotientJacobsonProdEquiv R S).symm (e₁ ⟨x.1.1, hx.1⟩, e₂ ⟨x.1.2, hx.2⟩)
      invFun := fun q ↦
        let p := PaperLib.Ring.quotientJacobsonProdEquiv R S q
        ⟨((e₁.symm p.1).1, (e₂.symm p.2).1),
          mem_socle_prod_iff_components.mpr ⟨(e₁.symm p.1).2, (e₂.symm p.2).2⟩⟩
      left_inv := fun ⟨⟨a, b⟩, hab⟩ ↦ Subtype.ext <| by
        simp only [RingEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
      right_inv := fun q ↦ by
        apply (PaperLib.Ring.quotientJacobsonProdEquiv R S).injective
        rw [RingEquiv.apply_symm_apply]
        exact Prod.ext (e₁.apply_symm_apply _) (e₂.apply_symm_apply _)
      map_add' := fun x y ↦ by
        apply (PaperLib.Ring.quotientJacobsonProdEquiv R S).injective
        rw [map_add, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply,
          RingEquiv.apply_symm_apply]
        have hx1 : (⟨(x + y).1.1, (mem_socle_prod_iff_components.mp (x + y).2).1⟩ :
            TauCeti.socle R R) =
          ⟨x.1.1, (mem_socle_prod_iff_components.mp x.2).1⟩ +
            ⟨y.1.1, (mem_socle_prod_iff_components.mp y.2).1⟩ := rfl
        have hx2 : (⟨(x + y).1.2, (mem_socle_prod_iff_components.mp (x + y).2).2⟩ :
            TauCeti.socle S S) =
          ⟨x.1.2, (mem_socle_prod_iff_components.mp x.2).2⟩ +
            ⟨y.1.2, (mem_socle_prod_iff_components.mp y.2).2⟩ := rfl
        rw [hx1, hx2, map_add, map_add, Prod.mk_add_mk]
      map_smul' := fun ⟨r, s⟩ x ↦ by
        apply (PaperLib.Ring.quotientJacobsonProdEquiv R S).injective
        rw [RingHom.id_apply, quotientJacobsonProdEquiv_smul, RingEquiv.apply_symm_apply,
          RingEquiv.apply_symm_apply]
        have hs1 : (⟨((r, s) • x).1.1, (mem_socle_prod_iff_components.mp ((r, s) • x).2).1⟩ :
            TauCeti.socle R R) = r • ⟨x.1.1, (mem_socle_prod_iff_components.mp x.2).1⟩ := rfl
        have hs2 : (⟨((r, s) • x).1.2, (mem_socle_prod_iff_components.mp ((r, s) • x).2).2⟩ :
            TauCeti.socle S S) = s • ⟨x.1.2, (mem_socle_prod_iff_components.mp x.2).2⟩ := rfl
        rw [hs1, hs2, e₁.map_smul, e₂.map_smul] }
  exact { toIsQuasiFrobenius := inferInstance, socle_equiv_quotient_jacobson := ⟨eqv⟩ }

/-- Binary product of Frobenius rings is Frobenius. -/
instance instIsFrobeniusProd {R : Type u} {S : Type v} [Ring R] [Ring S]
    [IsFrobenius R] [IsFrobenius S] : IsFrobenius (R × S) :=
  IsFrobenius.prod

/-- A binary product `R × S` is Frobenius if and only if both `R` and `S` are Frobenius. -/
@[grind =]
theorem isFrobenius_prod_iff {R : Type u} {S : Type v} [Ring R] [Ring S] :
    IsFrobenius (R × S) ↔ IsFrobenius R ∧ IsFrobenius S := by
  refine ⟨fun h ↦ ?_, fun ⟨_, _⟩ ↦ inferInstance⟩
  obtain ⟨hQF₁, hQF₂⟩ := isQuasiFrobenius_prod_iff.mp h.toIsQuasiFrobenius
  obtain ⟨e⟩ := h.socle_equiv_quotient_jacobson
  let p := PaperLib.Ring.quotientJacobsonProdEquiv R S
  let ι₁ (x : TauCeti.socle R R) : TauCeti.socle (R × S) (R × S) :=
    ⟨(x.1, 0), mem_socle_prod_iff_components.mpr ⟨x.2, Ideal.zero_mem _⟩⟩
  let ι₂ (y : TauCeti.socle S S) : TauCeti.socle (R × S) (R × S) :=
    ⟨(0, y.1), mem_socle_prod_iff_components.mpr ⟨Ideal.zero_mem _, y.2⟩⟩
  have hι₁_smul : ∀ x : TauCeti.socle R R, ((1 : R), (0 : S)) • ι₁ x = ι₁ x := fun x ↦ by
    ext <;> simp [ι₁, smul_eq_mul]
  have hι₂_smul : ∀ y : TauCeti.socle S S, ((0 : R), (1 : S)) • ι₂ y = ι₂ y := fun y ↦ by
    ext <;> simp [ι₂, smul_eq_mul]
  have hp₁_snd : ∀ x : TauCeti.socle R R, (p (e (ι₁ x))).2 = 0 := fun x ↦ by
    have hfix : (p (e (ι₁ x))).2 = (p (e (((1 : R), (0 : S)) • ι₁ x))).2 := by
      rw [hι₁_smul]
    rw [e.map_smul, quotientJacobsonProdEquiv_smul, zero_smul] at hfix
    exact hfix
  have hp₂_fst : ∀ y : TauCeti.socle S S, (p (e (ι₂ y))).1 = 0 := fun y ↦ by
    have hfix : (p (e (ι₂ y))).1 = (p (e (((0 : R), (1 : S)) • ι₂ y))).1 := by
      rw [hι₂_smul]
    rw [e.map_smul, quotientJacobsonProdEquiv_smul, zero_smul] at hfix
    exact hfix
  have hback₁ : ∀ z : R ⧸ Ring.jacobson R, (e.symm (p.symm (z, 0))).1.2 = 0 := fun z ↦ by
    have hq : ((1 : R), (0 : S)) • p.symm (z, 0) = p.symm (z, 0) := by
      apply p.injective
      rw [quotientJacobsonProdEquiv_smul, p.apply_symm_apply, one_smul, zero_smul]
    have hfix : ((1 : R), (0 : S)) • e.symm (p.symm (z, 0)) = e.symm (p.symm (z, 0)) := by
      rw [← e.symm.map_smul, hq]
    simpa [smul_eq_mul] using congrArg (fun w : TauCeti.socle (R × S) (R × S) ↦ w.1.2) hfix.symm
  have hback₂ : ∀ z : S ⧸ Ring.jacobson S, (e.symm (p.symm (0, z))).1.1 = 0 := fun z ↦ by
    have hq : ((0 : R), (1 : S)) • p.symm (0, z) = p.symm (0, z) := by
      apply p.injective
      rw [quotientJacobsonProdEquiv_smul, p.apply_symm_apply, zero_smul, one_smul]
    have hfix : ((0 : R), (1 : S)) • e.symm (p.symm (0, z)) = e.symm (p.symm (0, z)) := by
      rw [← e.symm.map_smul, hq]
    simpa [smul_eq_mul] using congrArg (fun w : TauCeti.socle (R × S) (R × S) ↦ w.1.1) hfix.symm
  let eq₁ : TauCeti.socle R R ≃ₗ[R] (R ⧸ Ring.jacobson R) :=
    { toFun := fun x ↦ (p (e (ι₁ x))).1
      invFun := fun z ↦
        ⟨(e.symm (p.symm (z, 0))).1.1,
          (mem_socle_prod_iff_components.mp (e.symm (p.symm (z, 0))).2).1⟩
      left_inv := fun x ↦ Subtype.ext <| by
        have hpe : p (e (ι₁ x)) = ((p (e (ι₁ x))).1, 0) := Prod.ext rfl (hp₁_snd x)
        have h' := congrArg (fun w ↦ (e.symm (p.symm w)).1.1) hpe.symm
        simpa [ι₁] using h'
      right_inv := fun z ↦ by
        have hi : ι₁ ⟨(e.symm (p.symm (z, 0))).1.1,
            (mem_socle_prod_iff_components.mp (e.symm (p.symm (z, 0))).2).1⟩ =
            e.symm (p.symm (z, 0)) := by
          ext <;> simp [ι₁, hback₁ z]
        dsimp only
        rw [hi, e.apply_symm_apply, p.apply_symm_apply]
      map_add' := fun x₁ x₂ ↦ by
        have hadd : ι₁ (x₁ + x₂) = ι₁ x₁ + ι₁ x₂ :=
          Subtype.ext (Prod.ext rfl (add_zero 0).symm)
        rw [hadd, map_add, map_add, Prod.fst_add]
      map_smul' := fun r x ↦ by
        have hsm : ι₁ (r • x) = (r, (0 : S)) • ι₁ x := by ext <;> simp [ι₁, smul_eq_mul]
        rw [hsm, e.map_smul, quotientJacobsonProdEquiv_smul]
        rfl }
  let eq₂ : TauCeti.socle S S ≃ₗ[S] (S ⧸ Ring.jacobson S) :=
    { toFun := fun y ↦ (p (e (ι₂ y))).2
      invFun := fun z ↦
        ⟨(e.symm (p.symm (0, z))).1.2,
          (mem_socle_prod_iff_components.mp (e.symm (p.symm (0, z))).2).2⟩
      left_inv := fun y ↦ Subtype.ext <| by
        have hpe : p (e (ι₂ y)) = (0, (p (e (ι₂ y))).2) := Prod.ext (hp₂_fst y) rfl
        have h' := congrArg (fun w ↦ (e.symm (p.symm w)).1.2) hpe.symm
        simpa [ι₂] using h'
      right_inv := fun z ↦ by
        have hi : ι₂ ⟨(e.symm (p.symm (0, z))).1.2,
            (mem_socle_prod_iff_components.mp (e.symm (p.symm (0, z))).2).2⟩ =
            e.symm (p.symm (0, z)) := by
          ext <;> simp [ι₂, hback₂ z]
        dsimp only
        rw [hi, e.apply_symm_apply, p.apply_symm_apply]
      map_add' := fun y₁ y₂ ↦ by
        have hadd : ι₂ (y₁ + y₂) = ι₂ y₁ + ι₂ y₂ :=
          Subtype.ext (Prod.ext (add_zero 0).symm rfl)
        rw [hadd, map_add, map_add, Prod.snd_add]
      map_smul' := fun s y ↦ by
        have hsm : ι₂ (s • y) = ((0 : R), s) • ι₂ y := by ext <;> simp [ι₂, smul_eq_mul]
        rw [hsm, e.map_smul, quotientJacobsonProdEquiv_smul]
        rfl }
  exact ⟨{ toIsQuasiFrobenius := hQF₁, socle_equiv_quotient_jacobson := ⟨eq₁⟩ },
    { toIsQuasiFrobenius := hQF₂, socle_equiv_quotient_jacobson := ⟨eq₂⟩ }⟩

end Prod

end Ring

/-! ### Commutative quasi-Frobenius rings are Frobenius -/

section CommFrobenius

private theorem linearEquiv_quotient_annihilator_of_isSimpleModule {R : Type u} [CommRing R]
    (M : Type v) [AddCommGroup M] [Module R M] [IsSimpleModule R M] :
    Nonempty (M ≃ₗ[R] (R ⧸ Module.annihilator R M)) := by
  have hnt := IsSimpleModule.nontrivial R M
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  let f := LinearMap.toSpanSingleton R M m
  have hf : Function.Surjective f := IsSimpleModule.toSpanSingleton_surjective R hm
  have hker : LinearMap.ker f = Module.annihilator R M := by
    ext r
    simp only [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, Module.mem_annihilator, f]
    refine ⟨fun hr x ↦ ?_, fun h ↦ h m⟩
    obtain ⟨s, rfl⟩ := hf x
    change r • (s • m) = 0
    rw [smul_smul, mul_comm, ← smul_smul, hr, smul_zero]
  exact ⟨(f.quotKerEquivOfSurjective hf).symm.trans (Submodule.quotEquivOfEq _ _ hker)⟩

private theorem socle_pi_eq {R : Type u} [Ring R] {n : ℕ} (M : Fin n → Type v)
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] :
    TauCeti.socle R (∀ i, M i) = Submodule.pi Set.univ fun i ↦ TauCeti.socle R (M i) := by
  refine le_antisymm (fun f hf i _ ↦ ?_) (fun f hf ↦ ?_)
  · exact TauCeti.map_socle_le (LinearMap.proj i) ⟨f, hf, rfl⟩
  · have hsum : f = ∑ i : Fin n, LinearMap.single R M i (f i) := by
      ext j
      simp [Finset.sum_apply]
    rw [hsum]
    exact Submodule.sum_mem _ fun i _ ↦
      TauCeti.map_socle_le (LinearMap.single R M i) ⟨f i, hf i trivial, rfl⟩

private theorem jacobson_smul_top_pi_eq {R : Type u} [Ring R] {n : ℕ} (M : Fin n → Type v)
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] :
    Ring.jacobson R • (⊤ : Submodule R (∀ i, M i)) =
      Submodule.pi Set.univ fun i ↦ Ring.jacobson R • (⊤ : Submodule R (M i)) := by
  refine le_antisymm ?_ fun f hf ↦ ?_
  · refine Submodule.smul_le.mpr fun j hj f _ i _ ↦ ?_
    exact Submodule.smul_mem_smul hj Submodule.mem_top
  · have hsum : f = ∑ i : Fin n, LinearMap.single R M i (f i) := by
      ext j
      simp [Finset.sum_apply]
    rw [hsum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    have him : LinearMap.single R M i (f i) ∈
        (Ring.jacobson R • (⊤ : Submodule R (M i))).map (LinearMap.single R M i) :=
      Submodule.mem_map_of_mem (hf i trivial)
    rw [Submodule.map_smul''] at him
    exact (Submodule.smul_mono le_rfl le_top) him

private theorem jacobson_smul_top_self_eq (R : Type u) [Ring R] :
    Ring.jacobson R • (⊤ : Submodule R R) = Ring.jacobson R := by
  refine le_antisymm (Submodule.smul_le.mpr fun j hj r _ ↦ Ideal.mul_mem_right r _ hj)
    fun j hj ↦ ?_
  simpa using Submodule.smul_mem_smul hj (Submodule.mem_top : (1 : R) ∈ ⊤)

private theorem isSimpleModule_linearEquiv_of_annihilator_le {R : Type u} [CommRing R]
    (M : Type v) (N : Type w) [AddCommGroup M] [Module R M] [IsSimpleModule R M]
    [AddCommGroup N] [Module R N] [IsSimpleModule R N]
    (hle : Module.annihilator R N ≤ Module.annihilator R M) : Nonempty (M ≃ₗ[R] N) := by
  have hmM : (Module.annihilator R M).IsMaximal :=
    IsSimpleModule.annihilator_isMaximal (R := R) (M := M)
  have hmN : (Module.annihilator R N).IsMaximal :=
    IsSimpleModule.annihilator_isMaximal (R := R) (M := N)
  have hmeq : Module.annihilator R N = Module.annihilator R M := hmN.eq_of_le hmM.ne_top hle
  obtain ⟨eM⟩ := linearEquiv_quotient_annihilator_of_isSimpleModule (R := R) (M := M)
  obtain ⟨eN⟩ := linearEquiv_quotient_annihilator_of_isSimpleModule (R := R) (M := N)
  exact ⟨eM.trans ((Submodule.quotEquivOfEq _ _ hmeq.symm).trans eN.symm)⟩

end CommFrobenius

namespace CommRing

/-- **Every commutative quasi-Frobenius ring is Frobenius**: decomposing `1` into primitive
orthogonal idempotents, each indecomposable summand `R eᵢ` has simple top and simple socle
annihilated by the same maximal ideal, hence isomorphic; summing over `i` gives
`TauCeti.socle R R ≃ₗ[R] (R ⧸ Ring.jacobson R)`. -/
theorem isFrobenius_of_isQuasiFrobenius {R : Type u} [CommRing R] [hQF : Ring.IsQuasiFrobenius R] :
    Ring.IsFrobenius R := by
  classical
  obtain ⟨n, e, he, hprim⟩ := TauCeti.exists_completeOrthogonalIdempotents_isPrimitiveIdempotent R
  let I (i : Fin n) : Ideal R := Ideal.span {e i}
  let S (i : Fin n) := TauCeti.socle R (I i)
  let T (i : Fin n) := (I i) ⧸ (Ring.jacobson R • (⊤ : Submodule R (I i)))
  have hS_simple : ∀ i, IsSimpleModule R (S i) :=
    fun i ↦ (hprim i).isSimpleModule_socle_span_singleton
  have hT_simple : ∀ i, IsSimpleModule R (T i) :=
    fun i ↦ (hprim i).isSimpleModule_quotient_jacobson_smul_top
  have hST : ∀ i, Nonempty (S i ≃ₗ[R] T i) := fun i ↦ by
    have hmS : (Module.annihilator R (S i)).IsMaximal :=
      IsSimpleModule.annihilator_isMaximal (R := R) (M := S i)
    have hle : Module.annihilator R (T i) ≤ Module.annihilator R (S i) := by
      intro r hr
      have hr0 : r • (Submodule.Quotient.mk ⟨e i, Ideal.mem_span_singleton_self (e i)⟩ : T i) =
          0 := Module.mem_annihilator.mp hr _
      have hr_mem : r • (⟨e i, Ideal.mem_span_singleton_self (e i)⟩ : I i) ∈
          Ring.jacobson R • (⊤ : Submodule R (I i)) :=
        (Submodule.Quotient.mk_eq_zero _).mp hr0
      have hre : r * e i ∈ Ring.jacobson R := by
        have hmap := Submodule.mem_map_of_mem (f := (I i).subtype) hr_mem
        rw [Submodule.map_smul''] at hmap
        have hle_jac : Ring.jacobson R • Submodule.map (I i).subtype ⊤ ≤ Ring.jacobson R :=
          Submodule.smul_le.mpr fun j hj x _ ↦ Ideal.mul_mem_right x _ hj
        exact hle_jac hmap
      obtain ⟨N, hN⟩ := IsSemiprimaryRing.isNilpotent (R := R)
      have hNbot : Ring.jacobson R ^ N = ⊥ := hN
      have hmem_pow : (r * e i) ^ (N + 1) ∈ Ring.jacobson R ^ N := by
        rw [pow_succ']
        exact Ideal.mul_mem_left _ (r * e i) (Ideal.pow_mem_pow hre N)
      have hpow0 : (r * e i) ^ (N + 1) = 0 := by
        rw [hNbot] at hmem_pow
        exact Ideal.mem_bot.mp hmem_pow
      have he_pow : ∀ m : ℕ, (e i) ^ (m + 1) = e i := by
        intro m
        induction m with
        | zero => simp
        | succ k hk => rw [pow_succ, hk, (he.idem i).eq]
      have hrm : r ^ (N + 1) * e i = 0 := by
        rw [← he_pow N, ← mul_pow, hpow0]
      have hpow_ann : r ^ (N + 1) ∈ Module.annihilator R (S i) :=
        Module.mem_annihilator.mpr fun x ↦ Subtype.ext <| Subtype.ext <| by
          have hxI : (x.1 : R) ∈ I i := x.1.2
          have hxe : (x.1 : R) * e i = (x.1 : R) :=
            (TauCeti.mem_span_singleton_iff_mul_eq_self (he.idem i)).mp hxI
          change r ^ (N + 1) * (x.1 : R) = 0
          calc r ^ (N + 1) * (x.1 : R)
              = r ^ (N + 1) * ((x.1 : R) * e i) := by conv_lhs => rw [← hxe]
            _ = (x.1 : R) * (r ^ (N + 1) * e i) := by ring
            _ = 0 := by rw [hrm, mul_zero]
      exact hmS.isPrime.mem_of_pow_mem (N + 1) hpow_ann
    exact @isSimpleModule_linearEquiv_of_annihilator_le R _ (S i) (T i) _ _
      (hS_simple i) _ _ (hT_simple i) hle
  let φ : ∀ i, S i ≃ₗ[R] T i := fun i ↦ (hST i).some
  let eR : (∀ i : Fin n, I i) ≃ₗ[R] R :=
    (DirectSum.linearEquivFunOnFintype R (Fin n) (fun i ↦ I i)).symm.trans
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap fun i ↦ I i) he.isInternal_span_singleton)
  let eqSoc₁ : TauCeti.socle R (∀ i, I i) ≃ₗ[R] TauCeti.socle R R := TauCeti.socleEquiv eR
  let eqSoc₂ : TauCeti.socle R (∀ i, I i) ≃ₗ[R] (∀ i, S i) :=
    (LinearEquiv.ofEq _ _ (socle_pi_eq fun i ↦ I i)).trans
      { toFun := fun f i ↦ ⟨f.1 i, f.2 i trivial⟩
        invFun := fun g ↦ ⟨fun i ↦ (g i).1, fun i _ ↦ (g i).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  let eqMid : (∀ i, S i) ≃ₗ[R] (∀ i, T i) := LinearEquiv.piCongrRight φ
  let q : (∀ i, I i) →ₗ[R] (∀ i, T i) :=
    LinearMap.pi fun i ↦ (Ring.jacobson R • (⊤ : Submodule R (I i))).mkQ ∘ₗ LinearMap.proj i
  have hq_surj : Function.Surjective q := fun g ↦ by
    choose u hu using fun i ↦ Submodule.mkQ_surjective _ (g i)
    exact ⟨u, funext fun i ↦ hu i⟩
  have hq_ker : LinearMap.ker q = Ring.jacobson R • (⊤ : Submodule R (∀ i, I i)) := by
    rw [jacobson_smul_top_pi_eq]
    ext f
    simp only [q, LinearMap.mem_ker, LinearMap.pi_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, funext_iff, Pi.zero_apply, Submodule.mem_pi, Set.mem_univ,
      forall_true_left]
    exact forall_congr' fun i ↦ Submodule.Quotient.mk_eq_zero _
  let eqTop₁ : ((∀ i, I i) ⧸ (Ring.jacobson R • (⊤ : Submodule R (∀ i, I i)))) ≃ₗ[R]
      (∀ i, T i) :=
    (Submodule.quotEquivOfEq _ _ hq_ker.symm).trans (q.quotKerEquivOfSurjective hq_surj)
  have hmap_jac : (Ring.jacobson R • (⊤ : Submodule R (∀ i, I i))).map eR.toLinearMap =
      Ring.jacobson R • (⊤ : Submodule R R) := by
    rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr eR.surjective]
  let eqTop₂ : ((∀ i, I i) ⧸ (Ring.jacobson R • (⊤ : Submodule R (∀ i, I i)))) ≃ₗ[R]
      (R ⧸ (Ring.jacobson R • (⊤ : Submodule R R))) :=
    Submodule.Quotient.equiv _ _ eR hmap_jac
  let eqTop₃ : (R ⧸ (Ring.jacobson R • (⊤ : Submodule R R))) ≃ₗ[R] (R ⧸ Ring.jacobson R) :=
    Submodule.quotEquivOfEq _ _ (jacobson_smul_top_self_eq R)
  exact
    { toIsQuasiFrobenius := hQF
      socle_equiv_quotient_jacobson :=
        ⟨eqSoc₁.symm.trans (eqSoc₂.trans (eqMid.trans (eqTop₁.symm.trans (eqTop₂.trans eqTop₃))))⟩ }

/-- Over a commutative ring, being Frobenius is equivalent to being quasi-Frobenius. -/
theorem isFrobenius_iff_isQuasiFrobenius {R : Type u} [CommRing R] :
    Ring.IsFrobenius R ↔ Ring.IsQuasiFrobenius R :=
  ⟨fun h ↦ h.toIsQuasiFrobenius, fun _ ↦ isFrobenius_of_isQuasiFrobenius⟩

end CommRing

/-! ### Classical Frobenius examples and separation witnesses -/

namespace Ring

/-- Every nonzero residue ring `ZMod n` (`n ≠ 0`) is Frobenius. -/
instance instIsFrobeniusZMod (n : ℕ) [NeZero n] : IsFrobenius (ZMod n) :=
  CommRing.isFrobenius_of_isQuasiFrobenius

end Ring

/-- Every monic polynomial quotient `AdjoinRoot g = k[X]/(g)` over a field `k` is Frobenius. -/
theorem AdjoinRoot.isFrobenius {k : Type u} [Field k] {g : Polynomial k} (hg : g.Monic) :
    Ring.IsFrobenius (AdjoinRoot g) :=
  have := AdjoinRoot.isQuasiFrobenius hg
  CommRing.isFrobenius_of_isQuasiFrobenius

/-- Every finite-dimensional matrix ring `Matrix n n D` over a division ring `D` is Frobenius
(being semisimple). -/
theorem Matrix.isFrobenius (n : Type v) (D : Type u) [DivisionRing D] [Fintype n] [DecidableEq n] :
    Ring.IsFrobenius (Matrix n n D) :=
  Ring.IsFrobenius.of_isSemisimpleRing (Matrix n n D)

namespace Ring

/-- Positive non-semisimple Frobenius witness: `ZMod 4` is Frobenius and not semisimple. -/
theorem isFrobenius_zmod_four_and_not_isSemisimpleRing :
    IsFrobenius (ZMod 4) ∧ ¬ IsSemisimpleRing (ZMod 4) :=
  ⟨inferInstance, isQuasiFrobenius_zmod_four_and_not_isSemisimpleRing.2⟩

/-- Positive noncommutative Frobenius witness: `Matrix (Fin 2) (Fin 2) (ZMod 2)` is Frobenius. -/
theorem isFrobenius_matrix_zmod_two : IsFrobenius (Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
  Matrix.isFrobenius (Fin 2) (ZMod 2)

/-- Negative witness: `ℤ` is not Frobenius. -/
theorem not_isFrobenius_int : ¬ IsFrobenius ℤ :=
  fun h ↦ isNoetherianRing_int_and_not_isLeftSelfInjective.2.2 h.toIsQuasiFrobenius

/-- Negative witness: `ℕ → ℚ` is self-injective yet not Frobenius. -/
theorem not_isFrobenius_nat_arrow_rat : ¬ IsFrobenius (ℕ → ℚ) :=
  fun h ↦ isSelfInjective_nat_arrow_rat_and_not_isQuasiFrobenius.2.2.2 h.toIsQuasiFrobenius

/-- Negative witness: `TrivSqZeroExt k (k × k)` is Artinian local yet not Frobenius. -/
theorem not_isFrobenius_trivSqZeroExt_prod (k : Type u) [Field k] :
    ¬ IsFrobenius (TrivSqZeroExt k (k × k)) :=
  fun h ↦ (isLocalRing_trivSqZeroExt_prod_and_not_isSelfInjective k).2.2.2.2.2.2.2.2
    h.toIsQuasiFrobenius

/-- Concrete negative witness: `TrivSqZeroExt ℚ (ℚ × ℚ)` is Artinian yet not Frobenius. -/
theorem not_isFrobenius_trivSqZeroExt_rat_prod : ¬ IsFrobenius (TrivSqZeroExt ℚ (ℚ × ℚ)) :=
  not_isFrobenius_trivSqZeroExt_prod ℚ

end Ring

/-! ### Dual cardinality for finite modules over a Frobenius ring -/

section DualCardinality

private structure TransMod {R : Type u} {P : Type w} [Ring R] [Ring P] (_ : R →+* P)
    (M : Type v) : Type v where
  val : M

private def transModEquiv {R : Type u} {P : Type w} [Ring R] [Ring P] (φ : R →+* P)
    (M : Type v) : TransMod φ M ≃ M where
  toFun := TransMod.val
  invFun := TransMod.mk
  left_inv _ := rfl
  right_inv _ := rfl

private instance instAddCommGroupTransMod {R : Type u} {P : Type w} [Ring R] [Ring P]
    {φ : R →+* P} {M : Type v} [AddCommGroup M] : AddCommGroup (TransMod φ M) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc a b c := congrArg TransMod.mk (add_assoc a.val b.val c.val)
  zero_add a := congrArg TransMod.mk (zero_add a.val)
  add_zero a := congrArg TransMod.mk (add_zero a.val)
  nsmul_zero a := congrArg TransMod.mk (zero_nsmul a.val)
  nsmul_succ n a := congrArg TransMod.mk (succ_nsmul a.val n)
  zsmul_zero' a := congrArg TransMod.mk (zero_zsmul a.val)
  zsmul_succ' n a := congrArg TransMod.mk (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := congrArg TransMod.mk (SubNegMonoid.zsmul_neg' n a.val)
  neg_add_cancel a := congrArg TransMod.mk (neg_add_cancel a.val)
  add_comm a b := congrArg TransMod.mk (add_comm a.val b.val)

private instance instModuleTransMod {R : Type u} {P : Type w} [Ring R] [Ring P] {φ : R ≃+* P}
    {M : Type v} [AddCommGroup M] [Module R M] : Module P (TransMod φ.toRingHom M) where
  smul p x := ⟨φ.symm p • x.val⟩
  one_smul x := congrArg TransMod.mk (by simp)
  mul_smul p q x := congrArg TransMod.mk <| by
    change φ.symm (p * q) • x.val = φ.symm p • (φ.symm q • x.val)
    rw [map_mul, mul_smul]
  smul_zero _ := congrArg TransMod.mk (smul_zero _)
  smul_add _ x y := congrArg TransMod.mk (smul_add _ x.val y.val)
  add_smul p q x := congrArg TransMod.mk <| by
    change φ.symm (p + q) • x.val = φ.symm p • x.val + φ.symm q • x.val
    rw [map_add, add_smul]
  zero_smul x := congrArg TransMod.mk (by simp)

private theorem natCard_linearMap_pi_matrix_of_isSimpleModule {n : ℕ} {D : Fin n → Type u}
    {d : Fin n → ℕ} [∀ i, DivisionRing (D i)] [∀ i, NeZero (d i)]
    (S : Type v) [AddCommGroup S] [Module (∀ i, Matrix (Fin (d i)) (Fin (d i)) (D i)) S]
    [IsSimpleModule (∀ i, Matrix (Fin (d i)) (Fin (d i)) (D i)) S] :
    Nat.card (S →ₗ[∀ i, Matrix (Fin (d i)) (Fin (d i)) (D i)]
      (∀ i, Matrix (Fin (d i)) (Fin (d i)) (D i))) = Nat.card S := by
  classical
  let P := ∀ i : Fin n, Matrix (Fin (d i)) (Fin (d i)) (D i)
  have hnt := IsSimpleModule.nontrivial P S
  obtain ⟨s₀, hs₀⟩ := exists_ne (0 : S)
  let c (i : Fin n) : P := Pi.single i (1 : Matrix (Fin (d i)) (Fin (d i)) (D i))
  have hc_sum : ∑ i : Fin n, c i = 1 := by
    ext i : 1
    change (∑ x : Fin n, c x) i = (1 : Matrix (Fin (d i)) (Fin (d i)) (D i))
    rw [Finset.sum_apply]
    simp [c]
  have hex : ∃ i₀ : Fin n, c i₀ • s₀ ≠ 0 := by
    by_contra! hzero
    apply hs₀
    calc s₀ = (1 : P) • s₀ := (one_smul P s₀).symm
      _ = (∑ i : Fin n, c i) • s₀ := by rw [hc_sum]
      _ = ∑ i : Fin n, c i • s₀ := Finset.sum_smul
      _ = 0 := Finset.sum_eq_zero fun i _ ↦ hzero i
  obtain ⟨i₀, hi₀⟩ := hex
  have hc_idem : ∀ i, c i * c i = c i := fun i ↦ by
    ext j : 1
    change c i j * c i j = c i j
    by_cases hji : j = i
    · subst hji; simp [c]
    · simp [c, hji]
  have hc_ortho : ∀ {i j}, i ≠ j → c i * c j = 0 := fun {i j} hij ↦ by
    ext k : 1
    change c i k * c j k = 0
    by_cases hki : k = i
    · subst hki; simp [c, hij]
    · simp [c, hki]
  have hc_comm : ∀ (p : P) (i : Fin n), p * c i = c i * p := fun p i ↦ by
    ext j : 1
    change p j * c i j = c i j * p j
    by_cases hji : j = i
    · subst hji; simp [c]
    · simp [c, hji]
  let fixSub : Submodule P S :=
    { carrier := {s : S | c i₀ • s = s}
      add_mem' := fun {a b} ha hb ↦ by
        change c i₀ • (a + b) = a + b
        rw [smul_add, ha, hb]
      zero_mem' := smul_zero (c i₀)
      smul_mem' := fun p s hs ↦ by
        change c i₀ • (p • s) = p • s
        rw [← mul_smul, ← hc_comm, mul_smul, hs] }
  have hfix_ne : fixSub ≠ ⊥ := by
    intro hbot
    apply hi₀
    have hmem : c i₀ • s₀ ∈ fixSub := by
      change c i₀ • (c i₀ • s₀) = c i₀ • s₀
      rw [← mul_smul, hc_idem]
    exact (Submodule.eq_bot_iff fixSub).mp hbot _ hmem
  have hfix_top : fixSub = ⊤ := (eq_bot_or_eq_top fixSub).resolve_left hfix_ne
  have hc_fix : ∀ s : S, c i₀ • s = s := fun s ↦ by
    have hs_mem : s ∈ fixSub := by rw [hfix_top]; exact Submodule.mem_top
    exact hs_mem
  have hc_ann : ∀ j ≠ i₀, ∀ s : S, c j • s = 0 := fun j hj s ↦ by
    rw [← hc_fix s, ← mul_smul, hc_ortho hj, zero_smul]
  let A := Matrix (Fin (d i₀)) (Fin (d i₀)) (D i₀)
  let single (a : A) : P := Pi.single (M := fun i ↦ Matrix (Fin (d i)) (Fin (d i)) (D i)) i₀ a
  let modA : Module A S :=
    { smul := fun a s ↦ single a • s
      one_smul := fun s ↦ hc_fix s
      mul_smul := fun a b s ↦ by
        change single (a * b) • s = single a • (single b • s)
        have hmul : single (a * b) = single a * single b := by
          ext j : 1
          change single (a * b) j = single a j * single b j
          by_cases hji : j = i₀
          · subst hji; simp [single]
          · simp [single, hji]
        rw [hmul, mul_smul]
      smul_zero := fun _ ↦ smul_zero _
      smul_add := fun _ x y ↦ smul_add _ x y
      add_smul := fun a b s ↦ by
        change single (a + b) • s = single a • s + single b • s
        have hadd : single (a + b) = single a + single b := by
          ext j : 1
          change single (a + b) j = single a j + single b j
          by_cases hji : j = i₀
          · subst hji; simp [single]
          · simp [single, hji]
        rw [hadd, add_smul]
      zero_smul := fun s ↦ by
        change single (0 : A) • s = 0
        have hz : single (0 : A) = 0 := by
          ext j : 1
          change single (0 : A) j = 0
          simp [single]
        rw [hz, zero_smul] }
  let _ : Module A S := modA
  have hp_single : ∀ (p : P) (s : S), p • s = (p i₀ : A) • s := fun p s ↦ by
    change p • s = single (p i₀) • s
    have hpc : p * c i₀ = single (p i₀) := by
      ext j : 1
      change p j * c i₀ j = single (p i₀) j
      by_cases hji : j = i₀
      · subst hji; simp [c, single]
      · simp [c, single, hji]
    calc p • s = p • (c i₀ • s) := by rw [hc_fix s]
      _ = (p * c i₀) • s := (mul_smul p (c i₀) s).symm
      _ = single (p i₀) • s := by rw [hpc]
  have hsimpleA : IsSimpleModule A S := by
    refine (isSimpleModule_iff A S).mpr ⟨fun N ↦ ?_⟩
    let N' : Submodule P S :=
      { carrier := N.carrier
        add_mem' := N.add_mem'
        zero_mem' := N.zero_mem'
        smul_mem' := fun p s hs ↦ by
          change p • s ∈ N
          rw [hp_single p s]
          exact N.smul_mem (p i₀) hs }
    rcases eq_bot_or_eq_top N' with hbot | htop
    · left
      exact SetLike.coe_injective (congrArg (SetLike.coe : Submodule P S → Set S) hbot)
    · right
      exact SetLike.coe_injective (congrArg (SetLike.coe : Submodule P S → Set S) htop)
  have hhomEq : Nonempty ((S →ₗ[P] P) ≃+ (S →ₗ[A] A)) := ⟨
    { toFun := fun f ↦
        { toFun := fun s ↦ (f s) i₀
          map_add' := fun x y ↦ by rw [f.map_add, Pi.add_apply]
          map_smul' := fun a s ↦ by
            change (f (single a • s)) i₀ = a * (f s) i₀
            rw [f.map_smul, smul_eq_mul, Pi.mul_apply]
            simp [single] }
      invFun := fun g ↦
        { toFun := fun s ↦ single (g s)
          map_add' := fun x y ↦ by rw [g.map_add]; simp [single, Pi.single_add]
          map_smul' := fun p s ↦ by
            change single (g (p • s)) = p * single (g s)
            rw [hp_single p s, g.map_smul, smul_eq_mul]
            ext j : 1
            change single (p i₀ * g s) j = p j * single (g s) j
            by_cases hji : j = i₀
            · subst hji; simp [single]
            · simp [single, hji] }
      left_inv := fun f ↦ LinearMap.ext fun s ↦ by
        ext j : 1
        by_cases hji : j = i₀
        · subst hji; simp [single]
        · have hf0 : c j • f s = 0 := by rw [← f.map_smul, hc_ann j hji s, f.map_zero]
          have hcomp : (c j * f s) j = 0 := congrFun hf0 j
          change single (f s i₀) j = f s j
          simp only [single, Pi.single_eq_of_ne hji]
          have hcj : c j j * f s j = 0 := hcomp
          simpa [c] using hcj.symm
      right_inv := fun g ↦ LinearMap.ext fun s ↦ by simp [single]
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ rfl }⟩
  have _ : Nonempty (Fin (d i₀)) := Fin.pos_iff_nonempty.mp (NeZero.pos (d i₀))
  have _ : IsSimpleRing A := IsSimpleRing.matrix (Fin (d i₀)) (D i₀)
  have _ : IsArtinianRing A := IsArtinianRing.of_finite (D i₀) A
  obtain ⟨φ⟩ := IsSimpleRing.nonempty_linearEquiv_of_isSimpleModule A S (Fin (d i₀) → D i₀)
  let eEnd := TauCeti.Matrix.mulOppositeRingEquivEnd (Fin (d i₀)) (D i₀)
  let eCol : (S →ₗ[A] A) ≃+ (Fin (d i₀) → D i₀) :=
    (φ.arrowCongrAddEquiv (LinearEquiv.refl A A)).trans <|
    ((LinearEquiv.refl A _).arrowCongrAddEquiv
      (TauCeti.Matrix.linearEquivPi (Fin (d i₀)) (D i₀))).trans
      { toFun := fun g j ↦ MulOpposite.unop (eEnd.symm (LinearMap.proj j ∘ₗ g))
        invFun := fun v ↦ LinearMap.pi fun j ↦ (eEnd (MulOpposite.op (v j)) :
          Module.End A (Fin (d i₀) → D i₀))
        left_inv := fun g ↦ LinearMap.ext fun x ↦ funext fun j ↦ by
          change (eEnd (eEnd.symm (LinearMap.proj j ∘ₗ g))) x = g x j
          rw [eEnd.apply_symm_apply]
          rfl
        right_inv := fun v ↦ funext fun j ↦ by
          change MulOpposite.unop (eEnd.symm (eEnd (MulOpposite.op (v j)))) = v j
          rw [eEnd.symm_apply_apply]
          rfl
        map_add' := fun g₁ g₂ ↦ funext fun j ↦ by
          change MulOpposite.unop
            (eEnd.symm ((LinearMap.proj j ∘ₗ g₁) + (LinearMap.proj j ∘ₗ g₂))) = _
          rw [map_add, MulOpposite.unop_add]
          rfl }
  obtain ⟨eHom⟩ := hhomEq
  exact Nat.card_congr (eHom.toEquiv.trans (eCol.toEquiv.trans φ.symm.toEquiv))

/-- Over any semisimple ring `R`, every simple left `R`-module `S` satisfies
`Nat.card (S →ₗ[R] R) = Nat.card S`. -/
theorem IsSemisimpleRing.natCard_linearMap_self_of_isSimpleModule {R : Type u} [Ring R]
    [IsSemisimpleRing R] (S : Type v) [AddCommGroup S] [Module R S] [IsSimpleModule R S] :
    Nat.card (S →ₗ[R] R) = Nat.card S := by
  obtain ⟨n, D, d, _, hd, ⟨e⟩⟩ := IsSemisimpleRing.exists_ringEquiv_pi_matrix_divisionRing R
  let P := ∀ i : Fin n, Matrix (Fin (d i)) (Fin (d i)) (D i)
  let S' := TransMod e.toRingHom S
  let l : S →ₛₗ[e.toRingHom] S' :=
    { toFun := TransMod.mk
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r s ↦ congrArg TransMod.mk
        (show r • s = e.symm (e r) • s by rw [e.symm_apply_apply]) }
  have hbij : Function.Bijective l := (transModEquiv e.toRingHom S).symm.bijective
  have hsurj : RingHomSurjective e.toRingHom := ⟨e.surjective⟩
  have hS' : IsSimpleModule P S' :=
    (l.isSimpleModule_iff_of_bijective hbij).mp inferInstance
  let eqHom : (S →ₗ[R] R) ≃+ (S' →ₗ[P] P) :=
    { toFun := fun f ↦
        { toFun := fun s ↦ e (f s.val)
          map_add' := fun x y ↦ by rw [← e.map_add, ← f.map_add]; rfl
          map_smul' := fun p s ↦ by
            change e (f (e.symm p • s.val)) = p * e (f s.val)
            rw [f.map_smul, smul_eq_mul, map_mul, e.apply_symm_apply] }
      invFun := fun g ↦
        { toFun := fun s ↦ e.symm (g ⟨s⟩)
          map_add' := fun x y ↦ by
            have hxy : (⟨x + y⟩ : S') = ⟨x⟩ + ⟨y⟩ := rfl
            rw [hxy, g.map_add, e.symm.map_add]
          map_smul' := fun r s ↦ by
            have hrs : (⟨r • s⟩ : S') = e r • ⟨s⟩ := congrArg TransMod.mk
              (show r • s = e.symm (e r) • s by rw [e.symm_apply_apply])
            rw [hrs, g.map_smul, smul_eq_mul, map_mul, e.symm_apply_apply]
            rfl }
      left_inv := fun f ↦ LinearMap.ext fun s ↦ e.symm_apply_apply (f s)
      right_inv := fun g ↦ LinearMap.ext fun s ↦ e.apply_symm_apply (g s)
      map_add' := fun f₁ f₂ ↦ LinearMap.ext fun s ↦ e.map_add (f₁ s.val) (f₂ s.val) }
  exact (Nat.card_congr eqHom.toEquiv).trans <|
    (natCard_linearMap_pi_matrix_of_isSimpleModule S').trans
      (Nat.card_congr (transModEquiv e.toRingHom S))

namespace Ring

/-- Over any Frobenius ring `R`, every simple left `R`-module `S` satisfies
`Nat.card (S →ₗ[R] R) = Nat.card S`. -/
theorem IsFrobenius.natCard_linearMap_of_isSimpleModule {R : Type u} [Ring R] [h : IsFrobenius R]
    (S : Type v) [AddCommGroup S] [Module R S] [IsSimpleModule R S] :
    Nat.card (S →ₗ[R] R) = Nat.card S := by
  obtain ⟨α⟩ := h.socle_equiv_quotient_jacobson
  let eSoc : (S →ₗ[R] R) ≃+ (S →ₗ[R] TauCeti.socle R R) :=
    { toFun := fun f ↦ f.codRestrict (TauCeti.socle R R) fun s ↦
        TauCeti.range_le_socle_of_isSimpleModule f ⟨s, rfl⟩
      invFun := fun g ↦ (TauCeti.socle R R).subtype ∘ₗ g
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  let eQuot : (S →ₗ[R] TauCeti.socle R R) ≃+ (S →ₗ[R] (R ⧸ Ring.jacobson R)) :=
    (LinearEquiv.refl R S).arrowCongrAddEquiv α
  have htor : Module.IsTorsionBySet R S (Ring.jacobson R) :=
    (Module.isTorsionBySet_iff_subset_annihilator (R := R) (M := S)
      (s := (Ring.jacobson R : Set R))).mpr (IsSemisimpleModule.jacobson_le_annihilator R S)
  let Rbar := R ⧸ Ring.jacobson R
  let Sbar := TransMod (Ideal.Quotient.mk (Ring.jacobson R)) S
  let modRbar : Module Rbar Sbar :=
    let _ : Module (R ⧸ Ring.jacobson R) S := htor.module
    { smul := fun q x ↦ ⟨q • x.val⟩
      one_smul := fun x ↦ congrArg TransMod.mk (one_smul (R ⧸ Ring.jacobson R) x.val)
      mul_smul := fun a b x ↦ congrArg TransMod.mk (mul_smul a b x.val)
      smul_zero := fun a ↦ congrArg TransMod.mk (smul_zero a)
      smul_add := fun a x y ↦ congrArg TransMod.mk (smul_add a x.val y.val)
      add_smul := fun a b x ↦ congrArg TransMod.mk (add_smul a b x.val)
      zero_smul := fun x ↦ congrArg TransMod.mk (zero_smul (R ⧸ Ring.jacobson R) x.val) }
  let _ := modRbar
  let l : S →ₛₗ[Ideal.Quotient.mk (Ring.jacobson R)] Sbar :=
    { toFun := TransMod.mk
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r s ↦ congrArg TransMod.mk (htor.mk_smul r s).symm }
  have hbij : Function.Bijective l :=
    (transModEquiv (Ideal.Quotient.mk (Ring.jacobson R)) S).symm.bijective
  have hsurj : RingHomSurjective (Ideal.Quotient.mk (Ring.jacobson R)) :=
    ⟨Ideal.Quotient.mk_surjective⟩
  have hSbar : IsSimpleModule Rbar Sbar :=
    (l.isSimpleModule_iff_of_bijective hbij).mp inferInstance
  let eBar : (S →ₗ[R] Rbar) ≃+ (Sbar →ₗ[Rbar] Rbar) :=
    { toFun := fun g ↦
        { toFun := fun s ↦ g s.val
          map_add' := fun x y ↦ g.map_add x.val y.val
          map_smul' := fun q s ↦ by
            obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
            have hsm : (Ideal.Quotient.mk (Ring.jacobson R) r • s).val = r • s.val :=
              htor.mk_smul r s.val
            change g (Ideal.Quotient.mk (Ring.jacobson R) r • s).val =
              Ideal.Quotient.mk (Ring.jacobson R) r • g s.val
            rw [hsm, g.map_smul]
            rfl }
      invFun := fun g ↦
        { toFun := fun s ↦ g ⟨s⟩
          map_add' := fun x y ↦ g.map_add ⟨x⟩ ⟨y⟩
          map_smul' := fun r s ↦ by
            have hrs : (⟨r • s⟩ : Sbar) = Ideal.Quotient.mk (Ring.jacobson R) r • ⟨s⟩ :=
              congrArg TransMod.mk (htor.mk_smul r s).symm
            rw [hrs, g.map_smul]
            rfl }
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  exact (Nat.card_congr (eSoc.trans (eQuot.trans eBar)).toEquiv).trans
    ((IsSemisimpleRing.natCard_linearMap_self_of_isSimpleModule Sbar).trans
      (Nat.card_congr (transModEquiv (Ideal.Quotient.mk (Ring.jacobson R)) S)))

/-- `R`-linear maps out of `M ⧸ C` correspond bijectively to `R`-linear maps on `M` vanishing
on `C`. -/
def linearMapQuotientEquivSubmoduleVanish {R : Type u} {M : Type v} [Ring R]
    [AddCommGroup M] [Module R M] (C : Submodule R M) :
    ((M ⧸ C) →ₗ[R] R) ≃ {f : M →ₗ[R] R // ∀ x ∈ C, f x = 0} where
  toFun g := ⟨g.comp C.mkQ, fun x hx ↦ by
    change g (C.mkQ x) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero C).mpr hx, map_zero]⟩
  invFun f := C.liftQ f.1 fun x hx ↦ LinearMap.mem_ker.mpr (f.2 x hx)
  left_inv g := LinearMap.ext fun q ↦ by
    obtain ⟨x, rfl⟩ := C.mkQ_surjective q
    rfl
  right_inv f := Subtype.ext (LinearMap.ext fun _ ↦ rfl)

/-- Definitional expansion of `Ring.linearMapQuotientEquivSubmoduleVanish`. -/
theorem linearMapQuotientEquivSubmoduleVanish_def {R : Type u} {M : Type v} [Ring R]
    [AddCommGroup M] [Module R M] (C : Submodule R M) :
    (linearMapQuotientEquivSubmoduleVanish C :
      ((M ⧸ C) →ₗ[R] R) → {f : M →ₗ[R] R // ∀ x ∈ C, f x = 0}) =
      fun g ↦ ⟨g.comp C.mkQ, fun x hx ↦ by
        change g (C.mkQ x) = 0
        rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero C).mpr hx, map_zero]⟩ := rfl

@[simp, grind =]
theorem linearMapQuotientEquivSubmoduleVanish_apply {R : Type u} {M : Type v} [Ring R]
    [AddCommGroup M] [Module R M] (C : Submodule R M) (g : (M ⧸ C) →ₗ[R] R) :
    (linearMapQuotientEquivSubmoduleVanish C g).1 = g.comp C.mkQ := rfl

@[simp, grind =]
theorem linearMapQuotientEquivSubmoduleVanish_symm_apply {R : Type u} {M : Type v} [Ring R]
    [AddCommGroup M] [Module R M] (C : Submodule R M)
    (f : {f : M →ₗ[R] R // ∀ x ∈ C, f x = 0}) (x : M) :
    (linearMapQuotientEquivSubmoduleVanish C).symm f (Submodule.Quotient.mk x) = f.1 x := rfl

/-- Over a left self-injective ring `R`, restricting `M →ₗ[R] R` to a submodule `C` yields a
short exact sequence and
`Nat.card (M →ₗ[R] R) = Nat.card (C →ₗ[R] R) * Nat.card ((M ⧸ C) →ₗ[R] R)`. -/
theorem natCard_linearMap_eq_mul_of_isLeftSelfInjective {R : Type u} [Ring R]
    [IsLeftSelfInjective R] (M : Type v) [AddCommGroup M] [Module R M] (C : Submodule R M) :
    Nat.card (M →ₗ[R] R) = Nat.card (C →ₗ[R] R) * Nat.card ((M ⧸ C) →ₗ[R] R) := by
  let res : (M →ₗ[R] R) →+ (C →ₗ[R] R) :=
    { toFun := fun f ↦ f.comp C.subtype
      map_add' := fun _ _ ↦ rfl
      map_zero' := rfl }
  have hsurj : Function.Surjective res := fun g ↦ by
    obtain ⟨f, hf⟩ := Module.Injective.extension_property R R C M C.subtype C.subtype_injective g
    exact ⟨f, hf⟩
  have hquot : Nat.card ((M →ₗ[R] R) ⧸ res.ker) = Nat.card (C →ₗ[R] R) :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective res hsurj).toEquiv
  have hker : res.ker ≃ {f : M →ₗ[R] R // ∀ x ∈ C, f x = 0} :=
    { toFun := fun f ↦ ⟨f.1, fun x hx ↦
        LinearMap.congr_fun f.2 ⟨x, hx⟩⟩
      invFun := fun f ↦ ⟨f.1, LinearMap.ext fun x ↦ f.2 x.1 x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hkerCard : Nat.card res.ker = Nat.card ((M ⧸ C) →ₗ[R] R) :=
    Nat.card_congr (hker.trans (linearMapQuotientEquivSubmoduleVanish C).symm)
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup res.ker, hquot, hkerCard]

/-- **Dual cardinality over a Frobenius ring**: for any Frobenius ring `R` and any finite left
`R`-module `M`, `Nat.card (M →ₗ[R] R) = Nat.card M`. -/
theorem IsFrobenius.natCard_linearMap_eq {R : Type u} [Ring R] [IsFrobenius R]
    (M : Type v) [AddCommGroup M] [Module R M] [Finite M] :
    Nat.card (M →ₗ[R] R) = Nat.card M := by
  suffices h : ∀ (n : ℕ) (N : Type v) [AddCommGroup N] [Module R N] [Finite N],
      Nat.card N = n → Nat.card (N →ₗ[R] R) = n from
    h (Nat.card M) M rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro N _ _ _ hn
    rcases subsingleton_or_nontrivial N with hsub | hnt
    · have hsubDual : Subsingleton (N →ₗ[R] R) :=
        ⟨fun f g ↦ LinearMap.ext fun x ↦ by rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
      rw [Nat.card_unique, ← hn, Nat.card_unique]
    · have hArt : IsArtinian R N := isArtinian_of_finite
      obtain ⟨S, hS_atom, -⟩ :=
        (eq_bot_or_exists_atom_le (⊤ : Submodule R N)).resolve_left top_ne_bot
      have hS_simple : IsSimpleModule R S := isSimpleModule_iff_isAtom.mpr hS_atom
      have hS_nt : Nontrivial S := IsSimpleModule.nontrivial R S
      have hfinQ : Finite (N ⧸ S) := Finite.of_surjective S.mkQ S.mkQ_surjective
      have hS_card : 1 < Nat.card S := by
        rcases Nat.lt_trichotomy (Nat.card S) 1 with hlt | heq | hgt
        · exact absurd hlt (not_lt.mpr (Nat.succ_le_of_lt Nat.card_pos))
        · obtain ⟨hsubS, _⟩ := Nat.card_eq_one_iff_unique.mp heq
          exact absurd hsubS (not_subsingleton S)
        · exact hgt
      have hQ_pos : 0 < Nat.card (N ⧸ S) := Nat.card_pos
      have hlag : Nat.card N = Nat.card S * Nat.card (N ⧸ S) :=
        Submodule.card_eq_card_quotient_mul_card S
      have hQ_lt : Nat.card (N ⧸ S) < n := by
        rw [← hn, hlag]
        exact lt_mul_of_one_lt_left hQ_pos hS_card
      have ihQ := ih (Nat.card (N ⧸ S)) hQ_lt (N ⧸ S) rfl
      have hS_dual := IsFrobenius.natCard_linearMap_of_isSimpleModule (R := R) S
      rw [natCard_linearMap_eq_mul_of_isLeftSelfInjective N S, hS_dual, ihQ, ← hlag, hn]

end Ring

end DualCardinality

/-! ### Sesquilinear orthogonals and Szabo--Wood duality (Theorem 6.2) -/

namespace Ring

section Ortho

variable {R : Type u} {M : Type v} [Semiring R] [AddCommMonoid M] [Module R M]

/-- The **left orthogonal** of a submodule `C ≤ M` with respect to an additive pairing
`B : M →+ M →+ R` left `R`-linear in the first slot: `{x : M | ∀ y ∈ C, B x y = 0}`. -/
def leftOrtho (B : M →+ M →+ R) (hleft : ∀ (a : R) (x y : M), B (a • x) y = a * B x y)
    (C : Submodule R M) : Submodule R M where
  carrier := {x : M | ∀ y ∈ C, B x y = 0}
  add_mem' ha hb y hy := by rw [B.map_add, AddMonoidHom.add_apply, ha y hy, hb y hy, add_zero]
  zero_mem' y _ := by rw [B.map_zero, AddMonoidHom.zero_apply]
  smul_mem' a x hx y hy := by rw [hleft, hx y hy, mul_zero]

/-- Definitional expansion of `Ring.leftOrtho`. -/
theorem leftOrtho_def (B : M →+ M →+ R)
    (hleft : ∀ (a : R) (x y : M), B (a • x) y = a * B x y) (C : Submodule R M) :
    leftOrtho B hleft C =
      { carrier := {x : M | ∀ y ∈ C, B x y = 0}
        add_mem' := fun ha hb y hy ↦ by
          rw [B.map_add, AddMonoidHom.add_apply, ha y hy, hb y hy, add_zero]
        zero_mem' := fun y _ ↦ by rw [B.map_zero, AddMonoidHom.zero_apply]
        smul_mem' := fun a x hx y hy ↦ by rw [hleft, hx y hy, mul_zero] } := rfl

@[simp, grind =]
theorem mem_leftOrtho {B : M →+ M →+ R}
    {hleft : ∀ (a : R) (x y : M), B (a • x) y = a * B x y} {C : Submodule R M} {x : M} :
    x ∈ leftOrtho B hleft C ↔ ∀ y ∈ C, B x y = 0 := Iff.rfl

/-- The **right orthogonal** of a submodule `C ≤ M` with respect to a `ζ`-sesquilinear pairing
`B : M →+ M →+ R`: `{y : M | ∀ x ∈ C, B x y = 0}`. -/
def rightOrtho {ζ : R ≃+* Rᵐᵒᵖ} (B : M →+ M →+ R)
    (hright : ∀ (a : R) (x y : M), B x (a • y) = B x y * (ζ a).unop)
    (C : Submodule R M) : Submodule R M where
  carrier := {y : M | ∀ x ∈ C, B x y = 0}
  add_mem' ha hb x hx := by rw [(B x).map_add, ha x hx, hb x hx, add_zero]
  zero_mem' x _ := by rw [(B x).map_zero]
  smul_mem' a y hy x hx := by rw [hright, hy x hx, zero_mul]

/-- Definitional expansion of `Ring.rightOrtho`. -/
theorem rightOrtho_def {ζ : R ≃+* Rᵐᵒᵖ} (B : M →+ M →+ R)
    (hright : ∀ (a : R) (x y : M), B x (a • y) = B x y * (ζ a).unop)
    (C : Submodule R M) :
    rightOrtho B hright C =
      { carrier := {y : M | ∀ x ∈ C, B x y = 0}
        add_mem' := fun ha hb x hx ↦ by rw [(B x).map_add, ha x hx, hb x hx, add_zero]
        zero_mem' := fun x _ ↦ by rw [(B x).map_zero]
        smul_mem' := fun a y hy x hx ↦ by rw [hright, hy x hx, zero_mul] } := rfl

@[simp, grind =]
theorem mem_rightOrtho {ζ : R ≃+* Rᵐᵒᵖ} {B : M →+ M →+ R}
    {hright : ∀ (a : R) (x y : M), B x (a • y) = B x y * (ζ a).unop}
    {C : Submodule R M} {y : M} :
    y ∈ rightOrtho B hright C ↔ ∀ x ∈ C, B x y = 0 := Iff.rfl

/-- Inflation for left orthogonals: `C ≤ leftOrtho B hleft (rightOrtho B hright C)`. -/
theorem le_leftOrtho_rightOrtho {ζ : R ≃+* Rᵐᵒᵖ} (B : M →+ M →+ R)
    (hleft : ∀ (a : R) (x y : M), B (a • x) y = a * B x y)
    (hright : ∀ (a : R) (x y : M), B x (a • y) = B x y * (ζ a).unop) (C : Submodule R M) :
    C ≤ leftOrtho B hleft (rightOrtho B hright C) :=
  fun _ hx _ hy ↦ hy _ hx

/-- Inflation for right orthogonals: `C ≤ rightOrtho B hright (leftOrtho B hleft C)`. -/
theorem le_rightOrtho_leftOrtho {ζ : R ≃+* Rᵐᵒᵖ} (B : M →+ M →+ R)
    (hleft : ∀ (a : R) (x y : M), B (a • x) y = a * B x y)
    (hright : ∀ (a : R) (x y : M), B x (a • y) = B x y * (ζ a).unop) (C : Submodule R M) :
    C ≤ rightOrtho B hright (leftOrtho B hleft C) :=
  fun _ hy _ hx ↦ hx _ hy

/-- `Ring.leftOrtho` reverses submodule inclusions. -/
theorem leftOrtho_anti (B : M →+ M →+ R)
    (hleft : ∀ (a : R) (x y : M), B (a • x) y = a * B x y) :
    Antitone (leftOrtho B hleft) :=
  fun _ _ h _ hx y hy ↦ hx y (h hy)

/-- `Ring.rightOrtho` reverses submodule inclusions. -/
theorem rightOrtho_anti {ζ : R ≃+* Rᵐᵒᵖ} (B : M →+ M →+ R)
    (hright : ∀ (a : R) (x y : M), B x (a • y) = B x y * (ζ a).unop) :
    Antitone (rightOrtho B hright) :=
  fun _ _ h _ hy x hx ↦ hy x (h hx)

end Ortho

/-- **Szabo--Wood Theorem 6.2 (sesquilinear submodule duality over Frobenius rings)**: for any
Frobenius ring `R`, any finite left `R`-module `M`, and any nondegenerate `ζ`-sesquilinear pairing
`B : M →+ M →+ R`, every submodule `C ≤ M` is closed under both double orthogonals and satisfies
`Nat.card C * Nat.card (leftOrtho B hleft C) = Nat.card M` and
`Nat.card C * Nat.card (rightOrtho B hright C) = Nat.card M`. -/
theorem IsFrobenius.sesquilinearDual_eq_and_card_mul {R : Type u} [Ring R] [IsFrobenius R]
    {M : Type v} [AddCommGroup M] [Module R M] [Finite M]
    {ζ : R ≃+* Rᵐᵒᵖ} (B : M →+ M →+ R)
    (hleft : ∀ (a : R) (x y : M), B (a • x) y = a * B x y)
    (hright : ∀ (a : R) (x y : M), B x (a • y) = B x y * (ζ a).unop)
    (hnd_left : ∀ x : M, (∀ y : M, B x y = 0) → x = 0)
    (hnd_right : ∀ y : M, (∀ x : M, B x y = 0) → y = 0)
    (C : Submodule R M) :
    leftOrtho B hleft (rightOrtho B hright C) = C ∧
      rightOrtho B hright (leftOrtho B hleft C) = C ∧
      Nat.card C * Nat.card (leftOrtho B hleft C) = Nat.card M ∧
      Nat.card C * Nat.card (rightOrtho B hright C) = Nat.card M := by
  let ΦR : M →+ (M →ₗ[R] R) :=
    { toFun := fun y ↦
        { toFun := fun x ↦ B x y
          map_add' := fun x₁ x₂ ↦ by rw [B.map_add, AddMonoidHom.add_apply]
          map_smul' := fun a x ↦ hleft a x y }
      map_add' := fun y₁ y₂ ↦ LinearMap.ext fun x ↦ (B x).map_add y₁ y₂
      map_zero' := LinearMap.ext fun x ↦ (B x).map_zero }
  let ΦL : M →+ (M →ₗ[R] R) :=
    { toFun := fun x ↦
        { toFun := fun y ↦ ζ.symm (MulOpposite.op (B x y))
          map_add' := fun y₁ y₂ ↦ by rw [(B x).map_add, MulOpposite.op_add, ζ.symm.map_add]
          map_smul' := fun a y ↦ by
            change ζ.symm (MulOpposite.op (B x (a • y))) = a * ζ.symm (MulOpposite.op (B x y))
            rw [hright a x y, MulOpposite.op_mul, MulOpposite.op_unop, map_mul,
              ζ.symm_apply_apply] }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by
        change ζ.symm (MulOpposite.op (B (x₁ + x₂) y)) =
          ζ.symm (MulOpposite.op (B x₁ y)) + ζ.symm (MulOpposite.op (B x₂ y))
        rw [B.map_add, AddMonoidHom.add_apply, MulOpposite.op_add, map_add]
      map_zero' := LinearMap.ext fun y ↦ by
        change ζ.symm (MulOpposite.op (B 0 y)) = 0
        rw [B.map_zero, AddMonoidHom.zero_apply, MulOpposite.op_zero, map_zero] }
  have hΦR_inj : Function.Injective ΦR := (injective_iff_map_eq_zero ΦR).mpr fun y hy ↦
    hnd_right y fun x ↦ LinearMap.congr_fun hy x
  have hΦL_inj : Function.Injective ΦL := (injective_iff_map_eq_zero ΦL).mpr fun x hx ↦
    hnd_left x fun y ↦ by
      have h0 : ζ.symm (MulOpposite.op (B x y)) = 0 := LinearMap.congr_fun hx y
      exact MulOpposite.op_injective (ζ.symm.injective (h0.trans (map_zero ζ.symm).symm))
  have hdual_card : Nat.card (M →ₗ[R] R) = Nat.card M := IsFrobenius.natCard_linearMap_eq M
  have hdual_fin : Finite (M →ₗ[R] R) :=
    (Nat.card_pos_iff.mp (hdual_card ▸ Nat.card_pos)).2
  have hΦR_bij : Function.Bijective ΦR := hΦR_inj.bijective_of_nat_card_le hdual_card.le
  have hΦL_bij : Function.Bijective ΦL := hΦL_inj.bijective_of_nat_card_le hdual_card.le
  have hLR : leftOrtho B hleft (rightOrtho B hright C) = C := by
    refine le_antisymm (fun x hx ↦ ?_) (le_leftOrtho_rightOrtho B hleft hright C)
    by_contra hxC
    have hq : C.mkQ x ≠ 0 := by
      simpa only [Submodule.mkQ_apply, ne_eq, Submodule.Quotient.mk_eq_zero] using hxC
    obtain ⟨g, hg⟩ := Ring.exists_linearMap_apply_ne_zero R hq
    obtain ⟨y, hy⟩ := hΦR_bij.2 (g.comp C.mkQ)
    have hyR : y ∈ rightOrtho B hright C := mem_rightOrtho.mpr fun z hz ↦ by
      have hfz : ΦR y z = 0 := by
        rw [hy, LinearMap.comp_apply, Submodule.mkQ_apply,
          (Submodule.Quotient.mk_eq_zero C).mpr hz, map_zero]
      exact hfz
    have hx0 : B x y = 0 := mem_leftOrtho.mp hx y hyR
    have hfx : ΦR y x = g (C.mkQ x) := LinearMap.congr_fun hy x
    exact hg (hfx.symm.trans hx0)
  have hRL : rightOrtho B hright (leftOrtho B hleft C) = C := by
    refine le_antisymm (fun y hy ↦ ?_) (le_rightOrtho_leftOrtho B hleft hright C)
    by_contra hyC
    have hq : C.mkQ y ≠ 0 := by
      simpa only [Submodule.mkQ_apply, ne_eq, Submodule.Quotient.mk_eq_zero] using hyC
    obtain ⟨g, hg⟩ := Ring.exists_linearMap_apply_ne_zero R hq
    obtain ⟨x, hx⟩ := hΦL_bij.2 (g.comp C.mkQ)
    have hxL : x ∈ leftOrtho B hleft C := mem_leftOrtho.mpr fun z hz ↦ by
      have hfz : ζ.symm (MulOpposite.op (B x z)) = 0 := by
        have h1 : ΦL x z = g (C.mkQ z) := LinearMap.congr_fun hx z
        rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero C).mpr hz, map_zero] at h1
        exact h1
      exact MulOpposite.op_injective (ζ.symm.injective (hfz.trans (map_zero ζ.symm).symm))
    have hy0 : B x y = 0 := mem_rightOrtho.mp hy x hxL
    have hfy : ζ.symm (MulOpposite.op (B x y)) = g (C.mkQ y) := LinearMap.congr_fun hx y
    rw [hy0, MulOpposite.op_zero, map_zero] at hfy
    exact hg hfy.symm
  let eqR : rightOrtho B hright C ≃ {f : M →ₗ[R] R // ∀ z ∈ C, f z = 0} :=
    { toFun := fun y ↦ ⟨ΦR y.1, fun z hz ↦ mem_rightOrtho.mp y.2 z hz⟩
      invFun := fun f ↦
        let eR := Equiv.ofBijective ΦR hΦR_bij
        ⟨eR.symm f.1, mem_rightOrtho.mpr fun z hz ↦ by
          have := LinearMap.congr_fun (eR.apply_symm_apply f.1) z
          exact this.trans (f.2 z hz)⟩
      left_inv := fun y ↦ Subtype.ext ((Equiv.ofBijective ΦR hΦR_bij).symm_apply_apply y.1)
      right_inv := fun f ↦ Subtype.ext ((Equiv.ofBijective ΦR hΦR_bij).apply_symm_apply f.1) }
  let eqL : leftOrtho B hleft C ≃ {f : M →ₗ[R] R // ∀ z ∈ C, f z = 0} :=
    { toFun := fun x ↦ ⟨ΦL x.1, fun z hz ↦ by
        change ζ.symm (MulOpposite.op (B x.1 z)) = 0
        rw [mem_leftOrtho.mp x.2 z hz, MulOpposite.op_zero, map_zero]⟩
      invFun := fun f ↦
        let eL := Equiv.ofBijective ΦL hΦL_bij
        ⟨eL.symm f.1, mem_leftOrtho.mpr fun z hz ↦ by
          have h1 : ζ.symm (MulOpposite.op (B (eL.symm f.1) z)) = f.1 z :=
            LinearMap.congr_fun (eL.apply_symm_apply f.1) z
          rw [f.2 z hz] at h1
          exact MulOpposite.op_injective (ζ.symm.injective (h1.trans (map_zero ζ.symm).symm))⟩
      left_inv := fun x ↦ Subtype.ext ((Equiv.ofBijective ΦL hΦL_bij).symm_apply_apply x.1)
      right_inv := fun f ↦ Subtype.ext ((Equiv.ofBijective ΦL hΦL_bij).apply_symm_apply f.1) }
  have hfinQ : Finite (M ⧸ C) := Finite.of_surjective C.mkQ C.mkQ_surjective
  have hcardR : Nat.card (rightOrtho B hright C) = Nat.card (M ⧸ C) :=
    (Nat.card_congr (eqR.trans (linearMapQuotientEquivSubmoduleVanish C).symm)).trans
      (IsFrobenius.natCard_linearMap_eq (M ⧸ C))
  have hcardL : Nat.card (leftOrtho B hleft C) = Nat.card (M ⧸ C) :=
    (Nat.card_congr (eqL.trans (linearMapQuotientEquivSubmoduleVanish C).symm)).trans
      (IsFrobenius.natCard_linearMap_eq (M ⧸ C))
  have hlag : Nat.card M = Nat.card C * Nat.card (M ⧸ C) :=
    Submodule.card_eq_card_quotient_mul_card C
  refine ⟨hLR, hRL, ?_, ?_⟩
  · rw [hcardL, ← hlag]
  · rw [hcardR, ← hlag]

/-- Concrete non-vacuity witness for Szabo--Wood duality over the non-semisimple Frobenius ring
`ZMod 4`, on `M = Fin 2 → ZMod 4` with dot product and `C = span {![2, 0]}`. -/
theorem sesquilinearDual_zmod_four_witness :
    ∃ (B : (Fin 2 → ZMod 4) →+ (Fin 2 → ZMod 4) →+ ZMod 4)
      (hleft : ∀ (a : ZMod 4) (x y : Fin 2 → ZMod 4), B (a • x) y = a * B x y)
      (hright : ∀ (a : ZMod 4) (x y : Fin 2 → ZMod 4),
        B x (a • y) = B x y * (RingEquiv.toOpposite (ZMod 4) a).unop)
      (C : Submodule (ZMod 4) (Fin 2 → ZMod 4)),
      leftOrtho B hleft (rightOrtho B hright C) = C ∧
        Nat.card C * Nat.card (leftOrtho B hleft C) = Nat.card (Fin 2 → ZMod 4) ∧
        1 < Nat.card C ∧ Nat.card C < Nat.card (Fin 2 → ZMod 4) := by
  let B : (Fin 2 → ZMod 4) →+ (Fin 2 → ZMod 4) →+ ZMod 4 :=
    { toFun := fun x ↦
        { toFun := fun y ↦ x 0 * y 0 + x 1 * y 1
          map_add' := fun y₁ y₂ ↦ by simp [mul_add]; ring
          map_zero' := by simp }
      map_add' := fun x₁ x₂ ↦ AddMonoidHom.ext fun y ↦ by simp [add_mul]; ring
      map_zero' := AddMonoidHom.ext fun y ↦ by simp }
  have hleft : ∀ (a : ZMod 4) (x y : Fin 2 → ZMod 4), B (a • x) y = a * B x y := fun a x y ↦ by
    change (a * x 0) * y 0 + (a * x 1) * y 1 = a * (x 0 * y 0 + x 1 * y 1)
    ring
  have hright : ∀ (a : ZMod 4) (x y : Fin 2 → ZMod 4),
      B x (a • y) = B x y * (RingEquiv.toOpposite (ZMod 4) a).unop := fun a x y ↦ by
    change x 0 * (a * y 0) + x 1 * (a * y 1) = (x 0 * y 0 + x 1 * y 1) * a
    ring
  have hndL : ∀ x : Fin 2 → ZMod 4, (∀ y : Fin 2 → ZMod 4, B x y = 0) → x = 0 := fun x hx ↦ by
    have h0 : B x ![1, 0] = 0 := hx ![1, 0]
    have h1 : B x ![0, 1] = 0 := hx ![0, 1]
    simp only [B, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one, mul_zero, add_zero, zero_add] at h0 h1
    ext i; fin_cases i <;> assumption
  have hndR : ∀ y : Fin 2 → ZMod 4, (∀ x : Fin 2 → ZMod 4, B x y = 0) → y = 0 := fun y hy ↦ by
    have h0 : B ![1, 0] y = 0 := hy ![1, 0]
    have h1 : B ![0, 1] y = 0 := hy ![0, 1]
    simp only [B, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_mul, zero_mul, add_zero, zero_add] at h0 h1
    ext i; fin_cases i <;> assumption
  let C : Submodule (ZMod 4) (Fin 2 → ZMod 4) := Submodule.span (ZMod 4) {![(2 : ZMod 4), 0]}
  obtain ⟨hLR, -, hcardL, -⟩ :=
    IsFrobenius.sesquilinearDual_eq_and_card_mul B hleft hright hndL hndR C
  have hC2 : Nat.card C = 2 := by
    have hmem : ∀ x : Fin 2 → ZMod 4, x ∈ C ↔ x = 0 ∨ x = ![2, 0] := fun x ↦ by
      rw [Submodule.mem_span_singleton]
      constructor
      · rintro ⟨c, rfl⟩
        fin_cases c
        · left; ext i; fin_cases i <;> decide
        · right; ext i; fin_cases i <;> decide
        · left; ext i; fin_cases i <;> decide
        · right; ext i; fin_cases i <;> decide
      · rintro (rfl | rfl)
        · exact ⟨0, zero_smul _ _⟩
        · exact ⟨1, one_smul _ _⟩
    let eqBool : C ≃ Bool :=
      { toFun := fun x ↦ decide (x.1 = ![2, 0])
        invFun := fun b ↦ if b then ⟨![2, 0], (hmem _).mpr (Or.inr rfl)⟩ else ⟨0, C.zero_mem⟩
        left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| by
          rcases (hmem x).mp hx with rfl | rfl
          · simp [show (0 : Fin 2 → ZMod 4) ≠ ![2, 0] by decide]
          · simp
        right_inv := fun b ↦ by
          cases b
          · simp [show (0 : Fin 2 → ZMod 4) ≠ ![2, 0] by decide]
          · simp }
    simpa using Nat.card_congr eqBool
  have hM16 : Nat.card (Fin 2 → ZMod 4) = 16 := by
    simp
  refine ⟨B, hleft, hright, C, hLR, hcardL, ?_, ?_⟩ <;> omega

end Ring

end
