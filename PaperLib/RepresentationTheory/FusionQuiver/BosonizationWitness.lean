module

public import PaperLib.Algebra.Bialgebra.SweedlerFour
public import PaperLib.Algebra.HopfAlgebra.SmashProduct
public import PaperLib.RepresentationTheory.FusionQuiver.YetterDrinfeldBosonization
public import PaperLib.RepresentationTheory.FusionQuiver.YetterDrinfeldCategory
public import Mathlib.Algebra.DualNumber
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.Bialgebra.Equiv
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Sign, Exterior, and Sweedler Bosonization Witnesses for Yetter–Drinfeld Modules

This module constructs non-degenerate witnesses for the Yetter–Drinfeld and Radford–Majid
bosonization API of `PaperLib.RepresentationTheory.FusionQuiver.YetterDrinfeldBosonization`,
under standard Lean axioms:
* the rank-$1$ sign Yetter–Drinfeld module `HopfAlgebra.SignYD` over $R[\mathbb{Z}/2\mathbb{Z}]$;
* the exterior braided Hopf algebra `DualNumber R` in
  ${}^{R[\mathbb{Z}/2\mathbb{Z}]}_{R[\mathbb{Z}/2\mathbb{Z}]}\mathcal{YD}$;
* the explicit bialgebra isomorphism realizing Sweedler's $4$-dimensional Hopf algebra as
  $R[\varepsilon] \# R[\mathbb{Z}/2\mathbb{Z}] \simeq H_4(R)$;
* a negative witness showing that $H_4(\mathbb{Z})$ with left multiplication and regular left
  coaction fails the left-left Yetter–Drinfeld compatibility law.

## Main declarations

- `HopfAlgebra.SignYD`, `HopfAlgebra.SignYD.sgnAlgHom`,
  `HopfAlgebra.SignYD.instLeftYetterDrinfeldModule`, `HopfAlgebra.SignYD.ydBraiding_tmul`.
- `HopfAlgebra.ExteriorYD.instCoalgebra`, `HopfAlgebra.ExteriorYD.instLeftComodule`,
  `HopfAlgebra.ExteriorYD.instLeftYetterDrinfeldModule`,
  `HopfAlgebra.ExteriorYD.instBraidedBialgebraInYD`,
  `HopfAlgebra.ExteriorYD.instBraidedHopfAlgebraInYD`.
- `HopfAlgebra.exteriorBosonizationSweedlerEquiv`,
  `HopfAlgebra.exists_not_leftYetterDrinfeldModule`.
-/

public section

open scoped Coalgebra TensorProduct
open Coalgebra
open LeftComodule (lcoact)
open _root_.TensorProduct (rid map tmul_add add_tmul map_tmul neg_tmul tmul_neg)
open LinearMap (comp_apply mulLeft_apply mulRight_apply rTensor_tmul)

namespace HopfAlgebra

universe u

private abbrev Z2G := Multiplicative (ZMod 2)

private abbrev g1Z2 : Z2G := Multiplicative.ofAdd (1 : ZMod 2)

private lemma multZMod2_cases (g : Z2G) : g = 1 ∨ g = g1Z2 := by
  match h : Multiplicative.toAdd g with
  | ⟨0, _⟩ => exact Or.inl (Multiplicative.toAdd.injective (h.trans toAdd_one.symm))
  | ⟨1, _⟩ => exact Or.inr (Multiplicative.toAdd.injective (h.trans (toAdd_ofAdd _).symm))

private lemma multZMod2_induction {R : Type u} [CommRing R] {P : MonoidAlgebra R Z2G → Prop}
    (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y)) (hsmul : ∀ (c : R) x, P x → P (c • x))
    (h1 : P 1) (hg : P (MonoidAlgebra.single g1Z2 1)) (x : MonoidAlgebra R Z2G) : P x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => exact h0 | add _ _ hx hy => exact hadd _ _ hx hy
  | single g c =>
    rw [show MonoidAlgebra.single g c = c • MonoidAlgebra.single g (1 : R) from
      ((MonoidAlgebra.smul_single' (R := R) c g 1).trans (by rw [mul_one])).symm]
    rcases multZMod2_cases g with rfl | rfl
    · simpa [MonoidAlgebra.one_def] using hsmul c 1 h1
    · exact hsmul c _ hg

private lemma multZMod2_lin_ext {R M : Type*} [CommRing R] [AddCommMonoid M] [Module R M]
    {f g : MonoidAlgebra R Z2G →ₗ[R] M} (h1 : f 1 = g 1)
    (hg : f (MonoidAlgebra.single g1Z2 1) = g (MonoidAlgebra.single g1Z2 1)) : f = g :=
  LinearMap.ext <| multZMod2_induction (by simp) (fun _ _ hx hy ↦ by simp [hx, hy])
    (fun _ _ hx ↦ by simp [hx]) h1 hg

private lemma multZMod2_algHom_ext {R A : Type*} [CommRing R] [Semiring A] [Algebra R A]
    {Φ Ψ : MonoidAlgebra R Z2G →ₐ[R] A}
    (hg : Φ (MonoidAlgebra.single g1Z2 1) = Ψ (MonoidAlgebra.single g1Z2 1)) : Φ = Ψ :=
  AlgHom.ext fun x ↦ LinearMap.congr_fun
    (multZMod2_lin_ext (f := Φ.toLinearMap) (g := Ψ.toLinearMap) (by simp) hg) x

/-- One-dimensional sign Yetter–Drinfeld module over $R[\mathbb{Z}/2\mathbb{Z}]$. -/
@[ext] structure SignYD (R : Type u) where
  /-- Underlying scalar coordinate. -/
  val : R
namespace SignYD
/-- Sign character $R[\mathbb{Z}/2\mathbb{Z}] \to_R R$ sending $\delta_1 \mapsto -1$. -/
noncomputable def sgnAlgHom (R : Type u) [CommRing R] :
    MonoidAlgebra R (Multiplicative (ZMod 2)) →ₐ[R] R :=
  MonoidAlgebra.lift R R (Multiplicative (ZMod 2))
    { toFun m := if Multiplicative.toAdd m = (0 : ZMod 2) then 1 else -1, map_one' := rfl
      map_mul' m₁ m₂ := by
        have h0 : Multiplicative.toAdd (g1Z2 * g1Z2) = 0 := by decide
        rcases multZMod2_cases m₁ with rfl | rfl <;>
          rcases multZMod2_cases m₂ with rfl | rfl <;> simp [h0, toAdd_ofAdd] }
section
variable {R : Type u} [CommRing R]
instance instZero : Zero (SignYD R) := ⟨⟨0⟩⟩

instance instAdd : Add (SignYD R) := ⟨fun x y ↦ ⟨x.1 + y.1⟩⟩

instance instNeg : Neg (SignYD R) := ⟨fun x ↦ ⟨-x.1⟩⟩

instance instSub : Sub (SignYD R) := ⟨fun x y ↦ ⟨x.1 - y.1⟩⟩

instance instSMul {S : Type*} [SMul S R] : SMul S (SignYD R) := ⟨fun s x ↦ ⟨s • x.1⟩⟩

instance instAddCommGroup : AddCommGroup (SignYD R) := Function.Injective.addCommGroup val
  (fun _ _ ↦ SignYD.ext) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  fun _ _ ↦ rfl

instance instModuleR : Module R (SignYD R) := Function.Injective.module R
  ⟨⟨val, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ SignYD.ext) fun _ _ ↦ rfl

instance instNontrivial [Nontrivial R] : Nontrivial (SignYD R) :=
  ⟨⟨⟨1⟩, ⟨0⟩, fun h ↦ one_ne_zero (congrArg val h)⟩⟩

@[simp] theorem sgnAlgHom_single (g : Multiplicative (ZMod 2)) (c : R) :
    sgnAlgHom R (MonoidAlgebra.single g c) =
      if Multiplicative.toAdd g = (0 : ZMod 2) then c else -c := by
  rw [sgnAlgHom, MonoidAlgebra.lift_single]
  change c • (if Multiplicative.toAdd g = (0 : ZMod 2) then (1 : R) else -1) = _
  split_ifs <;> simp

noncomputable instance instModuleGroupAlgebra :
    Module (MonoidAlgebra R (Multiplicative (ZMod 2))) (SignYD R) := Module.compHom (SignYD R)
  ((Algebra.lsmul R R (SignYD R)).toRingHom.comp (sgnAlgHom R).toRingHom)

instance instIsScalarTowerGroupAlgebra :
    IsScalarTower R (MonoidAlgebra R (Multiplicative (ZMod 2))) (SignYD R) :=
  IsScalarTower.of_algebraMap_smul fun r x ↦ by
    change (Algebra.lsmul R R (SignYD R)) (sgnAlgHom R (algebraMap R _ r)) x = r • x
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, smul_eq_mul, mul_one]; rfl

@[simp] theorem single_smul (g : Multiplicative (ZMod 2)) (c : R) (x : SignYD R) :
    MonoidAlgebra.single g c • x =
      if Multiplicative.toAdd g = (0 : ZMod 2) then ⟨c * x.val⟩ else ⟨-(c * x.val)⟩ := by
  change (Algebra.lsmul R R (SignYD R)) (sgnAlgHom R (MonoidAlgebra.single g c)) x = _
  rw [sgnAlgHom_single, Algebra.lsmul_apply]; split_ifs
  · exact SignYD.ext (smul_eq_mul c x.val)
  · exact SignYD.ext (by change (-c) • x.val = -(c * x.val); rw [smul_eq_mul, neg_mul])

/-- Left $R[\mathbb{Z}/2\mathbb{Z}]$-comodule on `SignYD R` concentrated in degree `1 : ZMod 2`.
-/
noncomputable instance instLeftComodule :
    LeftComodule R (MonoidAlgebra R (Multiplicative (ZMod 2))) (SignYD R) where
  lcoact := _root_.TensorProduct.mk R _ (SignYD R)
    (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) 1)
  lcoassoc := LinearMap.ext fun _ ↦ by simp
  lcounit := LinearMap.ext fun _ ↦ by simp

@[simp] theorem lcoact_apply (x : SignYD R) : LeftComodule.lcoact (R := R)
    (C := MonoidAlgebra R (Multiplicative (ZMod 2))) x =
      MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : R) ⊗ₜ[R] x := (rfl)

/-- `SignYD R` is a left-left Yetter–Drinfeld module over $R[\mathbb{Z}/2\mathbb{Z}]$. -/
instance instLeftYetterDrinfeldModule :
    LeftYetterDrinfeldModule R (MonoidAlgebra R (Multiplicative (ZMod 2))) (SignYD R) := by
  rw [leftYetterDrinfeldModule_iff]; intro h v
  have hs (m : Z2G) : ydCompatLhs R (MonoidAlgebra R Z2G) (SignYD R)
        (MonoidAlgebra.single m (1 : R) ⊗ₜ[R] v) =
      ydCompatRhs R (MonoidAlgebra R Z2G) (SignYD R)
        (MonoidAlgebra.single m (1 : R) ⊗ₜ[R] v) := by
    let r : Coalgebra.Repr R (MonoidAlgebra.single m (1 : R)) Unit :=
      ⟨{()}, fun _ ↦ MonoidAlgebra.single m 1, fun _ ↦ MonoidAlgebra.single m 1, by simp⟩
    rw [ydCompatLhs_tmul_sum _ _ _ r, ydCompatRhs_tmul_sum _ _ _ r]
    rcases multZMod2_cases m with rfl | rfl <;>
      simp [r, MonoidAlgebra.single_mul_single, toAdd_ofAdd, one_ne_zero]
  refine LinearMap.congr_fun (multZMod2_lin_ext
    (f := ydCompatLhs R _ (SignYD R) ∘ₗ (_root_.TensorProduct.mk R _ (SignYD R)).flip v)
    (g := ydCompatRhs R _ (SignYD R) ∘ₗ (_root_.TensorProduct.mk R _ (SignYD R)).flip v)
    ?_ ?_) h
  · simpa [← MonoidAlgebra.one_def] using hs 1
  · exact hs g1Z2

@[simp] theorem ydBraiding_tmul (a b : R) :
    ydBraiding R (MonoidAlgebra R (Multiplicative (ZMod 2))) (SignYD R) (SignYD R)
      (⟨a⟩ ⊗ₜ[R] ⟨b⟩) = SignYD.mk (-b) ⊗ₜ[R] SignYD.mk a := by
  rw [ydBraiding_tmul_of_lcoact R _ (lcoact_apply ({ val := a } : SignYD R))
    ({ val := b } : SignYD R)]; simp [toAdd_ofAdd]
end
end SignYD

namespace ExteriorYD
open scoped DualNumber
open Algebra.TensorProduct (tmul_mul_tmul)
open TauCeti.BialgebraModule (tensorAction_apply tensorPairAction_tmul)
private lemma dualNumber_ext_linearMap {R M : Type*} [CommRing R] [AddCommMonoid M] [Module R M]
    {f g : DualNumber R →ₗ[R] M} (h1 : f 1 = g 1) (he : f DualNumber.eps = g DualNumber.eps) :
    f = g := LinearMap.ext fun z ↦ by
  have hz : z = z.fst • (1 : DualNumber R) + z.snd • DualNumber.eps := by ext <;> simp
  rw [hz, map_add, map_add, map_smul, map_smul, map_smul, map_smul, h1, he]

private lemma dualNumber_tensor_ext {R M : Type*} [CommRing R] [AddCommMonoid M] [Module R M]
    {f g : DualNumber R ⊗[R] DualNumber R →ₗ[R] M} (h11 : f (1 ⊗ₜ[R] 1) = g (1 ⊗ₜ[R] 1))
    (h1e : f (1 ⊗ₜ[R] DualNumber.eps) = g (1 ⊗ₜ[R] DualNumber.eps))
    (he1 : f (DualNumber.eps ⊗ₜ[R] 1) = g (DualNumber.eps ⊗ₜ[R] 1))
    (hee : f (DualNumber.eps ⊗ₜ[R] DualNumber.eps) = g (DualNumber.eps ⊗ₜ[R] DualNumber.eps)) :
    f = g := _root_.TensorProduct.ext
  (dualNumber_ext_linearMap (dualNumber_ext_linearMap h11 h1e) (dualNumber_ext_linearMap he1 hee))

/-- Coalgebra structure on `DualNumber R` with $\varepsilon$ primitive: $\Delta(\varepsilon) =
\varepsilon \otimes 1 + 1 \otimes \varepsilon$. -/
noncomputable scoped instance instCoalgebra {R : Type*} [CommRing R] :
    Coalgebra R (DualNumber R) where
  comul :=
    { toFun z := z.fst • (1 ⊗ₜ[R] 1) + z.snd • (DualNumber.eps ⊗ₜ[R] 1 + 1 ⊗ₜ[R] DualNumber.eps)
      map_add' _ _ := by simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, add_smul]; abel
      map_smul' _ _ := by simp [smul_add, smul_smul] }
  counit := (TrivSqZeroExt.fstHom R R R).toLinearMap
  coassoc := by
    refine dualNumber_ext_linearMap (by simp) ?_
    simp [comp_apply, add_tmul, tmul_add]; abel
  rTensor_counit_comp_comul := by exact dualNumber_ext_linearMap (by simp) (by simp)
  lTensor_counit_comp_comul := by exact dualNumber_ext_linearMap (by simp) (by simp)

@[simp] theorem comul_one (R : Type*) [CommRing R] :
    Coalgebra.comul (R := R) (1 : DualNumber R) = 1 ⊗ₜ[R] 1 := by simp [comul]

@[simp] theorem comul_eps (R : Type*) [CommRing R] : Coalgebra.comul (R := R)
    (DualNumber.eps : DualNumber R) = DualNumber.eps ⊗ₜ[R] 1 + 1 ⊗ₜ[R] DualNumber.eps := by
  simp [comul]

@[simp] theorem counit_apply (R : Type*) [CommRing R] (z : DualNumber R) :
    Coalgebra.counit (R := R) z = z.fst := (rfl)

/-- Left $R[\mathbb{Z}/2\mathbb{Z}]$-comodule on `DualNumber R` with $\delta(1) = 1 \otimes 1$
and $\delta(\varepsilon) = \delta_1 \otimes \varepsilon$. -/
noncomputable scoped instance instLeftComodule {R : Type*} [CommRing R] :
    LeftComodule R (MonoidAlgebra R (Multiplicative (ZMod 2))) (DualNumber R) where
  lcoact :=
    { toFun z := z.fst • (1 ⊗ₜ[R] 1) +
        z.snd • (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) 1 ⊗ₜ[R] DualNumber.eps)
      map_add' _ _ := by simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, add_smul]; abel
      map_smul' _ _ := by simp [smul_add, smul_smul] }
  lcoassoc := by
    exact dualNumber_ext_linearMap (by simp [Bialgebra.comul_one, Algebra.TensorProduct.one_def])
      (by simp)
  lcounit := by exact dualNumber_ext_linearMap (by simp) (by simp)

@[simp] theorem lcoact_one (R : Type*) [CommRing R] : LeftComodule.lcoact (R := R)
    (C := MonoidAlgebra R (Multiplicative (ZMod 2))) (1 : DualNumber R) = 1 ⊗ₜ[R] 1 := by
  simp [lcoact]

@[simp] theorem lcoact_eps (R : Type*) [CommRing R] : LeftComodule.lcoact (R := R)
    (C := MonoidAlgebra R (Multiplicative (ZMod 2))) (DualNumber.eps : DualNumber R) =
      MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : R) ⊗ₜ[R] DualNumber.eps := by
  simp [lcoact]

/-- `DualNumber R` is a left-left Yetter–Drinfeld module over $R[\mathbb{Z}/2\mathbb{Z}]$. -/
scoped instance instLeftYetterDrinfeldModule {R : Type*} [CommRing R] :
    LeftYetterDrinfeldModule R (MonoidAlgebra R (Multiplicative (ZMod 2))) (DualNumber R) := by
  rw [leftYetterDrinfeldModule_iff]; intro a z
  have hs (m : Z2G) : ydCompatLhs R (MonoidAlgebra R Z2G) (DualNumber R) ∘ₗ
      _root_.TensorProduct.mk R _ (DualNumber R) (MonoidAlgebra.single m (1 : R)) =
      ydCompatRhs R (MonoidAlgebra R Z2G) (DualNumber R) ∘ₗ
        _root_.TensorProduct.mk R _ (DualNumber R) (MonoidAlgebra.single m (1 : R)) := by
    refine dualNumber_ext_linearMap ?_ ?_ <;> (
      let r : Coalgebra.Repr R (MonoidAlgebra.single m (1 : R)) Unit :=
        ⟨{()}, fun _ ↦ MonoidAlgebra.single m 1, fun _ ↦ MonoidAlgebra.single m 1, by simp⟩
      simp only [comp_apply, _root_.TensorProduct.mk_apply]
      rw [ydCompatLhs_tmul_sum _ _ _ r, ydCompatRhs_tmul_sum _ _ _ r]
      rcases multZMod2_cases m with rfl | rfl <;>
        simp [r, MonoidAlgebra.single_mul_single, toAdd_ofAdd, tmul_neg, mul_comm])
  refine LinearMap.congr_fun (multZMod2_lin_ext
    (f := ydCompatLhs R _ (DualNumber R) ∘ₗ (_root_.TensorProduct.mk R _ (DualNumber R)).flip z)
    (g := ydCompatRhs R _ (DualNumber R) ∘ₗ (_root_.TensorProduct.mk R _ (DualNumber R)).flip z)
    ?_ ?_) a
  · simpa [← MonoidAlgebra.one_def] using LinearMap.congr_fun (hs 1) z
  · exact LinearMap.congr_fun (hs g1Z2) z

/-- `DualNumber R` is a braided bialgebra in
${}^{R[\mathbb{Z}/2\mathbb{Z}]}_{R[\mathbb{Z}/2\mathbb{Z}]}\mathcal{YD}$. -/
scoped instance instBraidedBialgebraInYD {R : Type*} [CommRing R] :
    BraidedBialgebraInYD R (MonoidAlgebra R (Multiplicative (ZMod 2))) (DualNumber R) where
  smul_one h := Bialgebra.LeftModuleAlgebra.smul_one_eq h
  smul_mul h a b := Bialgebra.LeftModuleAlgebra.smul_mul_eq h a b
  lcoact_one := lcoact_one R
  lcoact_mul a b := by
    let l := lcoact (R := R) (C := MonoidAlgebra R Z2G) (M := DualNumber R)
    exact LinearMap.congr_fun (show l ∘ₗ LinearMap.mul' R (DualNumber R) =
      LinearMap.mul' R _ ∘ₗ map l l from dualNumber_tensor_ext (by simp [l, tmul_mul_tmul])
        (by simp [l, tmul_mul_tmul]) (by simp [l, tmul_mul_tmul])
        (by simp [l, tmul_mul_tmul, MonoidAlgebra.single_mul_single])) (a ⊗ₜ[R] b)
  comul_smul h b := by
    revert h b; refine multZMod2_induction (fun _ ↦ by simp) (fun _ _ hx hy _ ↦ by
      simp only [add_smul, map_add, hx, hy, tensorAction_apply, LinearMap.add_apply])
      (fun _ _ hx _ ↦ by simp only [smul_assoc, map_smul, hx, tensorAction_apply,
        LinearMap.smul_apply]) (fun _ ↦ by simp) (fun w ↦ ?_)
    let g1 : MonoidAlgebra R Z2G := MonoidAlgebra.single g1Z2 1
    let lhs := comul ∘ₗ ydActLinearMap R _ (DualNumber R) g1
    let rhs := TauCeti.BialgebraModule.tensorAction R _ (DualNumber R) (DualNumber R) g1 ∘ₗ comul
    have hw : comul (g1 • w) = lhs w := by simp [lhs]
    change comul (g1 • w) = rhs w; rw [hw]
    refine LinearMap.congr_fun (dualNumber_ext_linearMap ?_ ?_) w
    · simp [lhs, rhs, g1, tensorAction_apply, tensorPairAction_tmul,
        DualNumber.monoidAlgebra_single_smul, toAdd_ofAdd]
    · simp only [lhs, rhs, g1, comp_apply, ydActLinearMap_apply,
        DualNumber.monoidAlgebra_single_smul, toAdd_ofAdd, DualNumber.zmodTwoParityAlgHom_one,
        AlgEquiv.coe_toAlgHom, DualNumber.conjAlgEquiv_apply, DualNumber.conj_eps, one_smul,
        map_neg, comul_eps, neg_add_rev, tensorAction_apply, MonoidAlgebra.comul_single,
        Bialgebra.comul_one, Algebra.TensorProduct.one_def, map_add, map_tmul,
        MonoidAlgebra.lsingle_apply, tensorPairAction_tmul, DualNumber.conj_one, tmul_neg]
      rw [neg_tmul, add_comm]
  lcoact_comul := dualNumber_ext_linearMap (by simp) (by simp [leftTensorCoact_tmul, tmul_add])
  counit_smul h b := by
    simpa [comp_apply, ydActRightMap_apply] using LinearMap.congr_fun (multZMod2_lin_ext
      (f := counit (R := R) ∘ₗ ydActRightMap R _ (DualNumber R) b)
      (g := LinearMap.mulRight R (counit (R := R) b) ∘ₗ counit (R := R)) (by simp)
      (by simp [toAdd_ofAdd])) h
  lcoact_counit := dualNumber_ext_linearMap (by simp) (by simp)
  comul_mul_braided := dualNumber_tensor_ext (by simp [braidedTensorMul_tmul, ydBraiding_tmul])
    (by simp [braidedTensorMul_tmul, ydBraiding_tmul, tmul_add])
    (by simp [braidedTensorMul_tmul, ydBraiding_tmul, add_tmul, toAdd_ofAdd])
    (by simp [braidedTensorMul_tmul, ydBraiding_tmul, tmul_add, add_tmul, toAdd_ofAdd, neg_tmul])
  comul_one := comul_one R
  counit_mul _ _ := by simp
  counit_one := by simp

/-- `DualNumber R` is a braided Hopf algebra in
${}^{R[\mathbb{Z}/2\mathbb{Z}]}_{R[\mathbb{Z}/2\mathbb{Z}]}\mathcal{YD}$
with antipode $S(\varepsilon) = -\varepsilon$. -/
noncomputable scoped instance instBraidedHopfAlgebraInYD {R : Type*} [CommRing R] :
    BraidedHopfAlgebraInYD R (MonoidAlgebra R (Multiplicative (ZMod 2))) (DualNumber R) where
  toBraidedBialgebra := instBraidedBialgebraInYD
  antipode := (DualNumber.conjAlgEquiv R R).toLinearMap
  antipode_smul h b := by
    simpa [comp_apply, ydActRightMap_apply] using LinearMap.congr_fun (multZMod2_lin_ext
      (f := (DualNumber.conjAlgEquiv R R).toLinearMap ∘ₗ ydActRightMap R _ (DualNumber R) b)
      (g := ydActRightMap R _ (DualNumber R) (DualNumber.conjAlgEquiv R R b)) (by simp)
      (by simp [toAdd_ofAdd])) h
  lcoact_antipode := by exact dualNumber_ext_linearMap (by simp) (by simp [tmul_neg])
  mul_antipode_rTensor_comul :=
    by exact dualNumber_ext_linearMap (by simp [Algebra.algebraMap_eq_smul_one]) (by simp)
  mul_antipode_lTensor_comul :=
    by exact dualNumber_ext_linearMap (by simp [Algebra.algebraMap_eq_smul_one]) (by simp)
end ExteriorYD

section SweedlerAndNegative
open scoped DualNumber ExteriorYD
open SweedlerFour (g x c1Hom c1Hom_apply g_mul_x comul_gx comul_x comul_g counit_x counit_g
  gx_mul_g g_mul_g g_c1 neg_c1 x_c1 one_c1 gx_c1 cgx smashDualNumberAlgEquiv
  fromDualNumberAlgHom fromZModTwoAlgHom)
/-- Explicit bialgebra isomorphism realizing Sweedler's $4$-dimensional Hopf algebra as the
bosonization $R[\varepsilon] \# R[\mathbb{Z}/2\mathbb{Z}] \simeq H_4(R)$. -/
noncomputable def exteriorBosonizationSweedlerEquiv (R : Type*) [CommRing R] :
    Bosonization R (MonoidAlgebra R (Multiplicative (ZMod 2))) (DualNumber R) ≃ₐc[R]
      HopfAlgebra.SweedlerFour R :=
  let e := (Bosonization.toSmashAlgEquiv R (MonoidAlgebra R Z2G) (DualNumber R)).trans
    (smashDualNumberAlgEquiv R)
  have hf (b : DualNumber R) (h : MonoidAlgebra R Z2G) : e (Bosonization.bosonize R b h) =
      fromDualNumberAlgHom R b * fromZModTwoAlgHom R h := by
    simp only [e, AlgEquiv.trans_apply, Bosonization.toSmashAlgEquiv_apply,
      Bosonization.toSmashProduct_bosonize]
    rfl
  BialgEquiv.ofAlgEquiv e
    (Bosonization.algHom_ext (DualNumber.algHom_ext (by simp [hf, counit_x]))
      (multZMod2_algHom_ext (by simp [hf, counit_g])))
    (Bosonization.algHom_ext (DualNumber.algHom_ext (by
        let rb : Coalgebra.Repr R (DualNumber.eps : DualNumber R) Bool :=
          ⟨Finset.univ, fun b ↦ cond b DualNumber.eps 1, fun b ↦ cond b 1 DualNumber.eps,
            by simp⟩
        let rh : Coalgebra.Repr R (1 : MonoidAlgebra R Z2G) Unit :=
          ⟨{()}, fun _ ↦ 1, fun _ ↦ 1, by simp [Bialgebra.comul_one, Algebra.TensorProduct.one_def]⟩
        simp only [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply,
          Bosonization.includeLeftAlgHom_apply, Bosonization.comul_bosonize_sum rb rh]
        simp [hf, rb, rh, Algebra.TensorProduct.map_tmul, comul_x, add_comm]))
      (multZMod2_algHom_ext (by
        let rb : Coalgebra.Repr R (1 : DualNumber R) Unit := ⟨{()}, fun _ ↦ 1, fun _ ↦ 1, by simp⟩
        let rh : Coalgebra.Repr R (MonoidAlgebra.single g1Z2 (1 : R)) Unit :=
          ⟨{()}, fun _ ↦ MonoidAlgebra.single g1Z2 1, fun _ ↦ MonoidAlgebra.single g1Z2 1, by simp⟩
        simp only [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply,
          Bosonization.includeRightAlgHom_apply, Bosonization.comul_bosonize_sum rb rh]
        simp [hf, rb, rh, Algebra.TensorProduct.map_tmul, comul_g])))

@[instance_reducible]
private noncomputable def sweedlerSelfLeftComodule :
    LeftComodule ℤ (SweedlerFour ℤ) (SweedlerFour ℤ) where
  lcoact := comul (R := ℤ); lcoassoc := coassoc; lcounit := rTensor_counit_comp_comul

/-- Negative witness: Sweedler's $H_4(\mathbb{Z})$ with left multiplication and regular left
coaction fails the left-left Yetter–Drinfeld compatibility condition. -/
theorem exists_not_leftYetterDrinfeldModule :
    ∃ (R H V : Type) (_ : CommRing R) (_ : Ring H) (_ : Bialgebra R H) (_ : AddCommGroup V)
      (_ : Module R V) (_ : Module H V) (_ : IsScalarTower R H V) (_ : LeftComodule R H V)
      (_ : Nontrivial V), ¬ LeftYetterDrinfeldModule R H V := by
  let := sweedlerSelfLeftComodule
  refine ⟨ℤ, SweedlerFour ℤ, SweedlerFour ℤ, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, sweedlerSelfLeftComodule,
    inferInstance, fun hYD ↦ ?_⟩
  let r : Coalgebra.Repr ℤ (g : SweedlerFour ℤ) Unit := ⟨{()}, fun _ ↦ g, fun _ ↦ g, by simp⟩
  have hcomp := LeftYetterDrinfeldModule.yd_compat_sum ℤ (SweedlerFour ℤ) (SweedlerFour ℤ) r x
  have hL : ∀ z : SweedlerFour ℤ, lcoact (R := ℤ) (C := SweedlerFour ℤ) z = comul z := fun _ ↦ rfl
  simp only [r, Finset.sum_singleton, smul_eq_mul, ydActLinearMap_apply, hL, g_mul_x, comul_gx,
    comul_x, map_add, rTensor_tmul, mulRight_apply, map_tmul, mulLeft_apply, one_mul, mul_one,
    gx_mul_g, g_mul_g] at hcomp
  have hproj := congrArg ((_root_.TensorProduct.lid ℤ (SweedlerFour ℤ)).toLinearMap ∘ₗ
    (c1Hom : SweedlerFour ℤ →ₗ[ℤ] ℤ).rTensor (SweedlerFour ℤ)) hcomp
  simp [c1Hom_apply, g_c1, neg_c1, x_c1, one_c1, gx_c1] at hproj
  exact one_ne_zero (congrArg cgx hproj.symm)
end SweedlerAndNegative

end HopfAlgebra
