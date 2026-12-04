module

public import PaperLib.AlgebraicTopology.ChromaticHomotopy.NormResidue
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import TauCeti.FieldTheory.GaloisCohomology.MuTwo.Cup
public import TauCeti.NumberTheory.ClassFieldTheory.Local.Symbol

import Mathlib.NumberTheory.Cyclotomic.Gal
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Comparison
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Functoriality

/-!
# Tate Untwisting and Cyclotomic Extension Degree Coprimality (under standard Lean axioms)

Standard-Lean-axioms Galois-module untwisting for `MilnorKTheory.tateTwistRep` in the presence
of primitive roots of unity, together with prime-cyclotomic degree bounds:

1. **Tate untwisting via a primitive $m$-th root of unity**: trivial $G_F$-action on
   $\mu_m^{\otimes k}$ (`tateTwist_smul_eq_self_of_isPrimitiveRoot`), one-step and arbitrary-weight
   $G_F$-equivariant isomorphisms (`tateTwistSuccIsoOfPrimitiveRoot`,
   `tateTwistIsoOfPrimitiveRoot`), and degree-$2$ cohomology identifications
   `tateTwistTwoCohomologyEquivMuNRep` (intertwining the Galois symbol with
   `TauCeti.ClassFieldTheory.kummerCupPairing`) and `tateTwistTwoCohomologyEquivTrivialF2` at
   $m = 2$ (intertwining with `TauCeti.trivialF2TopPairing`).
2. **Cyclotomic extension degree coprimality**: for a prime $\ell$ invertible in $F$ and a
   primitive $\ell$-th root of unity $\zeta$, $F(\zeta)/F$ is a finite separable cyclotomic
   extension of degree dividing $\ell - 1$ and hence coprime to $\ell$.

## Main definitions

- `PaperLib.MilnorKTheory.tateTwistSuccIsoOfPrimitiveRoot`: one-step $G_F$-equivariant Tate
  untwisting isomorphism $\mu_m^{\otimes (n+1)} \cong \mu_m^{\otimes n}$.
- `PaperLib.MilnorKTheory.tateTwistIsoOfPrimitiveRoot`: arbitrary-weight $G_F$-equivariant Tate
  untwisting isomorphism $\mu_m^{\otimes n} \cong \mu_m^{\otimes j}$.
- `PaperLib.MilnorKTheory.tateTwistTwoCohomologyEquivMuNRep`: degree-$2$ cohomology identification
  $H_{\mathrm{cont}}^2(G_F, \mu_m^{\otimes 2}) \simeq_+ H_{\mathrm{cont}}^2(G_F, \mu_m)$.
- `PaperLib.MilnorKTheory.tateTwistTwoCohomologyEquivTrivialF2`: mod-$2$ degree-$2$ cohomology
  identification $H_{\mathrm{cont}}^2(G_F, \mu_2^{\otimes 2}) \simeq_+
  H_{\mathrm{cont}}^2(G_F, \mathbb{F}_2)$.

## Main results

- `PaperLib.MilnorKTheory.tateTwist_smul_eq_self_of_isPrimitiveRoot`,
  `PaperLib.MilnorKTheory.tateTwistIsoOfPrimitiveRoot_self`,
  `PaperLib.MilnorKTheory.tateTwistIsoOfPrimitiveRoot_symm`,
  `PaperLib.MilnorKTheory.tateTwistTwoCohomologyEquivMuNRep_galoisSymbolUnmod_symbol₂`,
  `PaperLib.MilnorKTheory.tateTwistTwoCohomologyEquivTrivialF2_galoisSymbolUnmod_symbol₂`.
- `PaperLib.MilnorKTheory.isCyclotomicExtension_adjoin_primitiveRoot`,
  `PaperLib.MilnorKTheory.finiteDimensional_adjoin_primitiveRoot`,
  `PaperLib.MilnorKTheory.isSeparable_adjoin_primitiveRoot`,
  `PaperLib.MilnorKTheory.finrank_adjoin_primitiveRoot_dvd_sub_one`,
  `PaperLib.MilnorKTheory.coprime_finrank_adjoin_primitiveRoot`.
- `PaperLib.MilnorKTheory.exists_primitiveRoot_rat_two_tateTwist_smul_eq_self`,
  `PaperLib.MilnorKTheory.coprime_finrank_adjoin_neg_one_rat`.

## References

- P. Gille, T. Szamuely, *Central Simple Algebras and Galois Cohomology*, Cambridge University
  Press (2006), DOI `10.1017/CBO9780511607219`.
- J.-P. Serre, *Galois Cohomology*, Springer (1997), DOI `10.1007/978-3-642-59141-9`.
- J. Milnor, *Algebraic $K$-theory and quadratic forms*, Inventiones Mathematicae 9 (1970),
  318–344, DOI `10.1007/BF01425486`.
-/

public section

open CategoryTheory
open TauCeti (AbsoluteGaloisGroup)
open MilnorKTheory
open scoped TensorProduct

namespace PaperLib.MilnorKTheory

/-! ### Standard-Lean-axioms Tate Untwisting via a Primitive $m$-th Root of Unity -/

section TateUntwisting

universe u

variable {F : Type u} [Field F]

private theorem neZero_of_isUnit_natCast {m : ℕ} (hm : IsUnit (m : F)) : NeZero m :=
  ⟨fun h ↦ hm.ne_zero (by rw [h, Nat.cast_zero])⟩

private theorem zmod2_eq_zero_or_one (d : ZMod 2) : d = 0 ∨ d = 1 := by
  fin_cases d
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- When $F$ contains a primitive $m$-th root of unity $\zeta$ ($m \in F^\times$), the absolute
Galois group $G_F$ acts trivially on every Tate twist $\mu_m^{\otimes k}$. -/
theorem tateTwist_smul_eq_self_of_isPrimitiveRoot {m : ℕ} (hm : IsUnit (m : F)) {ζ : F}
    (hζ : IsPrimitiveRoot ζ m) (k : ℕ) (g : AbsoluteGaloisGroup F) (x : TateTwist F m k) :
    g • x = x := by
  have : NeZero m := neZero_of_isUnit_natCast hm
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    rw [smul_comm, tateTwist_smul_tprod]
    congr 2; funext i; exact TauCeti.smul_kummerCoeff_eq_self hζ g (f i)
  | add x y hx hy => rw [smul_add, hx, hy]

private noncomputable def kummerCoeffEquivZModOfPrimitiveRoot {m : ℕ} (hm : IsUnit (m : F))
    {ζ : F} (hζ : IsPrimitiveRoot ζ m) :
    TauCeti.KummerCoeff F m ≃ₗ[ZMod m] ZMod m :=
  have : NeZero m := neZero_of_isUnit_natCast hm
  let hζs := (hζ.map_of_injective (algebraMap F (SeparableClosure F)).injective).isUnit_unit
    (NeZero.ne m)
  hζs.zmodEquivRootsOfUnity.symm.toLinearEquiv (ZMod.map_smul _)

private noncomputable def tateTwistSuccLinearEquivOfPrimitiveRoot {m : ℕ} (hm : IsUnit (m : F))
    {ζ : F} (hζ : IsPrimitiveRoot ζ m) (n : ℕ) :
    TateTwist F m (n + 1) ≃ₗ[ZMod m] TateTwist F m n :=
  (TensorPower.mulEquiv (R := ZMod m) (M := TauCeti.KummerCoeff F m) (n := n) (m := 1)).symm.trans
    ((TensorProduct.congr (LinearEquiv.refl (ZMod m) (TateTwist F m n))
      ((PiTensorProduct.subsingletonEquiv (0 : Fin 1)).trans
        (kummerCoeffEquivZModOfPrimitiveRoot hm hζ))).trans
      (TensorProduct.rid (ZMod m) (TateTwist F m n)))

private theorem tateTwistSuccLinearEquivOfPrimitiveRoot_mul {m : ℕ} (hm : IsUnit (m : F))
    {ζ : F} (hζ : IsPrimitiveRoot ζ m) (n : ℕ) (x : TateTwist F m n)
    (y : TauCeti.KummerCoeff F m) :
    tateTwistSuccLinearEquivOfPrimitiveRoot hm hζ n
        ((tateTwistMulPairing F m n 1).bil x ((tateTwistOneAddEquiv F m).symm y)) =
      kummerCoeffEquivZModOfPrimitiveRoot hm hζ y • x := by
  rw [tateTwistMulPairing_bil_apply, TensorPower.gMul_def]
  simp only [tateTwistSuccLinearEquivOfPrimitiveRoot, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
    TensorProduct.rid_tmul]
  rw [tateTwistOneAddEquiv_symm_apply, PiTensorProduct.subsingletonEquiv_apply_tprod]

/-- **One-step Tate untwisting isomorphism**: given a primitive $m$-th root of unity $\zeta \in F$
with $m \in F^\times$, there is a canonical $G_F$-equivariant isomorphism
$\mu_m^{\otimes (n+1)} \cong \mu_m^{\otimes n}$. -/
noncomputable def tateTwistSuccIsoOfPrimitiveRoot {m : ℕ} (hm : IsUnit (m : F)) {ζ : F}
    (hζ : IsPrimitiveRoot ζ m) (n : ℕ) :
    tateTwistRep F m (n + 1) ≅ tateTwistRep F m n :=
  TauCeti.ofDiscreteModuleIso
    (tateTwistSuccLinearEquivOfPrimitiveRoot hm hζ n).toAddEquiv.toIntLinearEquiv fun g x ↦ by
      rw [tateTwist_smul_eq_self_of_isPrimitiveRoot hm hζ (n + 1) g x,
        tateTwist_smul_eq_self_of_isPrimitiveRoot hm hζ n g]

private theorem tateTwistSuccIsoOfPrimitiveRoot_hom_apply {m : ℕ} (hm : IsUnit (m : F)) {ζ : F}
    (hζ : IsPrimitiveRoot ζ m) (n : ℕ) (x : TateTwist F m (n + 1)) :
    (tateTwistSuccIsoOfPrimitiveRoot hm hζ n).hom.hom x =
      tateTwistSuccLinearEquivOfPrimitiveRoot hm hζ n x := by
  have h := TauCeti.ofDiscreteModuleIso_hom
    (tateTwistSuccLinearEquivOfPrimitiveRoot hm hζ n).toAddEquiv.toIntLinearEquiv
    (fun g z ↦ by
      rw [tateTwist_smul_eq_self_of_isPrimitiveRoot hm hζ (n + 1) g z,
        tateTwist_smul_eq_self_of_isPrimitiveRoot hm hζ n g])
  exact (congrArg (fun f ↦ f.hom x) h).trans (TauCeti.ofDiscreteModuleMap_hom_apply _ _ x)

private noncomputable def tateTwistToZeroIsoOfPrimitiveRoot {m : ℕ} (hm : IsUnit (m : F)) {ζ : F}
    (hζ : IsPrimitiveRoot ζ m) : ∀ k : ℕ, tateTwistRep F m k ≅ tateTwistRep F m 0
  | 0 => Iso.refl _
  | k + 1 =>
    (tateTwistSuccIsoOfPrimitiveRoot hm hζ k).trans (tateTwistToZeroIsoOfPrimitiveRoot hm hζ k)

/-- **Arbitrary-weight Tate untwisting isomorphism**: given a primitive $m$-th root of unity
$\zeta \in F$ with $m \in F^\times$, there is a canonical $G_F$-equivariant isomorphism
$\mu_m^{\otimes n} \cong \mu_m^{\otimes j}$ for all $n, j \in \mathbb{N}$. -/
noncomputable def tateTwistIsoOfPrimitiveRoot {m : ℕ} (hm : IsUnit (m : F)) {ζ : F}
    (hζ : IsPrimitiveRoot ζ m) (n j : ℕ) :
    tateTwistRep F m n ≅ tateTwistRep F m j :=
  (tateTwistToZeroIsoOfPrimitiveRoot hm hζ n).trans
    (tateTwistToZeroIsoOfPrimitiveRoot hm hζ j).symm

/-- The Tate untwisting isomorphism from weight $n$ to itself is the identity isomorphism. -/
@[simp, grind =] theorem tateTwistIsoOfPrimitiveRoot_self {m : ℕ} (hm : IsUnit (m : F)) {ζ : F}
    (hζ : IsPrimitiveRoot ζ m) (n : ℕ) :
    tateTwistIsoOfPrimitiveRoot hm hζ n n = Iso.refl _ :=
  Iso.self_symm_id _

/-- Inverting the Tate untwisting isomorphism swaps its source and target weights. -/
@[simp, grind =] theorem tateTwistIsoOfPrimitiveRoot_symm {m : ℕ} (hm : IsUnit (m : F)) {ζ : F}
    (hζ : IsPrimitiveRoot ζ m) (n j : ℕ) :
    (tateTwistIsoOfPrimitiveRoot hm hζ n j).symm = tateTwistIsoOfPrimitiveRoot hm hζ j n := by
  simp [tateTwistIsoOfPrimitiveRoot]

private noncomputable def continuousCohomologyIsoAddEquiv
    {A B : TopRep ℤ (AbsoluteGaloisGroup F)} (e : A ≅ B) (q : ℕ) :
    continuousCohomology q A ≃+ continuousCohomology q B where
  toFun := TauCeti.ContinuousCohomology.coeffMap e.hom q
  invFun := TauCeti.ContinuousCohomology.coeffMap e.inv q
  left_inv x := by
    rw [← ConcreteCategory.comp_apply, ← TauCeti.ContinuousCohomology.coeffMap_comp,
      Iso.hom_inv_id, TauCeti.ContinuousCohomology.coeffMap_id, ConcreteCategory.id_apply]
  right_inv x := by
    rw [← ConcreteCategory.comp_apply, ← TauCeti.ContinuousCohomology.coeffMap_comp,
      Iso.inv_hom_id, TauCeti.ContinuousCohomology.coeffMap_id, ConcreteCategory.id_apply]
  map_add' := map_add _

private theorem locallyCompact_absoluteGaloisGroup : LocallyCompactSpace (AbsoluteGaloisGroup F) :=
  have : R1Space (AbsoluteGaloisGroup F) := @T2Space.r1Space _ _ krullTopology_t2
  have : WeaklyLocallyCompactSpace (AbsoluteGaloisGroup F) :=
    ⟨fun _ ↦ ⟨Set.univ, isCompact_univ, Filter.univ_mem⟩⟩
  WeaklyLocallyCompactSpace.locallyCompactSpace

private noncomputable def explicitH2EquivKummer (m : ℕ) :
    TauCeti.ContCohomology.H2 (AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F m) ≃+
      continuousCohomology 2
        (TauCeti.ofDiscreteModule ℤ (AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F m)) :=
  have : LocallyCompactSpace (AbsoluteGaloisGroup F) := locallyCompact_absoluteGaloisGroup
  TauCeti.ContCohomology.explicitH2AddEquivContinuousCohomology
    (AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F m)

private theorem explicitH2EquivKummer_cup11 {m : ℕ}
    (μ : TauCeti.KummerCoeff F m →+ TauCeti.KummerCoeff F m →+ TauCeti.KummerCoeff F m)
    (hμ : ∀ (g : AbsoluteGaloisGroup F) (x y : TauCeti.KummerCoeff F m),
      μ (g • x) (g • y) = g • μ x y)
    (x y : TauCeti.ContCohomology.H1 (AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F m)) :
    (TauCeti.ofDiscreteModulePairing μ hμ).cup 1 1
        (TauCeti.ContCohomology.explicitH1AddEquivContinuousCohomology
          (AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F m) x)
        (TauCeti.ContCohomology.explicitH1AddEquivContinuousCohomology
          (AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F m) y) =
      explicitH2EquivKummer (F := F) m
        (TauCeti.ContCohomology.explicitCup11 (AbsoluteGaloisGroup F)
          (TauCeti.KummerCoeff F m) (TauCeti.KummerCoeff F m) (TauCeti.KummerCoeff F m)
          μ continuous_of_discreteTopology hμ x y) := by
  have : LocallyCompactSpace (AbsoluteGaloisGroup F) := locallyCompact_absoluteGaloisGroup
  exact TauCeti.ContCohomology.explicitAddEquiv_cup11 (G := AbsoluteGaloisGroup F)
    (M := TauCeti.KummerCoeff F m) (N := TauCeti.KummerCoeff F m) (P := TauCeti.KummerCoeff F m)
    (μ := μ) (hequiv := hμ) x y

/-- **Degree-$2$ Tate untwisting to `TauCeti.ClassFieldTheory.muNRep`**: given $m \in F^\times$
and a primitive $m$-th root of unity $\zeta \in F$, identifies
$H_{\mathrm{cont}}^2(G_F, \mu_m^{\otimes 2}) \simeq_+ H_{\mathrm{cont}}^2(G_F, \mu_m)$. -/
noncomputable def tateTwistTwoCohomologyEquivMuNRep {m : ℕ} (hm : IsUnit (m : F)) {ζ : F}
    (hζ : IsPrimitiveRoot ζ m) :
    continuousCohomology 2 (tateTwistRep F m 2) ≃+
      continuousCohomology 2 (TauCeti.ClassFieldTheory.muNRep m F) :=
  let e21 : tateTwistRep F m 2 ≅
      TauCeti.ofDiscreteModule ℤ (AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F m) :=
    (tateTwistSuccIsoOfPrimitiveRoot hm hζ 1).trans (tateTwistOneIso F m)
  { toFun z := TauCeti.ClassFieldTheory.muNRepH2Equiv m F
      ((explicitH2EquivKummer (F := F) m).symm
        (TauCeti.ContinuousCohomology.coeffMap e21.hom 2 z))
    invFun w := TauCeti.ContinuousCohomology.coeffMap e21.inv 2
      (explicitH2EquivKummer (F := F) m ((TauCeti.ClassFieldTheory.muNRepH2Equiv m F).symm w))
    left_inv z := by
      dsimp only
      rw [AddEquiv.symm_apply_apply, AddEquiv.apply_symm_apply, ← ConcreteCategory.comp_apply,
        ← TauCeti.ContinuousCohomology.coeffMap_comp, Iso.hom_inv_id,
        TauCeti.ContinuousCohomology.coeffMap_id, ConcreteCategory.id_apply]
    right_inv w := by
      dsimp only
      rw [← ConcreteCategory.comp_apply, ← TauCeti.ContinuousCohomology.coeffMap_comp,
        Iso.inv_hom_id, TauCeti.ContinuousCohomology.coeffMap_id, ConcreteCategory.id_apply,
        AddEquiv.symm_apply_apply, AddEquiv.apply_symm_apply]
    map_add' x y := by
      dsimp only
      rw [map_add, (explicitH2EquivKummer (F := F) m).symm.map_add,
        (TauCeti.ClassFieldTheory.muNRepH2Equiv m F).map_add] }

private theorem tateTwistTwoCohomologyEquivMuNRep_apply {m : ℕ} (hm : IsUnit (m : F)) {ζ : F}
    (hζ : IsPrimitiveRoot ζ m) (z : continuousCohomology 2 (tateTwistRep F m 2)) :
    tateTwistTwoCohomologyEquivMuNRep hm hζ z =
      TauCeti.ClassFieldTheory.muNRepH2Equiv m F
        ((explicitH2EquivKummer (F := F) m).symm
          (TauCeti.ContinuousCohomology.coeffMap
            (((tateTwistSuccIsoOfPrimitiveRoot hm hζ 1).trans (tateTwistOneIso F m)).hom) 2 z)) :=
  rfl

private theorem tateTwistTwoToKummer_bil_apply {m : ℕ} (hm : IsUnit (m : F)) {ζ : F}
    (hζ : IsPrimitiveRoot ζ m) (u v : TauCeti.KummerCoeff F m) :
    ((tateTwistSuccIsoOfPrimitiveRoot hm hζ 1).trans (tateTwistOneIso F m)).hom
        ((tateTwistMulPairing F m 1 1).bil ((tateTwistOneAddEquiv F m).symm u)
          ((tateTwistOneAddEquiv F m).symm v)) =
      kummerCoeffEquivZModOfPrimitiveRoot hm hζ v • u := by
  have hstep1 : (tateTwistSuccIsoOfPrimitiveRoot hm hζ 1).hom.hom
      ((tateTwistMulPairing F m 1 1).bil ((tateTwistOneAddEquiv F m).symm u)
        ((tateTwistOneAddEquiv F m).symm v)) =
      kummerCoeffEquivZModOfPrimitiveRoot hm hζ v • (tateTwistOneAddEquiv F m).symm u :=
    (tateTwistSuccIsoOfPrimitiveRoot_hom_apply hm hζ 1 _).trans
      (tateTwistSuccLinearEquivOfPrimitiveRoot_mul hm hζ 1 _ v)
  refine (ConcreteCategory.comp_apply _ _ _).trans ?_
  change (tateTwistOneIso F m).hom.hom ((tateTwistSuccIsoOfPrimitiveRoot hm hζ 1).hom.hom _) = _
  rw [hstep1, tateTwistOneIso_hom_hom_apply]
  exact (ZMod.map_smul (tateTwistOneAddEquiv F m).toAddMonoidHom _ _).trans
    (by rw [AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply])

private theorem kummerCoeffPairing_kummerCupPairing_eq_smul {m : ℕ} [NeZero m]
    (hm : IsUnit (m : F)) {ζ : F} (hζ : IsPrimitiveRoot ζ m) (x y : TauCeti.KummerCoeff F m) :
    TauCeti.ClassFieldTheory.kummerCoeffPairing
        (TauCeti.ClassFieldTheory.kummerCupPairing ζ hζ) x y =
      kummerCoeffEquivZModOfPrimitiveRoot hm hζ y • x := by
  have hsymm :
      TauCeti.ClassFieldTheory.kummerCoeffPairing
          (TauCeti.ClassFieldTheory.kummerCupPairing ζ hζ) x y =
        TauCeti.ClassFieldTheory.kummerCoeffPairing
          (TauCeti.ClassFieldTheory.kummerCupPairing ζ hζ) y x := by
    apply (TauCeti.ClassFieldTheory.kummerCoeffEquivMuNRep m F).injective
    rw [TauCeti.ClassFieldTheory.kummerCoeffEquivMuNRep_kummerCoeffPairing,
      TauCeti.ClassFieldTheory.kummerCoeffEquivMuNRep_kummerCoeffPairing,
      TauCeti.ClassFieldTheory.kummerCupPairing_bil_comm]
  rw [hsymm]
  set hζs := (hζ.map_of_injective (algebraMap F (SeparableClosure F)).injective).isUnit_unit
    (NeZero.ne m)
  set r : ZMod m := kummerCoeffEquivZModOfPrimitiveRoot hm hζ y
  have hy : ((y.toMul : (SeparableClosure F)ˣ) : SeparableClosure F) =
      algebraMap F (SeparableClosure F) ζ ^ (r.val : ℤ) := by
    have h := hζs.coe_zmodEquivRootsOfUnity_apply_natCast r.val
    have hr : hζs.zmodEquivRootsOfUnity (r.val : ZMod m) = y := by
      rw [ZMod.natCast_zmod_val]; exact hζs.zmodEquivRootsOfUnity.apply_symm_apply y
    rw [hr] at h
    rw [zpow_natCast, h, Units.val_pow_eq_pow_val, IsUnit.unit_spec]
  rw [TauCeti.ClassFieldTheory.kummerCoeffPairing_kummerCupPairing_of_eq_pow ζ hζ hy x,
    ← Int.cast_smul_eq_zsmul (ZMod m), Int.cast_natCast, ZMod.natCast_zmod_val]

private theorem coeffMap_tateTwistOne_galoisSymbolDegOne {m : ℕ} (hm : IsUnit (m : F)) (c : Fˣ) :
    TauCeti.ContinuousCohomology.coeffMap (tateTwistOneIso F m).hom 1
        (galoisSymbolDegOne F m hm (Additive.ofMul c)) =
      Multiplicative.toAdd (TauCeti.kummerMapCanonical F m hm c) := by
  rw [galoisSymbolDegOne_ofMul, ← ConcreteCategory.comp_apply,
    ← TauCeti.ContinuousCohomology.coeffMap_comp, Iso.inv_hom_id,
    TauCeti.ContinuousCohomology.coeffMap_id, ConcreteCategory.id_apply]

private theorem tateTwistTwo_cup_kummer {m : ℕ} [NeZero m] (hm : IsUnit (m : F)) {ζ : F}
    (hζ : IsPrimitiveRoot ζ m) (a b : Fˣ) :
    TauCeti.ContinuousCohomology.coeffMap
        (((tateTwistSuccIsoOfPrimitiveRoot hm hζ 1).trans (tateTwistOneIso F m)).hom) 2
        (galoisSymbolUnmod F m hm 2 (symbol₂ a b)) =
      (TauCeti.ofDiscreteModulePairing
        (TauCeti.ClassFieldTheory.kummerCoeffPairing
          (TauCeti.ClassFieldTheory.kummerCupPairing ζ hζ))
        (TauCeti.ClassFieldTheory.kummerCoeffPairing_smul
          (TauCeti.ClassFieldTheory.kummerCupPairing ζ hζ))).cup 1 1
        (Multiplicative.toAdd (TauCeti.kummerMapCanonical F m hm a))
        (Multiplicative.toAdd (TauCeti.kummerMapCanonical F m hm b)) := by
  let e21 : tateTwistRep F m 2 ≅
      TauCeti.ofDiscreteModule ℤ (AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F m) :=
    (tateTwistSuccIsoOfPrimitiveRoot hm hζ 1).trans (tateTwistOneIso F m)
  let P := TauCeti.ClassFieldTheory.kummerCupPairing ζ hζ
  let μ := TauCeti.ClassFieldTheory.kummerCoeffPairing P
  let hμ := TauCeti.ClassFieldTheory.kummerCoeffPairing_smul P
  let P₁ := TauCeti.ofDiscreteModulePairing μ hμ
  have hcompat : ∀ (x y : TateTwist F m 1),
      e21.hom ((tateTwistMulPairing F m 1 1).bil x y) =
        P₁.bil ((tateTwistOneIso F m).hom x) ((tateTwistOneIso F m).hom y) := fun x y ↦ by
    obtain ⟨u, rfl⟩ := (tateTwistOneAddEquiv F m).symm.surjective x
    obtain ⟨v, rfl⟩ := (tateTwistOneAddEquiv F m).symm.surjective y
    have hrhs : P₁.bil ((tateTwistOneIso F m).hom ((tateTwistOneAddEquiv F m).symm u))
        ((tateTwistOneIso F m).hom ((tateTwistOneAddEquiv F m).symm v)) = μ u v := by
      refine (TauCeti.ofDiscreteModulePairing_bil_apply μ hμ _ _).trans ?_
      have h1 (w : TauCeti.KummerCoeff F m) :
          (tateTwistOneIso F m).hom.hom ((tateTwistOneAddEquiv F m).symm w) = w :=
        (tateTwistOneIso_hom_hom_apply F m _).trans (AddEquiv.apply_symm_apply _ w)
      change μ ((tateTwistOneIso F m).hom.hom ((tateTwistOneAddEquiv F m).symm u))
        ((tateTwistOneIso F m).hom.hom ((tateTwistOneAddEquiv F m).symm v)) = μ u v
      rw [h1 u, h1 v]
    rw [tateTwistTwoToKummer_bil_apply hm hζ u v, hrhs,
      kummerCoeffPairing_kummerCupPairing_eq_smul hm hζ u v]
  rw [galoisSymbolUnmod_symbol₂]
  have hcup := (tateTwistMulPairing F m 1 1).cup_coeffMap P₁
    (tateTwistOneIso F m).hom (tateTwistOneIso F m).hom e21.hom hcompat 1 1
    (galoisSymbolDegOne F m hm (Additive.ofMul a))
    (galoisSymbolDegOne F m hm (Additive.ofMul b))
  rw [coeffMap_tateTwistOne_galoisSymbolDegOne hm a,
    coeffMap_tateTwistOne_galoisSymbolDegOne hm b] at hcup
  exact hcup

/-- Under `PaperLib.MilnorKTheory.tateTwistTwoCohomologyEquivMuNRep`, the degree-$2$ Galois symbol
of $\{a, b\}$ maps to the cup product of Kummer classes along
`TauCeti.ClassFieldTheory.kummerCupPairing`. -/
theorem tateTwistTwoCohomologyEquivMuNRep_galoisSymbolUnmod_symbol₂ {m : ℕ} [NeZero m]
    (hm : IsUnit (m : F)) {ζ : F} (hζ : IsPrimitiveRoot ζ m) (a b : Fˣ) :
    tateTwistTwoCohomologyEquivMuNRep hm hζ (galoisSymbolUnmod F m hm 2 (symbol₂ a b)) =
      (TauCeti.ClassFieldTheory.kummerCupPairing ζ hζ).cup 1 1
        (TauCeti.ClassFieldTheory.kummerClass F hm a)
        (TauCeti.ClassFieldTheory.kummerClass F hm b) := by
  rw [tateTwistTwoCohomologyEquivMuNRep_apply, tateTwistTwo_cup_kummer hm hζ a b,
    TauCeti.explicitIso_kummerMap, TauCeti.explicitIso_kummerMap, explicitH2EquivKummer_cup11,
    AddEquiv.symm_apply_apply, TauCeti.ClassFieldTheory.kummerClass_eq_muNRepH1Equiv_kummerMap,
    TauCeti.ClassFieldTheory.kummerClass_eq_muNRepH1Equiv_kummerMap,
    TauCeti.ClassFieldTheory.cup_muNRepH1Equiv]

private theorem isPrimitiveRoot_neg_one_of_invertible_two [Invertible (2 : F)] :
    IsPrimitiveRoot (-1 : F) 2 := by
  have hchar : ringChar F ≠ 2 := fun h ↦
    Invertible.ne_zero (2 : F) ((ringChar.spec F 2).mpr (h ▸ dvd_rfl))
  exact IsPrimitiveRoot.neg_one (p := ringChar F) (h := ringChar.of_eq rfl) hchar

/-- **Degree-$2$ mod-$2$ Tate untwisting to `TauCeti.trivialF2`**: when $2$ is invertible in $F$,
identifies $H_{\mathrm{cont}}^2(G_F, \mu_2^{\otimes 2}) \simeq_+
H_{\mathrm{cont}}^2(G_F, \mathbb{F}_2)$. -/
noncomputable def tateTwistTwoCohomologyEquivTrivialF2 [Invertible (2 : F)] :
    continuousCohomology 2 (tateTwistRep F 2 2) ≃+
      continuousCohomology 2 (TauCeti.trivialF2 (AbsoluteGaloisGroup F)) :=
  continuousCohomologyIsoAddEquiv
    ((tateTwistSuccIsoOfPrimitiveRoot (isUnit_of_invertible (2 : F))
      (isPrimitiveRoot_neg_one_of_invertible_two (F := F)) 1).trans
      ((tateTwistOneIso F 2).trans (TauCeti.kummerCoeffIsoTrivialF2 F))) 2

private theorem kummerCoeffEquivZMod_neg_one_eq_mu2EquivZMod2 [Invertible (2 : F)]
    (x : TauCeti.KummerCoeff F 2) :
    kummerCoeffEquivZModOfPrimitiveRoot (isUnit_of_invertible (2 : F))
        (isPrimitiveRoot_neg_one_of_invertible_two (F := F)) x =
      TauCeti.mu2EquivZMod2 F x := by
  let e := kummerCoeffEquivZModOfPrimitiveRoot (isUnit_of_invertible (2 : F))
    (isPrimitiveRoot_neg_one_of_invertible_two (F := F))
  rcases TauCeti.eq_zero_or_eq_mu2NegOne x with rfl | rfl
  · rw [map_zero, map_zero]
  · rw [TauCeti.mu2EquivZMod2_apply_mu2NegOne]
    have hne : e TauCeti.mu2NegOne ≠ 0 := fun h0 ↦
      TauCeti.mu2NegOne_ne_zero (e.injective (h0.trans (map_zero _).symm))
    rcases zmod2_eq_zero_or_one (e TauCeti.mu2NegOne) with h | h
    · exact absurd h hne
    · exact h

section TrivialF2Kummer

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

private theorem coeffMap_kummerCoeffIsoTrivialF2_kummerMapCanonical [Invertible (2 : F)]
    (c : Fˣ) :
    TauCeti.ContinuousCohomology.coeffMap (TauCeti.kummerCoeffIsoTrivialF2 F).hom 1
        (Multiplicative.toAdd
          (TauCeti.kummerMapCanonical F 2 (isUnit_of_invertible (2 : F)) c)) =
      TauCeti.kummerClass c := by
  have : ContinuousSMul (AbsoluteGaloisGroup F) (TauCeti.trivialF2 (AbsoluteGaloisGroup F)).V :=
    (TauCeti.isSmoothDiscrete_trivialF2 (AbsoluteGaloisGroup F)).continuousSMul
  let φ : TauCeti.ofDiscreteModule ℤ (AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F 2) ⟶
      TauCeti.ofDiscreteModule ℤ (AbsoluteGaloisGroup F)
        (TauCeti.trivialF2 (AbsoluteGaloisGroup F)).V :=
    TauCeti.ofDiscreteModuleMap (TauCeti.kummerCoeffEquiv F).toAddMonoidHom.toIntLinearMap
      (TauCeti.kummerCoeffEquiv_equivariant F)
  have hhom : (TauCeti.kummerCoeffIsoTrivialF2 F).hom =
      φ ≫ eqToHom (TauCeti.ofDiscreteModule_trivialF2 (AbsoluteGaloisGroup F)) := by
    have hinv : (φ ≫ eqToHom (TauCeti.ofDiscreteModule_trivialF2 (AbsoluteGaloisGroup F))) ≫
        (TauCeti.kummerCoeffIsoTrivialF2 F).inv = 𝟙 _ := by
      rw [Category.assoc, TauCeti.eqToHom_comp_kummerCoeffIsoTrivialF2_inv]
      refine TopRep.hom_ext (DFunLike.ext _ _ fun (x : TauCeti.KummerCoeff F 2) ↦ ?_)
      have h1 : φ.hom x = TauCeti.kummerCoeffEquiv F x :=
        TauCeti.ofDiscreteModuleMap_hom_apply _ _ x
      have h2 (y : (TauCeti.trivialF2 (AbsoluteGaloisGroup F)).V) :
          (TauCeti.ofDiscreteModuleMap (TauCeti.trivialF2ToMu2 F).toAddMonoidHom.toIntLinearMap
            (fun g m ↦ map_smul (TauCeti.trivialF2ToMu2 F) g m)).hom y =
          (TauCeti.kummerCoeffEquiv F).symm y :=
        (TauCeti.ofDiscreteModuleMap_hom_apply _ _ y).trans (TauCeti.trivialF2ToMu2_apply F y)
      exact (h2 (φ.hom x)).trans ((congrArg (TauCeti.kummerCoeffEquiv F).symm h1).trans
        ((TauCeti.kummerCoeffEquiv F).symm_apply_apply x))
    calc (TauCeti.kummerCoeffIsoTrivialF2 F).hom
        = 𝟙 _ ≫ (TauCeti.kummerCoeffIsoTrivialF2 F).hom := (Category.id_comp _).symm
      _ = ((φ ≫ eqToHom (TauCeti.ofDiscreteModule_trivialF2 (AbsoluteGaloisGroup F))) ≫
            (TauCeti.kummerCoeffIsoTrivialF2 F).inv) ≫
            (TauCeti.kummerCoeffIsoTrivialF2 F).hom := by rw [hinv]
      _ = φ ≫ eqToHom (TauCeti.ofDiscreteModule_trivialF2 (AbsoluteGaloisGroup F)) := by
          rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [hhom, TauCeti.ContinuousCohomology.coeffMap_comp,
    TauCeti.ContinuousCohomology.coeffMap_eqToHom, ConcreteCategory.comp_apply,
    TauCeti.kummerClass_def, TauCeti.explicitIso_kummerMap, TauCeti.kummerCohomMap_explicitH1]
  refine congrArg _ ?_
  have hpair : TauCeti.ofDiscreteModulePair
      (ContinuousMonoidHom.id (AbsoluteGaloisGroup F) :
        AbsoluteGaloisGroup F →* AbsoluteGaloisGroup F)
      (TauCeti.kummerCoeffEquiv F).toAddMonoidHom.toIntLinearMap
      (TauCeti.kummerCoeffEquiv_equivariant F) = φ :=
    TauCeti.ofDiscreteModulePair_eq_of_hom_apply _ _ _ _ fun _ ↦ rfl
  rw [TauCeti.ContinuousCohomology.coeffMap_def, ← hpair,
    TauCeti.ContCohomology.explicitH1AddEquivContinuousCohomology_map (AbsoluteGaloisGroup F)
      (TauCeti.KummerCoeff F 2) (AbsoluteGaloisGroup F)
      (TauCeti.trivialF2 (AbsoluteGaloisGroup F)).V (ContinuousMonoidHom.id _)
      (TauCeti.kummerCoeffEquiv F).toAddMonoidHom (TauCeti.kummerCoeffEquiv_equivariant F)]
  refine congrArg _ ?_
  exact ((TauCeti.ContCohomology.explicitCoeff1Equiv_apply (AbsoluteGaloisGroup F)
      (TauCeti.KummerCoeff F 2) (TauCeti.kummerCoeffEquiv F) continuous_of_discreteTopology
      continuous_of_discreteTopology (TauCeti.kummerCoeffEquiv_equivariant F) _).trans
    (DFunLike.congr_fun
      (TauCeti.ContCohomology.explicitCoeff1_eq_explicitMap1 (AbsoluteGaloisGroup F)
        (TauCeti.KummerCoeff F 2) { (TauCeti.kummerCoeffEquiv F).toAddMonoidHom with
          map_smul' := TauCeti.kummerCoeffEquiv_equivariant F }
        continuous_of_discreteTopology) _)).symm

end TrivialF2Kummer

/-- Under `PaperLib.MilnorKTheory.tateTwistTwoCohomologyEquivTrivialF2`, the mod-$2$ degree-$2$
Galois symbol of $\{a, b\}$ maps to the mod-$2$ Kummer cup product $(a) \cup (b)$. -/
theorem tateTwistTwoCohomologyEquivTrivialF2_galoisSymbolUnmod_symbol₂ [Invertible (2 : F)]
    (hm : IsUnit (2 : F)) (a b : Fˣ) :
    tateTwistTwoCohomologyEquivTrivialF2 (F := F) (galoisSymbolUnmod F 2 hm 2 (symbol₂ a b)) =
      (TauCeti.trivialF2TopPairing (AbsoluteGaloisGroup F)).cup 1 1
        (TauCeti.kummerClass a) (TauCeti.kummerClass b) := by
  have hm_eq : hm = isUnit_of_invertible (2 : F) := Subsingleton.elim _ _
  subst hm_eq
  let hneg1 := isPrimitiveRoot_neg_one_of_invertible_two (F := F)
  let f₁ : tateTwistRep F 2 1 ⟶ TauCeti.trivialF2 (AbsoluteGaloisGroup F) :=
    (tateTwistOneIso F 2).hom ≫ (TauCeti.kummerCoeffIsoTrivialF2 F).hom
  let f₂ : tateTwistRep F 2 2 ⟶ TauCeti.trivialF2 (AbsoluteGaloisGroup F) :=
    (tateTwistSuccIsoOfPrimitiveRoot (isUnit_of_invertible (2 : F)) hneg1 1).hom ≫ f₁
  have hcompat : ∀ (x y : TateTwist F 2 1),
      f₂ ((tateTwistMulPairing F 2 1 1).bil x y) =
        (TauCeti.trivialF2TopPairing (AbsoluteGaloisGroup F)).bil (f₁ x) (f₁ y) := fun x y ↦ by
    obtain ⟨u, rfl⟩ := (tateTwistOneAddEquiv F 2).symm.surjective x
    obtain ⟨v, rfl⟩ := (tateTwistOneAddEquiv F 2).symm.surjective y
    have hf₁ (w : TauCeti.KummerCoeff F 2) :
        f₁ ((tateTwistOneAddEquiv F 2).symm w) = TauCeti.kummerCoeffEquiv F w := by
      refine (ConcreteCategory.comp_apply _ _ _).trans ?_
      change (TauCeti.kummerCoeffIsoTrivialF2 F).hom
        ((tateTwistOneIso F 2).hom.hom ((tateTwistOneAddEquiv F 2).symm w)) = _
      rw [tateTwistOneIso_hom_hom_apply, AddEquiv.apply_symm_apply,
        TauCeti.kummerCoeffIsoTrivialF2_hom_apply]
    have hf₂ :
        f₂ ((tateTwistMulPairing F 2 1 1).bil ((tateTwistOneAddEquiv F 2).symm u)
          ((tateTwistOneAddEquiv F 2).symm v)) =
        TauCeti.kummerCoeffEquiv F
          (kummerCoeffEquivZModOfPrimitiveRoot (isUnit_of_invertible (2 : F)) hneg1 v • u) := by
      have hf2eq : f₂ =
          ((tateTwistSuccIsoOfPrimitiveRoot (isUnit_of_invertible (2 : F)) hneg1 1).trans
            (tateTwistOneIso F 2)).hom ≫ (TauCeti.kummerCoeffIsoTrivialF2 F).hom := by
        simp [f₂, f₁]
      rw [hf2eq, ConcreteCategory.comp_apply,
        tateTwistTwoToKummer_bil_apply (isUnit_of_invertible (2 : F)) hneg1 u v,
        TauCeti.kummerCoeffIsoTrivialF2_hom_apply]
    rw [hf₂, hf₁ u, hf₁ v, TauCeti.trivialF2TopPairing_bil_apply, TauCeti.kummerCoeffEquiv_apply,
      TauCeti.kummerCoeffEquiv_apply, TauCeti.kummerCoeffEquiv_apply,
      AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    congr 1
    exact (ZMod.map_smul (TauCeti.mu2EquivZMod2 F).toAddMonoidHom _ _).trans (by
      rw [AddEquiv.coe_toAddMonoidHom, kummerCoeffEquivZMod_neg_one_eq_mu2EquivZMod2,
        smul_eq_mul, mul_comm])
  have hcup := (tateTwistMulPairing F 2 1 1).cup_coeffMap
    (TauCeti.trivialF2TopPairing (AbsoluteGaloisGroup F)) f₁ f₁ f₂ hcompat 1 1
    (galoisSymbolDegOne F 2 (isUnit_of_invertible (2 : F)) (Additive.ofMul a))
    (galoisSymbolDegOne F 2 (isUnit_of_invertible (2 : F)) (Additive.ofMul b))
  have hkummer (c : Fˣ) :
      TauCeti.ContinuousCohomology.coeffMap f₁ 1
          (galoisSymbolDegOne F 2 (isUnit_of_invertible (2 : F)) (Additive.ofMul c)) =
        TauCeti.kummerClass c := by
    rw [galoisSymbolDegOne_ofMul, ← ConcreteCategory.comp_apply,
      ← TauCeti.ContinuousCohomology.coeffMap_comp,
      show (tateTwistOneIso F 2).inv ≫ f₁ = (TauCeti.kummerCoeffIsoTrivialF2 F).hom by simp [f₁]]
    exact coeffMap_kummerCoeffIsoTrivialF2_kummerMapCanonical c
  rw [hkummer a, hkummer b] at hcup
  change TauCeti.ContinuousCohomology.coeffMap f₂ 2
    (galoisSymbolUnmod F 2 (isUnit_of_invertible (2 : F)) 2 (symbol₂ a b)) = _
  rw [galoisSymbolUnmod_symbol₂, hcup]

end TateUntwisting

/-! ### Cyclotomic Extension Degree Coprimality -/

section CyclotomicDegree

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- Adjoining a primitive $\ell$-th root of unity $\zeta \in E$ to $F$ yields an
`IsCyclotomicExtension {ℓ} F` subextension. -/
theorem isCyclotomicExtension_adjoin_primitiveRoot {ℓ : ℕ} (hℓ : ℓ.Prime) {ζ : E}
    (hζ : IsPrimitiveRoot ζ ℓ) :
    IsCyclotomicExtension {ℓ} F (IntermediateField.adjoin F ({ζ} : Set E)) := by
  let L := IntermediateField.adjoin F ({ζ} : Set E)
  let ζL : L := ⟨ζ, IntermediateField.subset_adjoin F ({ζ} : Set E) rfl⟩
  have hζL : IsPrimitiveRoot ζL ℓ :=
    ⟨Subtype.ext hζ.pow_eq_one, fun l hl ↦ hζ.dvd_of_pow_eq_one l (congrArg Subtype.val hl)⟩
  have hint : IsIntegral F ζ :=
    ⟨Polynomial.X ^ ℓ - 1, Polynomial.monic_X_pow_sub_C 1 hℓ.ne_zero, by
      simp [hζ.pow_eq_one]⟩
  refine ⟨fun {n} hn _ ↦ ?_, fun x ↦ ?_⟩
  · obtain rfl : n = ℓ := Set.mem_singleton_iff.mp hn
    exact ⟨ζL, hζL⟩
  · have hmem : (x : E) ∈ Algebra.adjoin F ({ζ} : Set E) := by
      have hsub := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic
      have hx' : (x : E) ∈ (IntermediateField.adjoin F ({ζ} : Set E)).toSubalgebra := x.2
      rwa [hsub] at hx'
    have hmap : Algebra.adjoin F ({ζ} : Set E) =
        (Algebra.adjoin F ({ζL} : Set L)).map L.val := by
      rw [AlgHom.map_adjoin, Set.image_singleton]
      rfl
    rw [hmap, Subalgebra.mem_map] at hmem
    obtain ⟨y, hy, hyx⟩ := hmem
    have hxy : y = x := Subtype.ext hyx
    subst hxy
    refine Algebra.adjoin_mono ?_ hy
    rintro _ rfl
    exact ⟨ℓ, Set.mem_singleton ℓ, hℓ.ne_zero, hζL.pow_eq_one⟩

/-- Adjoining a primitive $\ell$-th root of unity $\zeta \in E$ produces a finite-dimensional
extension of $F$. -/
theorem finiteDimensional_adjoin_primitiveRoot {ℓ : ℕ} (hℓ : ℓ.Prime) {ζ : E}
    (hζ : IsPrimitiveRoot ζ ℓ) :
    FiniteDimensional F (IntermediateField.adjoin F ({ζ} : Set E)) := by
  have : IsCyclotomicExtension {ℓ} F (IntermediateField.adjoin F ({ζ} : Set E)) :=
    isCyclotomicExtension_adjoin_primitiveRoot hℓ hζ
  exact IsCyclotomicExtension.finiteDimensional {ℓ} F _

/-- When prime $\ell$ is invertible in $F$, adjoining a primitive $\ell$-th root of unity
$\zeta \in E$ produces a separable extension of $F$. -/
theorem isSeparable_adjoin_primitiveRoot {ℓ : ℕ} (hℓ : ℓ.Prime) (hunit : IsUnit (ℓ : F)) {ζ : E}
    (hζ : IsPrimitiveRoot ζ ℓ) :
    Algebra.IsSeparable F (IntermediateField.adjoin F ({ζ} : Set E)) := by
  have : NeZero (ℓ : F) := ⟨hunit.ne_zero⟩
  have : IsCyclotomicExtension {ℓ} F (IntermediateField.adjoin F ({ζ} : Set E)) :=
    isCyclotomicExtension_adjoin_primitiveRoot hℓ hζ
  have : IsGalois F (IntermediateField.adjoin F ({ζ} : Set E)) :=
    IsCyclotomicExtension.isGalois {ℓ} F _
  infer_instance

/-- For a prime $\ell$ invertible in $F$ and a primitive $\ell$-th root of unity $\zeta \in E$,
the degree $[F(\zeta) : F]$ divides $\ell - 1$. -/
theorem finrank_adjoin_primitiveRoot_dvd_sub_one {ℓ : ℕ} (hℓ : ℓ.Prime) (hunit : IsUnit (ℓ : F))
    {ζ : E} (hζ : IsPrimitiveRoot ζ ℓ) :
    Module.finrank F (IntermediateField.adjoin F ({ζ} : Set E)) ∣ ℓ - 1 := by
  let L := IntermediateField.adjoin F ({ζ} : Set E)
  let ζL : L := ⟨ζ, IntermediateField.subset_adjoin F ({ζ} : Set E) rfl⟩
  have hζL : IsPrimitiveRoot ζL ℓ :=
    ⟨Subtype.ext hζ.pow_eq_one, fun l hl ↦ hζ.dvd_of_pow_eq_one l (congrArg Subtype.val hl)⟩
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have : NeZero (ℓ : F) := ⟨hunit.ne_zero⟩
  have : IsCyclotomicExtension {ℓ} F L := isCyclotomicExtension_adjoin_primitiveRoot hℓ hζ
  have : FiniteDimensional F L := IsCyclotomicExtension.finiteDimensional {ℓ} F L
  have : IsGalois F L := IsCyclotomicExtension.isGalois {ℓ} F L
  have hdvd : Nat.card (L ≃ₐ[F] L) ∣ Nat.card (ZMod ℓ)ˣ :=
    Subgroup.card_dvd_of_injective (hζL.autToPow F) (hζL.autToPow_injective F)
  rw [IsGalois.card_aut_eq_finrank F L, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime hℓ] at hdvd
  exact hdvd

/-- For a prime $\ell$ invertible in $F$ and a primitive $\ell$-th root of unity $\zeta \in E$,
the degree $[F(\zeta) : F]$ is coprime to $\ell$. -/
theorem coprime_finrank_adjoin_primitiveRoot {ℓ : ℕ} (hℓ : ℓ.Prime) (hunit : IsUnit (ℓ : F))
    {ζ : E} (hζ : IsPrimitiveRoot ζ ℓ) :
    Nat.Coprime (Module.finrank F (IntermediateField.adjoin F ({ζ} : Set E))) ℓ := by
  have hp1 : 1 < ℓ := hℓ.one_lt
  refine Nat.coprime_comm.mp <| (Nat.Prime.coprime_iff_not_dvd hℓ).mpr fun hdiv ↦ ?_
  have hle : ℓ ≤ ℓ - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp1)
    (hdiv.trans (finrank_adjoin_primitiveRoot_dvd_sub_one hℓ hunit hζ))
  omega

end CyclotomicDegree

/-! ### Active Witnesses on $\mathbb{Q}$ -/

section RatWitnesses

/-- Active witness for Tate untwisting on $\mathbb{Q}$ at $m = 2$: $2$ is a unit in $\mathbb{Q}$,
$-1$ is a primitive $2$nd root of unity, and $G_{\mathbb{Q}}$ acts trivially on every Tate twist
$\mu_2^{\otimes k}$. -/
theorem exists_primitiveRoot_rat_two_tateTwist_smul_eq_self :
    IsUnit (2 : ℚ) ∧ IsPrimitiveRoot (-1 : ℚ) 2 ∧
      ∀ (k : ℕ) (g : AbsoluteGaloisGroup ℚ) (x : TateTwist ℚ 2 k), g • x = x := by
  have h2 : IsUnit (2 : ℚ) := by norm_num
  have hζ : IsPrimitiveRoot (-1 : ℚ) 2 := IsPrimitiveRoot.neg_one (p := 0) (by norm_num)
  exact ⟨h2, hζ, fun k g x ↦ tateTwist_smul_eq_self_of_isPrimitiveRoot h2 hζ k g x⟩

/-- Active witness for cyclotomic degree coprimality on $\mathbb{Q}$ at $\ell = 2$: adjoining the
primitive $2$nd root of unity $-1$ to $\mathbb{Q}$ produces an extension of degree coprime to
$2$. -/
theorem coprime_finrank_adjoin_neg_one_rat :
    Nat.Coprime (Module.finrank ℚ (IntermediateField.adjoin ℚ ({(-1 : ℚ)} : Set ℚ))) 2 := by
  have h2 : IsUnit (2 : ℚ) := by norm_num
  have hζ : IsPrimitiveRoot (-1 : ℚ) 2 := IsPrimitiveRoot.neg_one (p := 0) (by norm_num)
  exact coprime_finrank_adjoin_primitiveRoot Nat.prime_two h2 hζ

end RatWitnesses

end PaperLib.MilnorKTheory
