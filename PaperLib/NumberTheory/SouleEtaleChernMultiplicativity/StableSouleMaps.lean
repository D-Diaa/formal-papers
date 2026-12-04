module

public import PaperLib.Algebra.Group.SouleSerreClass
public import PaperLib.Algebra.Group.ToddDenominator
public import PaperLib.AlgebraicTopology.HigherKTheoryChromatic.MilnorKTheory
public import PaperLib.NumberTheory.SouleEtaleChernMultiplicativity.PadicTateCohomology
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
public import TauCeti.CategoryTheory.GrothendieckGroup.Exact
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.DeterminantK1
public import TauCeti.NumberTheory.NumberField.Kummer.SelmerGroup
public import TauCeti.RingTheory.DedekindDomain.SInteger.SelmerGroup.NumberField
public import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.NewtonPolynomial

import Mathlib.FieldTheory.RatFunc.Degree
import TauCeti.Algebra.Category.ModuleCat.Finrank
import TauCeti.FieldTheory.GaloisCohomology.Kummer
import TauCeti.LinearAlgebra.FreeModule.PID
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologyComparison

/-!
# Stable Soulé Chern Maps on $K_0$, $K_1$, $K_2^{\mathrm{M}}$, and Unramified Kummer Cohomology

This module constructs the stabilized algebraic $K$-theory Soulé Chern maps (both at finite level
$m$
and in the $p$-adic inverse limit) together with factorial-cleared integral Newton Chern characters,
Soulé Serre-class base-change isomorphisms, DVR tame-residue compatibilities, and unramified
$S$-unit Kummer cohomology classes under standard Lean axioms:

1. **Degree-$0$ Soulé Chern / rank map on $K_0(R)$**:
   `souleK0RankHom`, `souleK0FinrankEquiv`, and `souleK0RankClass` on
   `TauCeti.ExactK0 (TauCeti.finiteProjectiveModulesExactStructure R)`.
2. **Stabilized degree-$1$ and degree-$2$ Soulé Chern maps on $K_1(F)$ and $K_2^{\mathrm{M}}(F)$**:
   - Field determinant isomorphism `souleK1FieldDetEquiv : K₁(F) ≃* Fˣ`, Kummer isomorphism
     `souleK1ChernEquiv : K₁(F)/K₁(F)^m ≃* H¹_cont(G_F, μ_m^{⊗ 1})`, mod-$m$ classes
     `souleK1ChernClass`, `souleK1ChernAddHom`, `souleK1ChernClass_surjective`,
     `souleK1ChernClass_eq_one_iff_det_pow`, `souleK1DetEquiv`, `souleK1CupPairing`, and
     `souleMilnorK2ChernClass` (factoring through Tate's Steinberg vanishing).
   - Compatible $p$-adic inverse-limit lifts `soulePadicK1ChernClass`,
     `soulePadicMilnorK2ChernClass`, and uniqueness `soulePadicMilnorK2ChernClass_unique`.
   - DVR tame-residue compatibility (`souleTameResidueChern`, `souleMilnorK2_tameHom_map_eq_one`,
     `souleMilnorK2_tameHom_sUnit_eq_one`).
3. **Factorial clearing, Soulé Serre-class base change, and unramified $S$-unit Kummer classes**:
   - `souleFactorialNewtonPoly` and `souleFactorialClearedChernChar` computing
     $k!\,\mathrm{ch}_k(x)$ integrally without denominators.
   - `souleModSerreBaseChangeEquiv` and `isUnit_toddDenominator_and_factorial_of_soule`.
   - `souleUnramifiedKummerClass`, `souleUnramifiedSUnitChern`, and
     `souleUnramifiedSUnitChern_finite_range`.
4. **Non-vacuity and sharpness witnesses** over $\mathbb{Z}$, $\mathbb{Q}$, $\mathbb{F}_7$,
   $\mathbb{F}_p$, and $\mathbb{F}_p(t)$.
-/

public section

open CategoryTheory AlgebraicTopology
open TauCeti (AbsoluteGaloisGroup)

universe u

namespace NumberTheory.SouleEtaleChernMultiplicativity

/-! ### 1. Degree-$0$ Rank Chern Class on $K_0(R)$ -/

section DegreeZeroK0

private abbrev freeFinObj (R : Type u) [Ring R] (n : ℕ) :
    (TauCeti.finiteProjectiveModules R).FullSubcategory :=
  ⟨ModuleCat.of R (Fin n → R),
    TauCeti.finiteProjectiveModules_iff.mpr ⟨inferInstance, inferInstance⟩⟩

private theorem exactK0_freeFinObj (R : Type u) [Ring R] (n : ℕ) :
    (TauCeti.ExactK0.of.{u, u, u + 1} (freeFinObj R n) :
        TauCeti.ExactK0.{u} (TauCeti.finiteProjectiveModulesExactStructure R)) =
      (n : ℤ) • TauCeti.ExactK0.of.{u, u, u + 1} (TauCeti.finiteProjectiveModulesRegular R) := by
  induction n with
  | zero =>
    simp only [CharP.cast_eq_zero, zero_smul]
    have hzero : Limits.IsZero (freeFinObj R 0) :=
      { unique_to := fun Y ↦ ⟨⟨0⟩, fun f ↦ by
          apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext
          refine LinearMap.ext fun x ↦ ?_
          have hx : x = 0 := Subsingleton.elim x 0
          rw [hx, map_zero, map_zero]⟩
        unique_from := fun Y ↦ ⟨⟨0⟩, fun f ↦ by
          apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext
          exact LinearMap.ext fun _ ↦ Subsingleton.elim _ _⟩ }
    exact TauCeti.ExactK0.of_eq_zero_of_isZero hzero
  | succ k ih =>
    let fi : freeFinObj R k ⟶ freeFinObj R (k + 1) :=
      ObjectProperty.homMk (ModuleCat.ofHom
        { toFun g := Fin.snoc g 0
          map_add' a b := by
            funext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp
          map_smul' c a := by
            funext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp })
    let fp : freeFinObj R (k + 1) ⟶ freeFinObj R 1 :=
      ObjectProperty.homMk (ModuleCat.ofHom
        { toFun f _ := f (Fin.last k)
          map_add' _ _ := rfl
          map_smul' _ _ := rfl })
    let fr : freeFinObj R (k + 1) ⟶ freeFinObj R k :=
      ObjectProperty.homMk (ModuleCat.ofHom
        { toFun f j := f (Fin.castSucc j)
          map_add' _ _ := rfl
          map_smul' _ _ := rfl })
    let fs : freeFinObj R 1 ⟶ freeFinObj R (k + 1) :=
      ObjectProperty.homMk (ModuleCat.ofHom
        { toFun c := Fin.snoc 0 (c 0)
          map_add' a b := by
            funext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp
          map_smul' c a := by
            funext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp })
    have hzero : fi ≫ fp = 0 := by
      apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext
      refine LinearMap.ext fun g ↦ ?_
      funext _
      dsimp [fi, fp]
      rw [Fin.snoc_last]
      rfl
    let S : ShortComplex (TauCeti.finiteProjectiveModules R).FullSubcategory :=
      ShortComplex.mk fi fp hzero
    let sp : S.Splitting :=
      { r := fr
        s := fs
        f_r := by
          apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext
          refine LinearMap.ext fun g ↦ ?_
          funext j
          dsimp [S, fi, fr]
          rw [Fin.snoc_castSucc]
        s_g := by
          apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext
          refine LinearMap.ext fun c ↦ ?_
          funext t
          have ht : t = 0 := Subsingleton.elim t 0
          subst ht
          dsimp [S, fp, fs]
          rw [Fin.snoc_last]
        id := by
          apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext
          refine LinearMap.ext fun f ↦ ?_
          funext j
          have hid : (fr ≫ S.f + S.g ≫ fs).hom.hom f j =
              Fin.snoc (α := fun _ ↦ R) (fun i ↦ f (Fin.castSucc i)) 0 j +
                Fin.snoc (α := fun _ ↦ R) 0 (f (Fin.last k)) j := rfl
          have hrhs :
              (𝟙 S.X₂ : freeFinObj R (k + 1) ⟶ freeFinObj R (k + 1)).hom.hom f j = f j := rfl
          rw [hid, hrhs]
          refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp }
    have hconfl : (TauCeti.finiteProjectiveModulesExactStructure R).Conflation S :=
      TauCeti.ExactStructure.conflation_of_splitting _ sp
    have hadd :
        (TauCeti.ExactK0.of.{u, u, u + 1} S.X₂ :
            TauCeti.ExactK0.{u} (TauCeti.finiteProjectiveModulesExactStructure R)) =
          TauCeti.ExactK0.of.{u, u, u + 1} S.X₁ + TauCeti.ExactK0.of.{u, u, u + 1} S.X₃ :=
      TauCeti.ExactK0.of_conflation.{u, u, u + 1} hconfl
    have he1 :
        (TauCeti.ExactK0.of.{u, u, u + 1} (freeFinObj R 1) :
            TauCeti.ExactK0.{u} (TauCeti.finiteProjectiveModulesExactStructure R)) =
          TauCeti.ExactK0.of.{u, u, u + 1} (TauCeti.finiteProjectiveModulesRegular R) := by
      let e1 : freeFinObj R 1 ≅ TauCeti.finiteProjectiveModulesRegular R :=
        (TauCeti.finiteProjectiveModules R).isoMk
          (LinearEquiv.funUnique (Fin 1) R R).toModuleIso
      exact TauCeti.ExactK0.of_congr.{u, u, u + 1} e1
    dsimp [S] at hadd
    rw [hadd, ih, he1, add_comm, Nat.cast_succ, add_smul, one_smul, add_comm]

/-- The canonical rank homomorphism $K_0(R) \to_+ \mathbb{Z}$ for any principal ideal ring $R$
without zero divisors satisfying the strong rank condition. -/
noncomputable def souleK0RankHom (R : Type u) [Ring R] [NoZeroDivisors R]
    [IsPrincipalIdealRing R] [StrongRankCondition R] :
    TauCeti.ExactK0.{u} (TauCeti.finiteProjectiveModulesExactStructure R) →+ ℤ :=
  TauCeti.ExactK0.lift
    { obj P := (Module.finrank R P.obj : ℤ)
      map_conflation S hS := by
        have hs : (TauCeti.ExactStructure.split _).Conflation S := by
          rw [← TauCeti.finiteProjectiveModulesExactStructure_eq_split]; exact hS
        obtain ⟨sp⟩ := (TauCeti.ExactStructure.split_conflation S).mp hs
        have h1 : Module.Free R S.X₁.obj :=
          Module.Free.of_injective_of_projective_of_isPrincipalIdealRing
            (LinearMap.id : S.X₁.obj →ₗ[R] S.X₁.obj) Function.injective_id
        have h3 : Module.Free R S.X₃.obj :=
          Module.Free.of_injective_of_projective_of_isPrincipalIdealRing
            (LinearMap.id : S.X₃.obj →ₗ[R] S.X₃.obj) Function.injective_id
        let e : S.X₂.obj ≃ₗ[R] S.X₁.obj × S.X₃.obj :=
          { toFun x := (sp.r.hom.hom x, S.g.hom.hom x)
            invFun p := S.f.hom.hom p.1 + sp.s.hom.hom p.2
            map_add' x y := by simp
            map_smul' c x := by simp
            left_inv x := by
              change S.f.hom.hom (sp.r.hom.hom x) + sp.s.hom.hom (S.g.hom.hom x) = x
              exact congrArg (fun φ ↦ φ.hom.hom x) sp.id
            right_inv p := by
              have hfr : sp.r.hom.hom (S.f.hom.hom p.1) = p.1 :=
                congrArg (fun φ ↦ φ.hom.hom p.1) sp.f_r
              have hsr : sp.r.hom.hom (sp.s.hom.hom p.2) = 0 :=
                congrArg (fun φ ↦ φ.hom.hom p.2) sp.s_r
              have hfg : S.g.hom.hom (S.f.hom.hom p.1) = 0 :=
                congrArg (fun φ ↦ φ.hom.hom p.1) S.zero
              have hsg : S.g.hom.hom (sp.s.hom.hom p.2) = p.2 :=
                congrArg (fun φ ↦ φ.hom.hom p.2) sp.s_g
              exact Prod.ext
                (by dsimp only; rw [map_add, hfr, hsr, add_zero])
                (by dsimp only; rw [map_add, hfg, hsg, zero_add]) }
        have hfin : Module.finrank R S.X₂.obj =
            Module.finrank R S.X₁.obj + Module.finrank R S.X₃.obj :=
          e.finrank_eq.trans Module.finrank_prod
        exact_mod_cast hfin }

/-- Evaluation of `souleK0RankHom R` on an actual finitely generated projective module class
equals its `Module.finrank`. -/
@[simp, grind =] theorem souleK0RankHom_of (R : Type u) [Ring R] [NoZeroDivisors R]
    [IsPrincipalIdealRing R] [StrongRankCondition R]
    (P : (TauCeti.finiteProjectiveModules R).FullSubcategory) :
    souleK0RankHom R (TauCeti.ExactK0.of P) = (Module.finrank R P.obj : ℤ) := by
  rw [souleK0RankHom, TauCeti.ExactK0.lift_of]

/-- Evaluation of `souleK0RankHom R` on the rank-$1$ free module class `[R]` is $1$. -/
@[grind =] theorem souleK0RankHom_regular (R : Type u) [Ring R] [NoZeroDivisors R]
    [IsPrincipalIdealRing R] [StrongRankCondition R] :
    souleK0RankHom R (TauCeti.ExactK0.of (TauCeti.finiteProjectiveModulesRegular R)) = 1 := by
  rw [souleK0RankHom_of, TauCeti.finiteProjectiveModulesRegular_obj, ModuleCat.finrank_of_self,
    Nat.cast_one]

/-- Every element of $K_0(R)$ for an integral PID $R$ is an integer multiple of `[R]`. -/
theorem souleK0_eq_rank_smul_regular (R : Type u) [Ring R] [NoZeroDivisors R]
    [IsPrincipalIdealRing R] [StrongRankCondition R]
    (x : TauCeti.ExactK0.{u} (TauCeti.finiteProjectiveModulesExactStructure R)) :
    x = souleK0RankHom R x •
      TauCeti.ExactK0.of.{u, u, u + 1} (TauCeti.finiteProjectiveModulesRegular R) := by
  induction x using TauCeti.ExactK0.induction_on with
  | zero => simp
  | of P =>
    have hfree : Module.Free R P.obj :=
      Module.Free.of_injective_of_projective_of_isPrincipalIdealRing
        (LinearMap.id : P.obj →ₗ[R] P.obj) Function.injective_id
    let b := Module.Free.chooseBasis R P.obj
    have hcard : Fintype.card (Module.Free.ChooseBasisIndex R P.obj) = Module.finrank R P.obj :=
      (Module.finrank_eq_card_basis b).symm
    let e : P.obj ≃ₗ[R] (Fin (Module.finrank R P.obj) → R) :=
      b.equivFun.trans (LinearEquiv.piCongrLeft' R (fun _ ↦ R) (Fintype.equivFinOfCardEq hcard))
    let eObj : P ≅ freeFinObj R (Module.finrank R P.obj) :=
      (TauCeti.finiteProjectiveModules R).isoMk e.toModuleIso
    rw [souleK0RankHom_of, TauCeti.ExactK0.of_congr.{u, u, u + 1} eObj, exactK0_freeFinObj]
  | add a b ha hb =>
    conv_lhs => rw [ha, hb]
    rw [map_add, add_smul]
  | neg a ha =>
    conv_lhs => rw [ha]
    rw [map_neg, neg_smul]

/-- Canonical Grothendieck-group rank isomorphism $K_0(R) \simeq_+ \mathbb{Z}$ for an integral
principal ideal ring $R$ with strong rank condition. -/
noncomputable def souleK0FinrankEquiv (R : Type u) [Ring R] [NoZeroDivisors R]
    [IsPrincipalIdealRing R] [StrongRankCondition R] :
    TauCeti.ExactK0.{u} (TauCeti.finiteProjectiveModulesExactStructure R) ≃+ ℤ where
  toFun := souleK0RankHom R
  invFun k := k • TauCeti.ExactK0.of.{u, u, u + 1} (TauCeti.finiteProjectiveModulesRegular R)
  left_inv x := (souleK0_eq_rank_smul_regular R x).symm
  right_inv k := by rw [map_zsmul, souleK0RankHom_regular, smul_eq_mul, mul_one]
  map_add' := map_add (souleK0RankHom R)

private theorem modMTateTwist_degreeZeroClass_zero (F : Type*) [Field F] (m : ℕ) :
    TauCeti.ContinuousCohomology.degreeZeroClass (modMTateTwistRep F m 0) 0
        (fun g ↦ modMTateTwist_zero_smul F m g 0) = 0 := by
  have hz : Function.Injective
      (_root_.ContinuousCohomology.zeroIso (modMTateTwistRep F m 0)).hom :=
    (ConcreteCategory.bijective_of_isIso
      (_root_.ContinuousCohomology.zeroIso (modMTateTwistRep F m 0)).hom).1
  apply hz
  apply Subtype.ext
  exact (TauCeti.ContinuousCohomology.coe_zeroIso_hom_degreeZeroClass
      (X := modMTateTwistRep F m 0) 0 (fun g ↦ modMTateTwist_zero_smul F m g 0)).trans
    (congrArg Subtype.val (_root_.ContinuousCohomology.zeroIso
      (modMTateTwistRep F m 0)).hom.hom.toLinearMap.map_zero).symm

private theorem modMTateTwist_degreeZeroClass_add (F : Type*) [Field F] (m : ℕ)
    (a b : ModMTateTwist F m 0) :
    TauCeti.ContinuousCohomology.degreeZeroClass (modMTateTwistRep F m 0) (a + b)
        (fun g ↦ modMTateTwist_zero_smul F m g _) =
      TauCeti.ContinuousCohomology.degreeZeroClass (modMTateTwistRep F m 0) a
          (fun g ↦ modMTateTwist_zero_smul F m g _) +
        TauCeti.ContinuousCohomology.degreeZeroClass (modMTateTwistRep F m 0) b
          (fun g ↦ modMTateTwist_zero_smul F m g _) := by
  have hz : Function.Injective
      (_root_.ContinuousCohomology.zeroIso (modMTateTwistRep F m 0)).hom :=
    (ConcreteCategory.bijective_of_isIso
      (_root_.ContinuousCohomology.zeroIso (modMTateTwistRep F m 0)).hom).1
  apply hz
  apply Subtype.ext
  have h0 := TauCeti.ContinuousCohomology.coe_zeroIso_hom_degreeZeroClass
    (X := modMTateTwistRep F m 0) (a + b) (fun g ↦ modMTateTwist_zero_smul F m g _)
  have h1 := TauCeti.ContinuousCohomology.coe_zeroIso_hom_degreeZeroClass
    (X := modMTateTwistRep F m 0) a (fun g ↦ modMTateTwist_zero_smul F m g _)
  have h2 := TauCeti.ContinuousCohomology.coe_zeroIso_hom_degreeZeroClass
    (X := modMTateTwistRep F m 0) b (fun g ↦ modMTateTwist_zero_smul F m g _)
  have hadd := congrArg Subtype.val ((_root_.ContinuousCohomology.zeroIso
    (modMTateTwistRep F m 0)).hom.hom.toLinearMap.map_add
    (TauCeti.ContinuousCohomology.degreeZeroClass (modMTateTwistRep F m 0) a
      (fun g ↦ modMTateTwist_zero_smul F m g _))
    (TauCeti.ContinuousCohomology.degreeZeroClass (modMTateTwistRep F m 0) b
      (fun g ↦ modMTateTwist_zero_smul F m g _)))
  exact h0.trans (Eq.symm (hadd.trans (congrArg₂ (· + ·) h1 h2)))

/-- Reduction modulo $m$ of the $K_0$ rank homomorphism as a Galois-invariant degree-$0$ class
in $H_{\mathrm{cont}}^0(G_F, \mu_m^{\otimes 0})$. -/
noncomputable def souleK0RankClass (F : Type*) [Field F] (R : Type u) [Ring R]
    [NoZeroDivisors R] [IsPrincipalIdealRing R] [StrongRankCondition R] (m : ℕ) :
    TauCeti.ExactK0.{u} (TauCeti.finiteProjectiveModulesExactStructure R) →+
      continuousCohomology 0 (modMTateTwistRep F m 0) :=
  let toH0 : ZMod m →+ continuousCohomology 0 (modMTateTwistRep F m 0) :=
    { toFun r :=
        TauCeti.ContinuousCohomology.degreeZeroClass (modMTateTwistRep F m 0)
          ((modMTateTwistZeroAddEquiv F m).symm r) (fun g ↦ modMTateTwist_zero_smul F m g _)
      map_zero' := by
        simp only [map_zero]
        exact modMTateTwist_degreeZeroClass_zero F m
      map_add' x y := by
        simp only [map_add]
        exact modMTateTwist_degreeZeroClass_add F m _ _ }
  toH0.comp ((Int.castAddHom (ZMod m)).comp (souleK0RankHom R))

/-- Evaluation of `souleK0RankClass` on a projective module class `[P] ∈ K₀(R)`. -/
@[simp, grind =] theorem souleK0RankClass_of (F : Type*) [Field F] (R : Type u) [Ring R]
    [NoZeroDivisors R] [IsPrincipalIdealRing R] [StrongRankCondition R] (m : ℕ)
    (P : (TauCeti.finiteProjectiveModules R).FullSubcategory) :
    souleK0RankClass F R m (TauCeti.ExactK0.of P) =
      TauCeti.ContinuousCohomology.degreeZeroClass (modMTateTwistRep F m 0)
        ((modMTateTwistZeroAddEquiv F m).symm (Module.finrank R P.obj : ZMod m))
        (fun g ↦ modMTateTwist_zero_smul F m g _) := by
  change TauCeti.ContinuousCohomology.degreeZeroClass (modMTateTwistRep F m 0)
      ((modMTateTwistZeroAddEquiv F m).symm
        ((souleK0RankHom R (TauCeti.ExactK0.of P) : ℤ) : ZMod m))
      (fun g ↦ modMTateTwist_zero_smul F m g _) = _
  rw [souleK0RankHom_of, Int.cast_natCast]

/-- Evaluation of `souleK0RankClass` on the rank-$1$ free module class `[R] ∈ K₀(R)`. -/
@[grind =] theorem souleK0RankClass_regular (F : Type*) [Field F] (R : Type u) [Ring R]
    [NoZeroDivisors R] [IsPrincipalIdealRing R] [StrongRankCondition R] (m : ℕ) :
    souleK0RankClass F R m (TauCeti.ExactK0.of (TauCeti.finiteProjectiveModulesRegular R)) =
      TauCeti.ContinuousCohomology.degreeZeroClass (modMTateTwistRep F m 0)
        ((modMTateTwistZeroAddEquiv F m).symm (1 : ZMod m))
        (fun g ↦ modMTateTwist_zero_smul F m g _) := by
  rw [souleK0RankClass_of, TauCeti.finiteProjectiveModulesRegular_obj,
    ModuleCat.finrank_of_self, Nat.cast_one]

end DegreeZeroK0

/-! ### 2. Stabilized Soulé Chern Maps on $K_1(F)$ and $K_2^{\mathrm{M}}(F)$ -/

section StableK1AndMilnorK2

variable (F : Type u) [Field F]

/-- Stabilized **Soulé first Chern class** $c_1^{\mathrm{ét}} : K_1(F) \to_*
\mathrm{Multiplicative}(H_{\mathrm{cont}}^1(G_F, \mu_m^{\otimes 1}))$, obtained by lifting
`glFirstChern F m n hm` across `TauCeti.AlgebraicK1.lift` using stabilization invariance. -/
noncomputable def souleK1ChernClass (m : ℕ) (hm : IsUnit (m : F)) :
    TauCeti.AlgebraicK1 F →* Multiplicative (continuousCohomology 1 (modMTateTwistRep F m 1)) :=
  TauCeti.AlgebraicK1.lift (fun n ↦ glFirstChern F m n hm)
    (fun _ _ h A ↦ glFirstChern_stabilizeGL F hm h A)

/-- Additive-codomain view of `souleK1ChernClass`. -/
noncomputable def souleK1ChernAddHom (m : ℕ) (hm : IsUnit (m : F)) :
    Additive (TauCeti.AlgebraicK1 F) →+ continuousCohomology 1 (modMTateTwistRep F m 1) :=
  MonoidHom.toAdditive (souleK1ChernClass F m hm)

@[simp, grind =] theorem souleK1ChernAddHom_apply (m : ℕ) (hm : IsUnit (m : F))
    (x : Additive (TauCeti.AlgebraicK1 F)) :
    souleK1ChernAddHom F m hm x =
      Multiplicative.toAdd (souleK1ChernClass F m hm (Additive.toMul x)) := by rfl

@[simp, grind =] theorem souleK1ChernClass_mk (m n : ℕ) (hm : IsUnit (m : F))
    (A : GL (Fin n) F) :
    souleK1ChernClass F m hm (TauCeti.AlgebraicK1.mk F n A) = glFirstChern F m n hm A :=
  TauCeti.AlgebraicK1.lift_mk (fun k ↦ glFirstChern F m k hm)
    (fun _ _ h u ↦ glFirstChern_stabilizeGL F hm h u) n A

@[simp, grind =] theorem souleK1ChernClass_ofUnits (m : ℕ) (hm : IsUnit (m : F)) (u : Fˣ) :
    souleK1ChernClass F m hm (TauCeti.AlgebraicK1.ofUnits F u) = kummerFirstChern F m hm u := by
  rw [TauCeti.AlgebraicK1.ofUnits_apply, souleK1ChernClass_mk, glFirstChern_scalar]

/-- Factorization of `souleK1ChernClass` through `AlgebraicK1.det` and `kummerFirstChern`. -/
theorem souleK1DetEquiv (m : ℕ) (hm : IsUnit (m : F)) (x : TauCeti.AlgebraicK1 F) :
    souleK1ChernClass F m hm x = kummerFirstChern F m hm (TauCeti.AlgebraicK1.det F x) := by
  obtain ⟨n, A, rfl⟩ := TauCeti.AlgebraicK1.exists_mk x
  rw [souleK1ChernClass_mk, glFirstChern_def, TauCeti.AlgebraicK1.det_mk]

/-- `souleK1ChernClass` is multiplicative on block-diagonal matrices `blockDiagGL`. -/
theorem souleK1ChernClass_blockDiag (m r s : ℕ) (hm : IsUnit (m : F))
    (A : GL (Fin r) F) (B : GL (Fin s) F) :
    souleK1ChernClass F m hm (TauCeti.AlgebraicK1.mk F (r + s) (blockDiagGL A B)) =
      souleK1ChernClass F m hm (TauCeti.AlgebraicK1.mk F r A) *
        souleK1ChernClass F m hm (TauCeti.AlgebraicK1.mk F s B) := by
  rw [mk_blockDiagGL, map_mul]

/-- `souleK1ChernClass` on a permutation matrix `TauCeti.permutationGL` equals the Kummer first
Chern class of its sign. -/
theorem souleK1ChernClass_perm (m n : ℕ) (hm : IsUnit (m : F)) (σ : Equiv.Perm (Fin n)) :
    souleK1ChernClass F m hm
        (TauCeti.AlgebraicK1.mk F n (TauCeti.permutationGL (k := F) (ι := Fin n) σ)) =
      kummerFirstChern F m hm (Units.map (Int.castRingHom F).toMonoidHom (Equiv.Perm.sign σ)) := by
  rw [souleK1ChernClass_mk, glFirstChern_def, det_permMatrixGL]

/-- For every field $F$, $\mathrm{SK}_1(F) = \bot$ because $\ker(\det) = E_n(F)$. -/
theorem souleK1_specialAlgebraicK1_eq_bot : TauCeti.specialAlgebraicK1 F = ⊥ :=
  TauCeti.specialAlgebraicK1_eq_bot_of_ker_det_le fun _ ↦
    (TauCeti.elementarySubgroup_eq_ker_det_of_field).ge

/-- For every field $F$, the determinant homomorphism `TauCeti.AlgebraicK1.det F` is injective. -/
theorem souleK1_det_injective : Function.Injective (TauCeti.AlgebraicK1.det F) := by
  intro x y hxy
  apply (TauCeti.AlgebraicK1.equivUnitsProdSpecial F).injective
  refine Prod.ext ?_ (Subtype.ext ?_)
  · simpa [TauCeti.AlgebraicK1.equivUnitsProdSpecial_apply_fst] using hxy
  · have hbot : TauCeti.specialAlgebraicK1 F = ⊥ := souleK1_specialAlgebraicK1_eq_bot F
    have hx : ((TauCeti.AlgebraicK1.equivUnitsProdSpecial F x).2 : TauCeti.AlgebraicK1 F) = 1 :=
      Subgroup.mem_bot.mp (hbot ▸ (TauCeti.AlgebraicK1.equivUnitsProdSpecial F x).2.2)
    have hy : ((TauCeti.AlgebraicK1.equivUnitsProdSpecial F y).2 : TauCeti.AlgebraicK1 F) = 1 :=
      Subgroup.mem_bot.mp (hbot ▸ (TauCeti.AlgebraicK1.equivUnitsProdSpecial F y).2.2)
    exact hx.trans hy.symm

/-- Canonical **Dieudonné-determinant isomorphism** $K_1(F) \simeq_* F^\times$ for any field
$F$, proved via `TauCeti.elementarySubgroup_eq_ker_det_of_field`. -/
noncomputable def souleK1FieldDetEquiv : TauCeti.AlgebraicK1 F ≃* Fˣ :=
  MulEquiv.ofBijective (TauCeti.AlgebraicK1.det F)
    ⟨souleK1_det_injective F, TauCeti.AlgebraicK1.det_surjective⟩

@[simp, grind =] theorem souleK1FieldDetEquiv_apply (x : TauCeti.AlgebraicK1 F) :
    souleK1FieldDetEquiv F x = TauCeti.AlgebraicK1.det F x := by rfl

@[simp, grind =] theorem souleK1FieldDetEquiv_symm_apply (u : Fˣ) :
    (souleK1FieldDetEquiv F).symm u = TauCeti.AlgebraicK1.ofUnits F u :=
  (souleK1FieldDetEquiv F).injective (by
    rw [MulEquiv.apply_symm_apply, souleK1FieldDetEquiv_apply, TauCeti.AlgebraicK1.det_ofUnits])

/-- Surjectivity of `souleK1ChernClass` onto $H_{\mathrm{cont}}^1(G_F, \mu_m^{\otimes 1})$. -/
theorem souleK1ChernClass_surjective (m : ℕ) (hm : IsUnit (m : F)) :
    Function.Surjective (souleK1ChernClass F m hm) := fun c ↦ by
  obtain ⟨u, hu⟩ := kummerFirstChern_surjective F m hm c
  exact ⟨TauCeti.AlgebraicK1.ofUnits F u, (souleK1ChernClass_ofUnits F m hm u).trans hu⟩

/-- Exact determinant-power kernel criterion for `souleK1ChernClass`:
$c_1^{\mathrm{ét}}(x) = 1$ iff $\det(x) \in (F^\times)^m$. -/
theorem souleK1ChernClass_eq_one_iff_det_pow (m : ℕ) (hm : IsUnit (m : F))
    (x : TauCeti.AlgebraicK1 F) :
    souleK1ChernClass F m hm x = 1 ↔ ∃ v : Fˣ, v ^ m = TauCeti.AlgebraicK1.det F x := by
  rw [souleK1DetEquiv, kummerFirstChern_eq_one_iff]

/-- Exact $m$-th power kernel criterion for `souleK1ChernClass`:
$c_1^{\mathrm{ét}}(x) = 1$ iff $x \in K_1(F)^m$. -/
theorem souleK1ChernClass_eq_one_iff (m : ℕ) (hm : IsUnit (m : F))
    (x : TauCeti.AlgebraicK1 F) :
    souleK1ChernClass F m hm x = 1 ↔ ∃ y : TauCeti.AlgebraicK1 F, y ^ m = x := by
  rw [souleK1ChernClass_eq_one_iff_det_pow]
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨TauCeti.AlgebraicK1.ofUnits F v, souleK1_det_injective F ?_⟩
    rw [map_pow, TauCeti.AlgebraicK1.det_ofUnits, hv]
  · rintro ⟨y, rfl⟩
    exact ⟨TauCeti.AlgebraicK1.det F y, (map_pow _ _ _).symm⟩

/-- **Exact mod-$m$ Soulé $K_1$ Chern isomorphism**:
$K_1(F) / K_1(F)^m \simeq_* \mathrm{Multiplicative}(H_{\mathrm{cont}}^1(G_F,
  \mu_m^{\otimes 1}))$. -/
noncomputable def souleK1ChernEquiv (m : ℕ) (hm : IsUnit (m : F)) :
    TauCeti.powerClassQuotient (TauCeti.AlgebraicK1 F) m ≃*
      Multiplicative (continuousCohomology 1 (modMTateTwistRep F m 1)) :=
  let detQ :
      TauCeti.powerClassQuotient (TauCeti.AlgebraicK1 F) m ≃* TauCeti.powerClassQuotient Fˣ m :=
    { toFun := TauCeti.powerClassMap m (TauCeti.AlgebraicK1.det F)
      invFun := TauCeti.powerClassMap m (TauCeti.AlgebraicK1.ofUnits F)
      map_mul' := map_mul (TauCeti.powerClassMap m (TauCeti.AlgebraicK1.det F))
      left_inv q := by
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
        rw [TauCeti.powerClassMap_mk, TauCeti.powerClassMap_mk]
        congr 1
        exact (souleK1FieldDetEquiv F).injective (TauCeti.AlgebraicK1.det_ofUnits _)
      right_inv q := by
        obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
        rw [TauCeti.powerClassMap_mk, TauCeti.powerClassMap_mk, TauCeti.AlgebraicK1.det_ofUnits] }
  detQ.trans (kummerFirstChernEquiv F m hm)

/-- Evaluation of `souleK1ChernEquiv` on a power-class coset `[x]` equals `souleK1ChernClass x`.
-/
@[simp, grind =] theorem souleK1ChernEquiv_mk (m : ℕ) (hm : IsUnit (m : F))
    (x : TauCeti.AlgebraicK1 F) :
    souleK1ChernEquiv F m hm (QuotientGroup.mk x) = souleK1ChernClass F m hm x := by
  change kummerFirstChernEquiv F m hm
      (TauCeti.powerClassMap m (TauCeti.AlgebraicK1.det F) (QuotientGroup.mk x)) =
    souleK1ChernClass F m hm x
  rw [TauCeti.powerClassMap_mk, kummerFirstChernEquiv_mk, souleK1DetEquiv]

/-- Bilinear cup pairing $K_1(F) \to_+ K_1(F) \to_+ H_{\mathrm{cont}}^2(G_F, \mu_m^{\otimes 2})$.
-/
noncomputable def souleK1CupPairing (m : ℕ) (hm : IsUnit (m : F)) :
    Additive (TauCeti.AlgebraicK1 F) →+ Additive (TauCeti.AlgebraicK1 F) →+
      continuousCohomology 2 (modMTateTwistRep F m 2) where
  toFun x :=
    ((modMTateTwistMulPairing F m 1 1).cup 1 1
      (souleK1ChernAddHom F m hm x)).toAddMonoidHom.comp (souleK1ChernAddHom F m hm)
  map_zero' := AddMonoidHom.ext fun y ↦ by
    change (modMTateTwistMulPairing F m 1 1).cup 1 1 (souleK1ChernAddHom F m hm 0)
      (souleK1ChernAddHom F m hm y) = 0
    rw [map_zero, map_zero, LinearMap.zero_apply]
  map_add' x₁ x₂ := AddMonoidHom.ext fun y ↦ by
    change (modMTateTwistMulPairing F m 1 1).cup 1 1 (souleK1ChernAddHom F m hm (x₁ + x₂)) _ =
      (modMTateTwistMulPairing F m 1 1).cup 1 1 (souleK1ChernAddHom F m hm x₁) _ +
        (modMTateTwistMulPairing F m 1 1).cup 1 1 (souleK1ChernAddHom F m hm x₂) _
    rw [map_add, map_add, LinearMap.add_apply]

@[simp, grind =] theorem souleK1CupPairing_apply (m : ℕ) (hm : IsUnit (m : F))
    (x y : Additive (TauCeti.AlgebraicK1 F)) :
    souleK1CupPairing F m hm x y =
      (modMTateTwistMulPairing F m 1 1).cup 1 1
        (Multiplicative.toAdd (souleK1ChernClass F m hm (Additive.toMul x)))
        (Multiplicative.toAdd (souleK1ChernClass F m hm (Additive.toMul y))) := by rfl

private noncomputable def kummerUnitCupBiadd (m : ℕ) (hm : IsUnit (m : F)) :
    Additive Fˣ →+ Additive Fˣ →+ continuousCohomology 2 (modMTateTwistRep F m 2) where
  toFun u :=
    ((modMTateTwistMulPairing F m 1 1).cup 1 1
      (Multiplicative.toAdd (kummerFirstChern F m hm (Additive.toMul u)))).toAddMonoidHom.comp
        (MonoidHom.toAdditive (kummerFirstChern F m hm))
  map_zero' := AddMonoidHom.ext fun v ↦ by
    change (modMTateTwistMulPairing F m 1 1).cup 1 1
      (Multiplicative.toAdd (kummerFirstChern F m hm 1)) _ = 0
    rw [map_one, toAdd_one, map_zero, LinearMap.zero_apply]
  map_add' u₁ u₂ := AddMonoidHom.ext fun v ↦ by
    change (modMTateTwistMulPairing F m 1 1).cup 1 1
      (Multiplicative.toAdd (kummerFirstChern F m hm (Additive.toMul (u₁ + u₂)))) _ =
      (modMTateTwistMulPairing F m 1 1).cup 1 1
        (Multiplicative.toAdd (kummerFirstChern F m hm (Additive.toMul u₁))) _ +
        (modMTateTwistMulPairing F m 1 1).cup 1 1
          (Multiplicative.toAdd (kummerFirstChern F m hm (Additive.toMul u₂))) _
    rw [toMul_add, kummerFirstChern_mul, map_add, LinearMap.add_apply]

private theorem kummerUnitCupBiadd_apply (m : ℕ) (hm : IsUnit (m : F)) (u v : Fˣ) :
    kummerUnitCupBiadd F m hm (Additive.ofMul u) (Additive.ofMul v) =
      (modMTateTwistMulPairing F m 1 1).cup 1 1
        (Multiplicative.toAdd (kummerFirstChern F m hm u))
        (Multiplicative.toAdd (kummerFirstChern F m hm v)) := by rfl

private theorem kummerUnitCupBiadd_steinberg (m : ℕ) (hm : IsUnit (m : F))
    (u v : Fˣ) (huv : (u : F) + (v : F) = 1) :
    kummerUnitCupBiadd F m hm (Additive.ofMul u) (Additive.ofMul v) = 0 := by
  rw [kummerUnitCupBiadd_apply]
  exact kummerFirstChern_cup_steinberg_zero F m hm huv

/-- Stabilized **Soulé second Chern class on Milnor $K_2$**: $c_{2, 2}^{\mathrm{ét}} :
K_2^{\mathrm{M}}(F) \to_+ H_{\mathrm{cont}}^2(G_F, \mu_m^{\otimes 2})$, built via
`MilnorKTheory.liftDegreeTwo` and Tate's Steinberg vanishing
`kummerFirstChern_cup_steinberg_zero`. -/
noncomputable def souleMilnorK2ChernClass (m : ℕ) (hm : IsUnit (m : F)) :
    MilnorKTheory.MilnorKGroup F 2 →+ continuousCohomology 2 (modMTateTwistRep F m 2) :=
  MilnorKTheory.liftDegreeTwo (kummerUnitCupBiadd F m hm) (kummerUnitCupBiadd_steinberg F m hm)

@[simp, grind =] theorem souleMilnorK2ChernClass_symbol₂ (m : ℕ) (hm : IsUnit (m : F))
    (u v : Fˣ) :
    souleMilnorK2ChernClass F m hm (MilnorKTheory.symbol₂ u v) =
      (modMTateTwistMulPairing F m 1 1).cup 1 1
        (Multiplicative.toAdd (kummerFirstChern F m hm u))
        (Multiplicative.toAdd (kummerFirstChern F m hm v)) :=
  (MilnorKTheory.liftDegreeTwo_symbol₂
    (kummerUnitCupBiadd F m hm) (kummerUnitCupBiadd_steinberg F m hm) u v).trans
    (kummerUnitCupBiadd_apply F m hm u v)

/-- Compatibility between `souleK1CupPairing` on `ofUnits` and `souleMilnorK2ChernClass` on
`symbol₂`. -/
theorem souleK1CupPairing_ofUnits (m : ℕ) (hm : IsUnit (m : F)) (u v : Fˣ) :
    souleK1CupPairing F m hm (Additive.ofMul (TauCeti.AlgebraicK1.ofUnits F u))
        (Additive.ofMul (TauCeti.AlgebraicK1.ofUnits F v)) =
      souleMilnorK2ChernClass F m hm (MilnorKTheory.symbol₂ u v) := by
  change (modMTateTwistMulPairing F m 1 1).cup 1 1
      (Multiplicative.toAdd (souleK1ChernClass F m hm (TauCeti.AlgebraicK1.ofUnits F u)))
      (Multiplicative.toAdd (souleK1ChernClass F m hm (TauCeti.AlgebraicK1.ofUnits F v))) =
    souleMilnorK2ChernClass F m hm (MilnorKTheory.symbol₂ u v)
  rw [souleK1ChernClass_ofUnits, souleK1ChernClass_ofUnits, souleMilnorK2ChernClass_symbol₂]

private theorem glPadicFirstChern_stabilizeGL_raw (p : ℕ) [NeZero p] (hp : IsUnit (p : F))
    (r s : ℕ) (hrs : r ≤ s) (A : GL (Fin r) F) :
    glPadicFirstChern F p s hp (TauCeti.stabilizeGL F hrs A) = glPadicFirstChern F p r hp A :=
  glPadicFirstChern_stabilizeGL_eq F hp hrs A

/-- Compatible **$p$-adic Soulé first Chern class** $c_{1, p}^{\mathrm{ét}} : K_1(F) \to_*
\mathrm{Multiplicative}(H_{\mathrm{cont}}^1(G_F, \mathbb{Z}_p(1)))$. -/
noncomputable def soulePadicK1ChernClass (p : ℕ) [NeZero p] (hp : IsUnit (p : F)) :
    TauCeti.AlgebraicK1 F →* Multiplicative (PadicTateCohomologyClass F p 1 1) :=
  TauCeti.AlgebraicK1.lift (fun n ↦ glPadicFirstChern F p n hp)
    (glPadicFirstChern_stabilizeGL_raw F p hp)

/-- Projecting `soulePadicK1ChernClass` to level $r$ recovers `souleK1ChernClass` at $p^r$. -/
@[simp, grind =] theorem soulePadicK1ChernClass_proj (p : ℕ) [NeZero p] (hp : IsUnit (p : F))
    (x : TauCeti.AlgebraicK1 F) (r : ℕ) :
    (Multiplicative.toAdd (soulePadicK1ChernClass F p hp x)).proj r =
      Multiplicative.toAdd (souleK1ChernClass F (p ^ r) (by simpa using hp.pow r) x) := by
  obtain ⟨n, A, rfl⟩ := TauCeti.AlgebraicK1.exists_mk x
  change (Multiplicative.toAdd
      (TauCeti.AlgebraicK1.lift (fun k ↦ glPadicFirstChern F p k hp)
        (glPadicFirstChern_stabilizeGL_raw F p hp) (TauCeti.AlgebraicK1.mk F n A))).proj r = _
  rw [TauCeti.AlgebraicK1.lift_mk, souleK1ChernClass_mk, glPadicFirstChern_proj]

/-- Factorization of `soulePadicK1ChernClass` through the $K_1$-determinant and
`kummerPadicFirstChern`. -/
theorem soulePadicK1DetEquiv (p : ℕ) [NeZero p] (hp : IsUnit (p : F))
    (x : TauCeti.AlgebraicK1 F) :
    soulePadicK1ChernClass F p hp x =
      kummerPadicFirstChern F p hp (TauCeti.AlgebraicK1.det F x) := by
  obtain ⟨n, A, rfl⟩ := TauCeti.AlgebraicK1.exists_mk x
  change TauCeti.AlgebraicK1.lift (fun k ↦ glPadicFirstChern F p k hp)
      (glPadicFirstChern_stabilizeGL_raw F p hp) (TauCeti.AlgebraicK1.mk F n A) = _
  rw [TauCeti.AlgebraicK1.lift_mk, glPadicFirstChern_def, TauCeti.AlgebraicK1.det_mk]

private noncomputable def kummerPadicCupBiadd (p : ℕ) [NeZero p] (hp : IsUnit (p : F)) :
    Additive Fˣ →+ Additive Fˣ →+ PadicTateCohomologyClass F p 2 2 where
  toFun u :=
    (padicTateCohomologyCup F 1 1 1 1
      (Multiplicative.toAdd (kummerPadicFirstChern F p hp (Additive.toMul u)))).comp
        (MonoidHom.toAdditive (kummerPadicFirstChern F p hp))
  map_zero' := AddMonoidHom.ext fun v ↦ by
    change padicTateCohomologyCup F 1 1 1 1
      (Multiplicative.toAdd (kummerPadicFirstChern F p hp 1)) _ = 0
    rw [map_one, toAdd_one, map_zero, AddMonoidHom.zero_apply]
  map_add' u₁ u₂ := AddMonoidHom.ext fun v ↦ by
    change padicTateCohomologyCup F 1 1 1 1
      (Multiplicative.toAdd (kummerPadicFirstChern F p hp (Additive.toMul (u₁ + u₂)))) _ =
      padicTateCohomologyCup F 1 1 1 1
        (Multiplicative.toAdd (kummerPadicFirstChern F p hp (Additive.toMul u₁))) _ +
        padicTateCohomologyCup F 1 1 1 1
          (Multiplicative.toAdd (kummerPadicFirstChern F p hp (Additive.toMul u₂))) _
    rw [toMul_add, map_mul, toAdd_mul, map_add, AddMonoidHom.add_apply]

private theorem kummerPadicCupBiadd_apply (p : ℕ) [NeZero p] (hp : IsUnit (p : F)) (u v : Fˣ) :
    kummerPadicCupBiadd F p hp (Additive.ofMul u) (Additive.ofMul v) =
      padicTateCohomologyCup F 1 1 1 1
        (Multiplicative.toAdd (kummerPadicFirstChern F p hp u))
        (Multiplicative.toAdd (kummerPadicFirstChern F p hp v)) := by rfl

private theorem kummerPadicCupBiadd_steinberg (p : ℕ) [NeZero p] (hp : IsUnit (p : F))
    (u v : Fˣ) (huv : (u : F) + (v : F) = 1) :
    kummerPadicCupBiadd F p hp (Additive.ofMul u) (Additive.ofMul v) = 0 := by
  ext r
  rw [kummerPadicCupBiadd_apply, padicTateCohomologyCup_proj, kummerPadicFirstChern_proj,
    kummerPadicFirstChern_proj, PadicTateCohomologyClass.proj_zero]
  exact kummerFirstChern_cup_steinberg_zero F (p ^ r) (by simpa using hp.pow r) huv

/-- Compatible **$p$-adic Soulé second Chern class on Milnor $K_2$**:
$K_2^{\mathrm{M}}(F) \to_+ H_{\mathrm{cont}}^2(G_F, \mathbb{Z}_p(2))$. -/
noncomputable def soulePadicMilnorK2ChernClass (p : ℕ) [NeZero p] (hp : IsUnit (p : F)) :
    MilnorKTheory.MilnorKGroup F 2 →+ PadicTateCohomologyClass F p 2 2 :=
  MilnorKTheory.liftDegreeTwo (kummerPadicCupBiadd F p hp)
    (kummerPadicCupBiadd_steinberg F p hp)

/-- Evaluation of `soulePadicMilnorK2ChernClass` on a Steinberg symbol `{u, v}` equals the
$p$-adic Kummer cup product. -/
@[simp, grind =] theorem soulePadicMilnorK2ChernClass_symbol₂ (p : ℕ) [NeZero p]
    (hp : IsUnit (p : F)) (u v : Fˣ) :
    soulePadicMilnorK2ChernClass F p hp (MilnorKTheory.symbol₂ u v) =
      padicTateCohomologyCup F 1 1 1 1
        (Multiplicative.toAdd (kummerPadicFirstChern F p hp u))
        (Multiplicative.toAdd (kummerPadicFirstChern F p hp v)) :=
  (MilnorKTheory.liftDegreeTwo_symbol₂
    (kummerPadicCupBiadd F p hp) (kummerPadicCupBiadd_steinberg F p hp) u v).trans
    (kummerPadicCupBiadd_apply F p hp u v)

/-- Projecting `soulePadicMilnorK2ChernClass` to level $r$ recovers `souleMilnorK2ChernClass` at
$p^r$. -/
@[simp, grind =] theorem soulePadicMilnorK2ChernClass_proj (p : ℕ) [NeZero p]
    (hp : IsUnit (p : F)) (x : MilnorKTheory.MilnorKGroup F 2) (r : ℕ) :
    (soulePadicMilnorK2ChernClass F p hp x).proj r =
      souleMilnorK2ChernClass F (p ^ r) (by simpa using hp.pow r) x := by
  let L : MilnorKTheory.MilnorKGroup F 2 →+
      continuousCohomology 2 (modMTateTwistRep F (p ^ r) 2) :=
    (PadicTateCohomologyClass.projHom p 2 2 r).comp (soulePadicMilnorK2ChernClass F p hp)
  have heq : L = souleMilnorK2ChernClass F (p ^ r) (by simpa using hp.pow r) := by
    apply MilnorKTheory.hom_ext_symbol₂
    intro u v
    change (soulePadicMilnorK2ChernClass F p hp (MilnorKTheory.symbol₂ u v)).proj r = _
    rw [soulePadicMilnorK2ChernClass_symbol₂, padicTateCohomologyCup_proj,
      kummerPadicFirstChern_proj, kummerPadicFirstChern_proj, souleMilnorK2ChernClass_symbol₂]
  exact DFunLike.congr_fun heq x

/-- **Uniqueness of the $p$-adic Soulé Milnor $K_2$ Chern class** via symbol evaluation: any
additive homomorphism $K_2^{\mathrm{M}}(F) \to_+ H_{\mathrm{cont}}^2(G_F, \mathbb{Z}_p(2))$
agreeing with the $p$-adic Kummer cup product on symbols $\{u, v\}$ equals
`soulePadicMilnorK2ChernClass F p hp`. -/
theorem soulePadicMilnorK2ChernClass_unique (p : ℕ) [NeZero p] (hp : IsUnit (p : F))
    (φ : MilnorKTheory.MilnorKGroup F 2 →+ PadicTateCohomologyClass F p 2 2)
    (hφ : ∀ u v : Fˣ, φ (MilnorKTheory.symbol₂ u v) =
      padicTateCohomologyCup F 1 1 1 1
        (Multiplicative.toAdd (kummerPadicFirstChern F p hp u))
        (Multiplicative.toAdd (kummerPadicFirstChern F p hp v))) :
    φ = soulePadicMilnorK2ChernClass F p hp :=
  MilnorKTheory.hom_ext_symbol₂ fun u v ↦
    (hφ u v).trans (soulePadicMilnorK2ChernClass_symbol₂ F p hp u v).symm

/-- **Inverse-limit uniqueness of `soulePadicMilnorK2ChernClass`**: a homomorphism
$K_2^{\mathrm{M}}(F) \to_+ H_{\mathrm{cont}}^2(G_F, \mathbb{Z}_p(2))$ projecting to
`souleMilnorK2ChernClass` at every level $p^r$ equals `soulePadicMilnorK2ChernClass F p hp`. -/
theorem soulePadicMilnorK2ChernClass_unique_of_proj (p : ℕ) [NeZero p] (hp : IsUnit (p : F))
    (φ : MilnorKTheory.MilnorKGroup F 2 →+ PadicTateCohomologyClass F p 2 2)
    (hφ : ∀ (r : ℕ) (x : MilnorKTheory.MilnorKGroup F 2),
      (φ x).proj r = souleMilnorK2ChernClass F (p ^ r) (by simpa using hp.pow r) x) :
    φ = soulePadicMilnorK2ChernClass F p hp :=
  AddMonoidHom.ext fun x ↦ PadicTateCohomologyClass.ext fun r ↦
    (hφ r x).trans (soulePadicMilnorK2ChernClass_proj F p hp x r).symm

end StableK1AndMilnorK2

/-! ### 3. Factorial Clearing, Bounded-Torsion Serre Classes, and $S$-Unit Kummer Maps -/

section FactorialSerreAndUnramified

/-- Universal integral Newton polynomial clearing $k!$ denominators: $s_k \in \mathbb{Z}[c_1,
\dots, c_n]$. -/
noncomputable def souleFactorialNewtonPoly (n k : ℕ) : MvPolynomial (Fin n) ℤ :=
  TauCeti.newtonMvPolynomial ℤ n k

theorem souleFactorialNewtonPoly_def (n k : ℕ) :
    souleFactorialNewtonPoly n k = TauCeti.newtonMvPolynomial ℤ n k := by rfl

/-- Integral factorial-cleared Chern character $k!\,\mathrm{ch}_k(x) = \sum_i x_i^k$ in any
commutative ring $A$ without denominators. -/
noncomputable def souleFactorialClearedChernChar {A : Type*} [CommRing A]
    {n : ℕ} (x : Fin n → A) (k : ℕ) : A :=
  AlgebraicTopology.chernCharPow x k

theorem souleFactorialClearedChernChar_def {A : Type*} [CommRing A]
    {n : ℕ} (x : Fin n → A) (k : ℕ) :
    souleFactorialClearedChernChar x k = AlgebraicTopology.chernCharPow x k := by rfl

/-- `souleFactorialClearedChernChar` equals the evaluation of `souleFactorialNewtonPoly` on the
Chern classes $c_1(x), \dots, c_n(x)$. -/
theorem souleFactorialClearedChernChar_eq_newton {A : Type*} [CommRing A]
    {n : ℕ} (x : Fin n → A) (k : ℕ) :
    souleFactorialClearedChernChar x k =
      MvPolynomial.aeval (fun j : Fin n ↦ AlgebraicTopology.chernClass x (j.val + 1))
        (MvPolynomial.map (Int.castRingHom A) (souleFactorialNewtonPoly n k)) := by
  change AlgebraicTopology.chernCharPow x k = _
  rw [souleFactorialNewtonPoly, TauCeti.map_newtonMvPolynomial]
  have h1 : (fun j : Fin n ↦ AlgebraicTopology.chernClass x (j.val + 1)) =
      fun j : Fin n ↦ MvPolynomial.aeval x (MvPolynomial.esymm (Fin n) A (j.val + 1)) := by
    ext j; exact AlgebraicTopology.chernClass_eq_aeval_esymm x (j.val + 1)
  rw [h1]
  have hcomp :
      (MvPolynomial.aeval
          (fun j : Fin n ↦ MvPolynomial.aeval x (MvPolynomial.esymm (Fin n) A (j.val + 1))) :
          MvPolynomial (Fin n) A →ₐ[A] A) =
        (MvPolynomial.aeval x : MvPolynomial (Fin n) A →ₐ[A] A).comp
          (MvPolynomial.aeval (R := A)
            (fun j : Fin n ↦ MvPolynomial.esymm (Fin n) A (j.val + 1))) := by
    exact MvPolynomial.algHom_ext fun j ↦ by
      rw [AlgHom.comp_apply,
        MvPolynomial.aeval_X (R := A) (S₁ := MvPolynomial (Fin n) A),
        MvPolynomial.aeval_X (R := A) (S₁ := A)]
  have h2 := congrArg (fun φ : MvPolynomial (Fin n) A →ₐ[A] A ↦
    φ (TauCeti.newtonMvPolynomial A n k)) hcomp
  rw [AlgHom.comp_apply, TauCeti.aeval_esymm_newtonMvPolynomial] at h2
  rw [AlgebraicTopology.chernCharPow_eq_aeval_psum (R₀ := A), ← h2]

/-- Stabilization invariance of `souleFactorialClearedChernChar` under `Fin.snoc c 0`. -/
theorem souleFactorialClearedChernChar_snoc_zero {A : Type*} [CommRing A]
    {n k : ℕ} (hk : k ≠ 0) (c : Fin n → A) :
    MvPolynomial.aeval (Fin.snoc c 0)
        (MvPolynomial.map (Int.castRingHom A) (souleFactorialNewtonPoly (n + 1) k)) =
      MvPolynomial.aeval c
        (MvPolynomial.map (Int.castRingHom A) (souleFactorialNewtonPoly n k)) := by
  simp only [souleFactorialNewtonPoly, TauCeti.map_newtonMvPolynomial]
  exact TauCeti.aeval_snoc_zero_newtonMvPolynomial hk c

open scoped TensorProduct in
/-- Base-change isomorphism for Soulé Serre-$\mathcal{S}_d$ homomorphisms once $(2d)!$ is a unit
in $A$ ($d \ge 1$). -/
noncomputable def souleModSerreBaseChangeEquiv {A : Type*} [CommRing A] {d : ℕ} (hd : 1 ≤ d)
    (hfac : IsUnit (((2 * d).factorial : ℕ) : A)) {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {f : G →+ H} (hf : AddCommGroup.IsModSouleSerreHom d f) :
    A ⊗[ℤ] G ≃ₗ[A] A ⊗[ℤ] H :=
  hf.baseChangeEquivOfTwoMulFactorial hd hfac

open scoped TensorProduct in
@[simp, grind =] theorem souleModSerreBaseChangeEquiv_tmul {A : Type*} [CommRing A] {d : ℕ}
    (hd : 1 ≤ d) (hfac : IsUnit (((2 * d).factorial : ℕ) : A)) {G H : Type*}
    [AddCommGroup G] [AddCommGroup H] {f : G →+ H} (hf : AddCommGroup.IsModSouleSerreHom d f)
    (a : A) (g : G) :
    souleModSerreBaseChangeEquiv hd hfac hf (a ⊗ₜ[ℤ] g) = a ⊗ₜ[ℤ] f g :=
  hf.baseChangeEquivOfTwoMulFactorial_tmul hd hfac a g

/-- Once $(2d)!$ is invertible, both `Nat.toddDenominator m` and `m!` are invertible for all
$m \le d$. -/
theorem isUnit_toddDenominator_and_factorial_of_soule {A : Type*} [CommRing A] {m d : ℕ}
    (hm : m ≤ d) (h2d : IsUnit (((2 * d).factorial : ℕ) : A)) :
    IsUnit ((_root_.Nat.toddDenominator m : ℕ) : A) ∧ IsUnit ((m.factorial : ℕ) : A) :=
  ⟨_root_.Nat.isUnit_toddDenominator_of_le_of_isUnit_two_mul hm h2d,
    _root_.Nat.isUnit_factorial_of_le_of_isUnit_two_mul (hm.trans (by omega)) h2d⟩

/-- Every $S$-unit $u \in S.\mathrm{unit}\,K$ maps via the Kummer homomorphism into
`TauCeti.unramifiedOutsideKummerCohomology` whenever $m$ is invertible outside $S$. -/
theorem souleUnramifiedKummerClass {K : Type*} [Field K] [NumberField K]
    (τ : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K),
      SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (S : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)))
    (m : ℕ) (hmK : IsUnit (m : K))
    (hS : ∀ v ∉ S, (m : NumberField.RingOfIntegers K) ∉ v.asIdeal)
    (u : S.unit K) :
    Multiplicative.toAdd (TauCeti.kummerMap K m hmK (u : Kˣ)) ∈
      TauCeti.unramifiedOutsideKummerCohomology τ S m := by
  rw [TauCeti.kummerMap_mem_unramifiedOutsideKummerCohomology_iff hmK hS,
    ← IsDedekindDomain.selmerGroup.coe_fromSUnit (R := NumberField.RingOfIntegers K) K S m u]
  exact SetLike.coe_mem _

/-- Group homomorphism $S.\mathrm{unit}\,K \to_* \mathrm{Multiplicative}(
\mathrm{unramifiedOutsideKummerCohomology}\,\tau\,S\,m)$. -/
noncomputable def souleUnramifiedSUnitChern {K : Type*} [Field K] [NumberField K]
    (τ : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K),
      SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (S : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)))
    (m : ℕ) (hmK : IsUnit (m : K))
    (hS : ∀ v ∉ S, (m : NumberField.RingOfIntegers K) ∉ v.asIdeal) :
    S.unit K →* Multiplicative (TauCeti.unramifiedOutsideKummerCohomology τ S m) where
  toFun u := Multiplicative.ofAdd ⟨Multiplicative.toAdd (TauCeti.kummerMap K m hmK (u : Kˣ)),
    souleUnramifiedKummerClass τ S m hmK hS u⟩
  map_one' := by apply Multiplicative.toAdd.injective; ext; simp
  map_mul' u v := by apply Multiplicative.toAdd.injective; ext; simp

@[simp, grind =] theorem souleUnramifiedSUnitChern_apply {K : Type*} [Field K] [NumberField K]
    (τ : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K),
      SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (S : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)))
    (m : ℕ) (hmK : IsUnit (m : K))
    (hS : ∀ v ∉ S, (m : NumberField.RingOfIntegers K) ∉ v.asIdeal) (u : S.unit K) :
    Multiplicative.toAdd (souleUnramifiedSUnitChern τ S m hmK hS u) =
      ⟨Multiplicative.toAdd (TauCeti.kummerMap K m hmK (u : Kˣ)),
        souleUnramifiedKummerClass τ S m hmK hS u⟩ := by rfl

/-- For a finite set of places $S$ of a number field $K$, the image subgroup of
`souleUnramifiedSUnitChern` is finite. -/
theorem souleUnramifiedSUnitChern_finite_range {K : Type*} [Field K] [NumberField K]
    (τ : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K),
      SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (S : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)))
    (hSf : S.Finite) (m : ℕ) (hmK : IsUnit (m : K))
    (hS : ∀ v ∉ S, (m : NumberField.RingOfIntegers K) ∉ v.asIdeal) :
    Finite (souleUnramifiedSUnitChern τ S m hmK hS).range := by
  have hfin : Finite (Multiplicative (TauCeti.unramifiedOutsideKummerCohomology τ S m)) :=
    TauCeti.finite_unramifiedOutsideKummerCohomology hSf hmK
  exact @Finite.of_injective _ _ hfin _ Subtype.val_injective

/-- Every element of $K_2^{\mathrm{M}}(R)$ for a discrete valuation ring $R$ has trivial tame
symbol in $(\kappa_R)^\times$. -/
theorem souleMilnorK2_tameHom_map_eq_one {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (x : MilnorKTheory.MilnorKGroup R 2) :
    MilnorKTheory.tameHom R K
        (Multiplicative.ofAdd (MilnorKTheory.MilnorKGroup.map 2 (algebraMap R K) x)) = 1 := by
  let ψ : MilnorKTheory.MilnorKGroup R 2 →+ Additive (IsLocalRing.ResidueField R)ˣ :=
    (MonoidHom.toAdditive (MilnorKTheory.tameHom R K)).comp
      (MilnorKTheory.MilnorKGroup.map 2 (algebraMap R K))
  have hzero : ψ = 0 := by
    apply MilnorKTheory.hom_ext_symbol₂
    intro u w
    change Additive.ofMul (MilnorKTheory.tameHom R K
        (Multiplicative.ofAdd (MilnorKTheory.MilnorKGroup.map 2 (algebraMap R K)
          (MilnorKTheory.symbol₂ u w)))) = 0
    rw [MilnorKTheory.MilnorKGroup.map_symbol₂, MilnorKTheory.tameHom_units_map]
    rfl
  exact Additive.ofMul.injective (DFunLike.congr_fun hzero x)

/-- Residue-field **Soulé tame-residue Chern map**
$K_2^{\mathrm{M}}(K) \xrightarrow{\partial_{\mathrm{tame}}} \kappa_R^\times
\xrightarrow{c_1^{\mathrm{ét}}} H_{\mathrm{cont}}^1(G_{\kappa_R}, \mu_m^{\otimes 1})$
at a discrete valuation ring $R$ with fraction field $K$. -/
noncomputable def souleTameResidueChern {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (m : ℕ) (hm : IsUnit (m : IsLocalRing.ResidueField R)) :
    MilnorKTheory.MilnorKGroup K 2 →+
      continuousCohomology 1 (modMTateTwistRep (IsLocalRing.ResidueField R) m 1) :=
  (MonoidHom.toAdditive (kummerFirstChern (IsLocalRing.ResidueField R) m hm)).comp
    (MonoidHom.toAdditive (MilnorKTheory.tameHom R K))

@[simp, grind =] theorem souleTameResidueChern_apply {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (m : ℕ) (hm : IsUnit (m : IsLocalRing.ResidueField R))
    (x : MilnorKTheory.MilnorKGroup K 2) :
    souleTameResidueChern (R := R) (K := K) m hm x =
      Multiplicative.toAdd (kummerFirstChern (IsLocalRing.ResidueField R) m hm
        (MilnorKTheory.tameHom R K (Multiplicative.ofAdd x))) := by rfl

/-- DVR residue vanishing: `souleTameResidueChern` vanishes on the image of $K_2^{\mathrm{M}}(R)$ in
$K_2^{\mathrm{M}}(K)$. -/
theorem souleTameResidueChern_map_eq_zero {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (m : ℕ) (hm : IsUnit (m : IsLocalRing.ResidueField R))
    (x : MilnorKTheory.MilnorKGroup R 2) :
    souleTameResidueChern (R := R) (K := K) m hm
      (MilnorKTheory.MilnorKGroup.map 2 (algebraMap R K) x) = 0 := by
  rw [souleTameResidueChern_apply, souleMilnorK2_tameHom_map_eq_one, map_one, toAdd_one]

/-- DVR residue compatibility on `{u, ϖ}`: `souleTameResidueChern` recovers the residue-field
Soulé $K_1$ first Chern class of the reduced unit `ū ∈ κ_Rˣ`. -/
theorem souleTameResidueChern_unit_irreducible {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (m : ℕ) (hm : IsUnit (m : IsLocalRing.ResidueField R)) (u : Rˣ)
    {ϖ : R} (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ ≠ 0) :
    souleTameResidueChern (R := R) (K := K) m hm
        (MilnorKTheory.symbol₂ (Units.map (algebraMap R K : R →* K) u)
          (Units.mk0 (algebraMap R K ϖ) hπ)) =
      Multiplicative.toAdd (souleK1ChernClass (IsLocalRing.ResidueField R) m hm
        (TauCeti.AlgebraicK1.ofUnits (IsLocalRing.ResidueField R)
          (Units.map (IsLocalRing.residue R : R →* IsLocalRing.ResidueField R) u))) := by
  rw [souleTameResidueChern_apply, MilnorKTheory.tameHom_unit_irreducible R K u hϖ hπ,
    souleK1ChernClass_ofUnits]

/-- $p$-adic DVR residue compatibility on `{u, ϖ}`: `kummerPadicFirstChern` composed with
`tameHom R K` recovers `soulePadicK1ChernClass` of the residue unit `ū ∈ κ_Rˣ`. -/
theorem souleMilnorK2_tameHom_kummerPadicFirstChern_unit_irreducible {R K : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K]
    [IsFractionRing R K] (p : ℕ) [NeZero p]
    (hp : IsUnit (p : IsLocalRing.ResidueField R)) (u : Rˣ)
    {ϖ : R} (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ ≠ 0) :
    kummerPadicFirstChern (IsLocalRing.ResidueField R) p hp
        (MilnorKTheory.tameHom R K (Multiplicative.ofAdd (MilnorKTheory.symbol₂
          (Units.map (algebraMap R K : R →* K) u) (Units.mk0 (algebraMap R K ϖ) hπ)))) =
      soulePadicK1ChernClass (IsLocalRing.ResidueField R) p hp
        (TauCeti.AlgebraicK1.ofUnits (IsLocalRing.ResidueField R)
          (Units.map (IsLocalRing.residue R : R →* IsLocalRing.ResidueField R) u)) := by
  rw [MilnorKTheory.tameHom_unit_irreducible R K u hϖ hπ]
  apply Multiplicative.toAdd.injective
  ext r
  rw [kummerPadicFirstChern_proj, soulePadicK1ChernClass_proj, souleK1ChernClass_ofUnits]

/-- For any Dedekind domain $R$ with fraction field $K$, set of finite places $S$, place
$v \notin S$, and $S$-units $u, w \in S.\mathrm{unit}\,K$, the tame symbol at $v$ kills
$\{u, w\} \in K_2^{\mathrm{M}}(K)$. -/
theorem souleMilnorK2_tameHom_sUnit_eq_one {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum R))
    {v : IsDedekindDomain.HeightOneSpectrum R} (hv : v ∉ S)
    [IsDiscreteValuationRing (v.valuationSubringAtPrime K)]
    (u w : S.unit K) :
    MilnorKTheory.tameHom (v.valuationSubringAtPrime K) K
      (Multiplicative.ofAdd (MilnorKTheory.symbol₂ (u : Kˣ) (w : Kˣ))) = 1 := by
  have hu : (u : Kˣ) ∈ (v.valuationSubringAtPrime K).unitGroup := by
    rw [IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring,
      Valuation.mem_unitGroup_iff]
    exact Set.unit_valuation_eq_one S K u hv
  have hw : (w : Kˣ) ∈ (v.valuationSubringAtPrime K).unitGroup := by
    rw [IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring,
      Valuation.mem_unitGroup_iff]
    exact Set.unit_valuation_eq_one S K w hv
  let uᵥ : (v.valuationSubringAtPrime K)ˣ :=
    (v.valuationSubringAtPrime K).unitGroupMulEquiv ⟨(u : Kˣ), hu⟩
  let wᵥ : (v.valuationSubringAtPrime K)ˣ :=
    (v.valuationSubringAtPrime K).unitGroupMulEquiv ⟨(w : Kˣ), hw⟩
  have hu_eq : Units.map (algebraMap (v.valuationSubringAtPrime K) K :
      (v.valuationSubringAtPrime K) →* K) uᵥ = (u : Kˣ) := Units.ext rfl
  have hw_eq : Units.map (algebraMap (v.valuationSubringAtPrime K) K :
      (v.valuationSubringAtPrime K) →* K) wᵥ = (w : Kˣ) := Units.ext rfl
  rw [← hu_eq, ← hw_eq]
  exact MilnorKTheory.tameHom_units_map (v.valuationSubringAtPrime K) K uᵥ wᵥ

/-- For any Dedekind domain $R$ with fraction field $K$, finite place $v \notin S$, and $m$
invertible in the residue field $\kappa_v$, `souleTameResidueChern` vanishes on $\{u, w\}$ for
all $S$-units $u, w \in S.\mathrm{unit}\,K$. -/
theorem souleTameResidueChern_sUnit_eq_zero {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum R))
    {v : IsDedekindDomain.HeightOneSpectrum R} (hv : v ∉ S)
    [IsDiscreteValuationRing (v.valuationSubringAtPrime K)]
    (m : ℕ) (hm : IsUnit (m : IsLocalRing.ResidueField (v.valuationSubringAtPrime K)))
    (u w : S.unit K) :
    souleTameResidueChern (R := v.valuationSubringAtPrime K) (K := K) m hm
      (MilnorKTheory.symbol₂ (u : Kˣ) (w : Kˣ)) = 0 := by
  rw [souleTameResidueChern_apply, souleMilnorK2_tameHom_sUnit_eq_one S hv u w, map_one, toAdd_one]

end FactorialSerreAndUnramified

/-! ### 4. Non-Vacuity and Characteristic-$p$ Sharpness Witnesses -/

section Witnesses

/-- Over $\mathbb{Z}$ and $\mathbb{Q}$:
1. `souleK0RankHom ℤ` sends `[ℤ × ℤ]` to `2`.
2. `souleK1ChernClass ℚ 2` and `soulePadicK1ChernClass ℚ 2` are nontrivial on `[(-1)]`.
3. `{-1, -1} ∈ K₂ᴹ(ℚ)` is nonzero (`MilnorKTheory.symbol₂ (-1) (-1) ≠ 0`). -/
theorem souleStableMaps_rat_witness :
    souleK0RankHom ℤ (TauCeti.ExactK0.of
        ⟨ModuleCat.of ℤ (ℤ × ℤ),
          TauCeti.finiteProjectiveModules_iff.mpr ⟨inferInstance, inferInstance⟩⟩) = 2 ∧
      souleK1ChernClass ℚ 2 (by norm_num) (TauCeti.AlgebraicK1.ofUnits ℚ (-1)) ≠ 1 ∧
      soulePadicK1ChernClass ℚ 2 (by norm_num) (TauCeti.AlgebraicK1.ofUnits ℚ (-1)) ≠ 1 ∧
      MilnorKTheory.symbol₂ (-1 : ℚˣ) (-1 : ℚˣ) ≠ 0 := by
  refine ⟨?_, ?_, ?_, MilnorKTheory.symbol₂_neg_one_ne_zero_rat⟩
  · rw [souleK0RankHom_of]
    have hfr : Module.finrank ℤ (ℤ × ℤ) = 2 := by simp [Module.finrank_prod]
    exact congrArg Nat.cast hfr
  · rw [souleK1ChernClass_ofUnits]
    simpa [glFirstChern_scalar] using glFirstChern_spec_rat_nontrivial
  · intro h1
    have hproj := congrArg (fun c ↦ (Multiplicative.toAdd c).proj 1) h1
    rw [soulePadicK1ChernClass_proj, toAdd_one, PadicTateCohomologyClass.proj_zero,
      souleK1ChernClass_ofUnits] at hproj
    have hq : glFirstChern ℚ 2 1 (by norm_num) (Matrix.GeneralLinearGroup.scalar (Fin 1) (-1)) =
        1 := by
      rw [glFirstChern_scalar]
      exact Multiplicative.toAdd.injective (by simpa using hproj)
    exact glFirstChern_spec_rat_nontrivial hq

private theorem zmod7_neg_one_cube : (-1 : (ZMod 7)ˣ) ^ 3 = -1 := by decide

private theorem zmod7_cubes : ∀ y : (ZMod 7)ˣ, y ^ 3 = 1 ∨ y ^ 3 = -1 := by decide

private theorem zmod7_neg_one_ne_one : (-1 : (ZMod 7)ˣ) ≠ 1 := by decide

private theorem zmod7_units_card : Fintype.card (ZMod 7)ˣ = 6 := by decide

private theorem zmod7_three_not_cube :
    ∀ y : (ZMod 7)ˣ, y ^ 3 ≠ ⟨(3 : ZMod 7), (5 : ZMod 7), by decide, by decide⟩ := by
  decide

private theorem card_powerSubgroup_zmod7_three :
    Nat.card (TauCeti.powerSubgroup (ZMod 7)ˣ 3) = 2 := by
  let e : TauCeti.powerSubgroup (ZMod 7)ˣ 3 ≃ Bool :=
    { toFun x := decide (x.1 = 1)
      invFun b :=
        if b then ⟨1, one_mem _⟩
        else ⟨-1, by rw [TauCeti.mem_powerSubgroup_iff]; exact ⟨-1, zmod7_neg_one_cube⟩⟩
      left_inv x := by
        have hx := x.2
        rw [TauCeti.mem_powerSubgroup_iff] at hx
        obtain ⟨v, hv⟩ := hx
        rcases zmod7_cubes v with h | h <;> apply Subtype.ext <;> simp [← hv, h,
          zmod7_neg_one_ne_one]
      right_inv b := by
        cases b
        · simp [zmod7_neg_one_ne_one]
        · simp }
  exact (Nat.card_congr e).trans (by simp)

private theorem card_powerClassQuotient_zmod7_three :
    Nat.card (TauCeti.powerClassQuotient (ZMod 7)ˣ 3) = 3 := by
  have hfin : Nat.card (ZMod 7)ˣ = 6 := by
    rw [Nat.card_eq_fintype_card]
    exact zmod7_units_card
  have hidx := Subgroup.index_eq_card_div (H := TauCeti.powerSubgroup (ZMod 7)ˣ 3)
  rw [Subgroup.index_eq_card, card_powerSubgroup_zmod7_three, hfin] at hidx
  exact hidx.trans (by norm_num)

/-- Finite-field witness over $\mathbb{F}_7 = \mathrm{ZMod}\,7$ at $p = 3$:
1. $3$ is invertible in $\mathbb{F}_7$ and `souleK1ChernClass (ZMod 7) 3` is nontrivial on `[3]`.
2. Both $K_1(\mathbb{F}_7) / K_1(\mathbb{F}_7)^3$ and
   $\mathrm{Multiplicative}(H_{\mathrm{cont}}^1(G_{\mathbb{F}_7}, \mu_3^{\otimes 1}))$ have
   cardinality $3$, while $K_2^{\mathrm{M}}(\mathbb{F}_7)$ vanishes. -/
theorem souleStableMaps_zmod7_witness :
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    IsUnit ((3 : ℕ) : ZMod 7) ∧
      (∀ hm : IsUnit ((3 : ℕ) : ZMod 7),
        souleK1ChernClass (ZMod 7) 3 hm
          (TauCeti.AlgebraicK1.ofUnits (ZMod 7)
            ⟨(3 : ZMod 7), (5 : ZMod 7), rfl, rfl⟩) ≠ 1) ∧
      Nat.card (TauCeti.powerClassQuotient (TauCeti.AlgebraicK1 (ZMod 7)) 3) = 3 ∧
      Nat.card (Multiplicative (continuousCohomology 1 (modMTateTwistRep (ZMod 7) 3 1))) = 3 ∧
      Subsingleton (MilnorKTheory.MilnorKGroup (ZMod 7) 2) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hm0 : IsUnit ((3 : ℕ) : ZMod 7) :=
    ⟨⟨(3 : ZMod 7), (5 : ZMod 7), rfl, rfl⟩, rfl⟩
  have hK1card : Nat.card (TauCeti.powerClassQuotient (TauCeti.AlgebraicK1 (ZMod 7)) 3) =
      Nat.card (Multiplicative (continuousCohomology 1 (modMTateTwistRep (ZMod 7) 3 1))) :=
    Nat.card_congr (souleK1ChernEquiv (ZMod 7) 3 hm0).toEquiv
  have hH1card :
      Nat.card (Multiplicative (continuousCohomology 1 (modMTateTwistRep (ZMod 7) 3 1))) = 3 :=
    (Nat.card_congr (kummerFirstChernEquiv (ZMod 7) 3 hm0).symm.toEquiv).trans
      card_powerClassQuotient_zmod7_three
  refine ⟨hm0, fun hm h1 ↦ ?_, hK1card.trans hH1card, hH1card, ?_⟩
  · rw [souleK1ChernClass_ofUnits, kummerFirstChern_eq_one_iff] at h1
    obtain ⟨v, hv⟩ := h1
    exact zmod7_three_not_cube v hv
  · have : Fact (2 ≤ 2) := ⟨le_rfl⟩
    exact MilnorKTheory.instSubsingletonMilnorKGroupOfFinite (ZMod 7) 2

/-- Characteristic-$p$ and finite-field sharpness witness:
over $\mathbb{F}_p(t)$ ($p$ prime), $p$ fails to be a unit and level-$1$ cohomology collapses to
`Subsingleton`, while over $\mathbb{F}_p$, Milnor $K_2(\mathbb{F}_p)$ vanishes. -/
theorem souleStableMaps_charP_sharpness (p : ℕ) [Fact p.Prime] :
    ¬ IsUnit (p : RatFunc (ZMod p)) ∧
      Subsingleton (continuousCohomology 1 (modMTateTwistRep (RatFunc (ZMod p)) p 1)) ∧
      Subsingleton (MilnorKTheory.MilnorKGroup (ZMod p) 2) := by
  have : Fact (2 ≤ 2) := ⟨le_rfl⟩
  exact ⟨(subsingleton_modMTateTwistCohomology_charP p).1,
    (subsingleton_modMTateTwistCohomology_charP p).2,
    MilnorKTheory.instSubsingletonMilnorKGroupOfFinite (ZMod p) 2⟩

end Witnesses

end NumberTheory.SouleEtaleChernMultiplicativity
