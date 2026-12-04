/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.CStarAlgebra.CuntzPimsner.Correspondence

import Mathlib.Algebra.Free
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.Normed.Module.Seminorm.Basic
import Mathlib.Topology.Algebra.LinearMapCompletion
import TauCeti.Analysis.CStarAlgebra.Completion

/-!
# Toeplitz–Pimsner and Cuntz–Pimsner Algebras, Gauge Actions, and Covariant Functoriality

This module constructs the universal Toeplitz–Pimsner `C*`-algebra `ToeplitzPimsner X` (`𝒯_X`)
and Cuntz–Pimsner `C*`-algebra `CuntzPimsner X` (`𝒪_X`) associated to any `C*`-correspondence
`X : CStarCorrespondence.{u}` via the maximal `C*`-seminorm completion of the free non-unital
`ℂ`-`⋆`-algebra on `X`. It establishes:

* the universal representation `(t_X, t_A)` into `ToeplitzPimsner X` and the universal covariant
  representation `(u_X, u_A)` into `CuntzPimsner X`, together with universal lifts, uniqueness,
  and supremum-norm characterizations;
* the canonical quotient `⋆`-homomorphism `ToeplitzPimsner.toCuntzPimsner : 𝒯_X →⋆ₙₐ[ℂ] 𝒪_X`;
* the point-norm continuous circle gauge action `CuntzPimsner.gaugeAction` on `𝒪_X` scaling
  `u_X ξ` by `z` and fixing `u_A a`;
* the covariant functor `CuntzPimsner.functor : CStarCorrespondence.Cov ⥤ CircleCStarAlgCat`
  sending each covariant correspondence morphism to the unique gauge-equivariant `⋆`-homomorphism
  intertwining the universal covariant representations;
* unitality of `𝒪_X` (with unit `u_A e`) whenever `X.Coeff` admits a two-sided unit `e` acting
  as the identity on the left of `X.Carrier`;
* non-vacuity witnesses showing `ToeplitzPimsner (self ℂ)` and `CuntzPimsner (self ℂ)` are
  nontrivial and the gauge action on `CuntzPimsner (self ℂ)` is nontrivial.

## Main definitions

* `PaperLib.CStarAlgebra.ToeplitzPimsner`,
  `PaperLib.CStarAlgebra.ToeplitzPimsner.universalRep`,
  `PaperLib.CStarAlgebra.ToeplitzPimsner.repVec`,
  `PaperLib.CStarAlgebra.ToeplitzPimsner.repCoeff`,
  `PaperLib.CStarAlgebra.ToeplitzPimsner.lift`,
  `PaperLib.CStarAlgebra.ToeplitzPimsner.toCuntzPimsner`.
* `PaperLib.CStarAlgebra.CuntzPimsner`,
  `PaperLib.CStarAlgebra.CuntzPimsner.universalRep`,
  `PaperLib.CStarAlgebra.CuntzPimsner.repVec`,
  `PaperLib.CStarAlgebra.CuntzPimsner.repCoeff`,
  `PaperLib.CStarAlgebra.CuntzPimsner.lift`,
  `PaperLib.CStarAlgebra.CuntzPimsner.mapAlg`,
  `PaperLib.CStarAlgebra.CuntzPimsner.gaugeAction`,
  `PaperLib.CStarAlgebra.CuntzPimsner.circleObj`,
  `PaperLib.CStarAlgebra.CuntzPimsner.map`,
  `PaperLib.CStarAlgebra.CuntzPimsner.functor`,
  `PaperLib.CStarAlgebra.CuntzPimsner.cstarAlgebraOfUnit`.

## Main results

* `PaperLib.CStarAlgebra.ToeplitzPimsner.hom_ext`,
  `PaperLib.CStarAlgebra.ToeplitzPimsner.norm_le_iff`,
  `PaperLib.CStarAlgebra.ToeplitzPimsner.nontrivial_self_complex`.
* `PaperLib.CStarAlgebra.CuntzPimsner.hom_ext`,
  `PaperLib.CStarAlgebra.CuntzPimsner.norm_le_iff`,
  `PaperLib.CStarAlgebra.CuntzPimsner.eq_of_lift_eq`,
  `PaperLib.CStarAlgebra.CuntzPimsner.universalRep_isCovariant`,
  `PaperLib.CStarAlgebra.CuntzPimsner.isEquivariant_mapAlg`,
  `PaperLib.CStarAlgebra.CuntzPimsner.map_unique`,
  `PaperLib.CStarAlgebra.CuntzPimsner.repCoeff_mul_of_isUnit`,
  `PaperLib.CStarAlgebra.CuntzPimsner.mul_repCoeff_of_isUnit`,
  `PaperLib.CStarAlgebra.CuntzPimsner.map_repCoeff_eq`,
  `PaperLib.CStarAlgebra.CuntzPimsner.nontrivial_self_complex`,
  `PaperLib.CStarAlgebra.CuntzPimsner.exists_gaugeAction_ne_self_complex`.

## References

* T. Katsura, *On `C*`-algebras associated with `C*`-correspondences*, J. Funct. Anal. **217**
  (2004), 366--401, `doi:10.1016/j.jfa.2004.03.010`.
* N. J. Fowler, P. S. Muhly, and I. Raeburn, *Representations of Cuntz–Pimsner algebras*, Indiana
  Univ. Math. J. **52** (2003), 569--606, `doi:10.1512/iumj.2003.52.2125`.
* I. Raeburn and W. Szymański, *Cuntz–Krieger algebras of infinite graphs and matrices*, Trans.
  Amer. Math. Soc. **356** (2003), 39--59, `doi:10.1090/s0002-9947-03-03341-5`.
* E. C. Lance, *Hilbert `C*`-Modules*, Cambridge Univ. Press (1995),
  `doi:10.1017/cbo9780511526206`.
* D. P. Blecher and C. Le Merdy, *Operator Algebras and Their Modules*, Oxford Univ. Press (2004),
  `doi:10.1093/acprof:oso/9780198526599.001.0001`.
* K. R. Davidson, *`C*`-Algebras by Example*, Fields Inst. Monogr. **6**, Amer. Math. Soc. (1996),
  `doi:10.1090/fim/006`.
-/

public section

open scoped CStarAlgebra ComplexOrder Topology
open MulOpposite CategoryTheory Filter UniformSpace
open _root_.CStarModule _root_.CStarModule.AdjointableEnd

universe u

namespace PaperLib.CStarAlgebra

/-! ### Private Free Non-Unital `⋆`-Algebra and Universal `C*`-Seminorm Completion -/

section UniversalConstruction

private inductive Gen (X : CStarCorrespondence.{u}) : Type u
  | vec : X.Carrier → Gen X
  | vecStar : X.Carrier → Gen X
  | coeff : X.Coeff → Gen X

private def starGen {X : CStarCorrespondence.{u}} : Gen X → Gen X
  | .vec ξ => .vecStar ξ
  | .vecStar ξ => .vec ξ
  | .coeff a => .coeff (star a)

private lemma starGen_starGen {X : CStarCorrespondence.{u}} (g : Gen X) :
    starGen (starGen g) = g := by cases g <;> simp [starGen]

private def starWord {X : CStarCorrespondence.{u}} :
    FreeSemigroup (Gen X) →ₙ* (FreeSemigroup (Gen X))ᵐᵒᵖ :=
  FreeSemigroup.lift fun g ↦ op (FreeSemigroup.of (starGen g))

private def starWordFun {X : CStarCorrespondence.{u}} (w : FreeSemigroup (Gen X)) :
    FreeSemigroup (Gen X) := (starWord w).unop

private lemma starWordFun_of {X : CStarCorrespondence.{u}} (g : Gen X) :
    starWordFun (FreeSemigroup.of g) = FreeSemigroup.of (starGen g) := rfl

private lemma starWordFun_mul {X : CStarCorrespondence.{u}}
    (w₁ w₂ : FreeSemigroup (Gen X)) :
    starWordFun (w₁ * w₂) = starWordFun w₂ * starWordFun w₁ := by simp [starWordFun, starWord]

private lemma starWordFun_involutive {X : CStarCorrespondence.{u}}
    (w : FreeSemigroup (Gen X)) : starWordFun (starWordFun w) = w := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 g => simp [starWordFun_of, starGen_starGen]
  | ih2 g w _ ihw =>
    rw [starWordFun_mul, starWordFun_mul, starWordFun_of, starWordFun_of, starGen_starGen, ihw]

private def WordAlg (X : CStarCorrespondence.{u}) : Type u :=
  MonoidAlgebra ℂ (FreeSemigroup (Gen X))

namespace WordAlg

variable {X : CStarCorrespondence.{u}}

private def ofMA : MonoidAlgebra ℂ (FreeSemigroup (Gen X)) ≃ WordAlg X := Equiv.refl _
private def toMA : WordAlg X ≃ MonoidAlgebra ℂ (FreeSemigroup (Gen X)) := Equiv.refl _

private noncomputable instance instNonUnitalRing : NonUnitalRing (WordAlg X) :=
  inferInstanceAs (NonUnitalRing (MonoidAlgebra ℂ (FreeSemigroup (Gen X))))
private noncomputable instance instModuleComplex : Module ℂ (WordAlg X) :=
  inferInstanceAs (Module ℂ (MonoidAlgebra ℂ (FreeSemigroup (Gen X))))
private noncomputable instance instIsScalarTower : IsScalarTower ℂ (WordAlg X) (WordAlg X) :=
  inferInstanceAs (IsScalarTower ℂ (MonoidAlgebra ℂ (FreeSemigroup (Gen X)))
    (MonoidAlgebra ℂ (FreeSemigroup (Gen X))))
private noncomputable instance instSMulCommClass : SMulCommClass ℂ (WordAlg X) (WordAlg X) :=
  inferInstanceAs (SMulCommClass ℂ (MonoidAlgebra ℂ (FreeSemigroup (Gen X)))
    (MonoidAlgebra ℂ (FreeSemigroup (Gen X))))

private lemma ofMA_zero : ofMA (X := X) 0 = 0 := rfl
private lemma ofMA_add (x y : MonoidAlgebra ℂ (FreeSemigroup (Gen X))) :
    ofMA (x + y) = ofMA x + ofMA y := rfl
private lemma ofMA_mul (x y : MonoidAlgebra ℂ (FreeSemigroup (Gen X))) :
    ofMA (x * y) = ofMA x * ofMA y := rfl
private lemma ofMA_smul (c : ℂ) (x : MonoidAlgebra ℂ (FreeSemigroup (Gen X))) :
    ofMA (c • x) = c • ofMA x := rfl
private lemma toMA_zero : toMA (0 : WordAlg X) = 0 := rfl
private lemma toMA_add (x y : WordAlg X) : toMA (x + y) = toMA x + toMA y := rfl
private lemma toMA_smul (c : ℂ) (x : WordAlg X) : toMA (c • x) = c • toMA x := rfl

private noncomputable def single (w : FreeSemigroup (Gen X)) (c : ℂ) : WordAlg X :=
  ofMA (MonoidAlgebra.single w c)

private lemma single_zero (w : FreeSemigroup (Gen X)) : single w (0 : ℂ) = 0 := by
  simp [single, ofMA_zero]

private lemma single_add (w : FreeSemigroup (Gen X)) (c₁ c₂ : ℂ) :
    single w (c₁ + c₂) = single w c₁ + single w c₂ := by
  simp [single, MonoidAlgebra.single_add, ofMA_add]

private lemma smul_single (c : ℂ) (w : FreeSemigroup (Gen X)) (r : ℂ) :
    c • single w r = single w (c * r) := by
  simp [single, ← ofMA_smul, MonoidAlgebra.smul_single]

private lemma single_mul_single (w₁ w₂ : FreeSemigroup (Gen X)) (c₁ c₂ : ℂ) :
    single w₁ c₁ * single w₂ c₂ = single (w₁ * w₂) (c₁ * c₂) := by
  simp [single, ← ofMA_mul]

private noncomputable def genVec (ξ : X.Carrier) : WordAlg X :=
  single (FreeSemigroup.of (.vec ξ)) 1

private noncomputable def genCoeff (a : X.Coeff) : WordAlg X :=
  single (FreeSemigroup.of (.coeff a)) 1

private noncomputable def starOp (x : WordAlg X) : WordAlg X :=
  (toMA x).coeff.sum fun w c ↦ single (starWordFun w) (star c)

private lemma starOp_zero : starOp (0 : WordAlg X) = 0 := by
  simp [starOp, toMA_zero]

private lemma starOp_single (w : FreeSemigroup (Gen X)) (c : ℂ) :
    starOp (single w c) = single (starWordFun w) (star c) := by
  change (MonoidAlgebra.single w c).coeff.sum (fun w' c' ↦ single (starWordFun w') (star c')) = _
  rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index]
  rw [star_zero, single_zero]

private lemma starOp_add (x y : WordAlg X) : starOp (x + y) = starOp x + starOp y := by
  change ((toMA x).coeff + (toMA y).coeff).sum (fun w c ↦ single (starWordFun w) (star c)) = _
  rw [Finsupp.sum_add_index' (fun w ↦ by rw [star_zero, single_zero])
    (fun w c₁ c₂ ↦ by rw [star_add, single_add])]
  rfl

private lemma starOp_smul (c : ℂ) (x : WordAlg X) : starOp (c • x) = star c • starOp x := by
  change (c • (toMA x).coeff).sum (fun w r ↦ single (starWordFun w) (star r)) = _
  rw [Finsupp.sum_smul_index' (fun w ↦ by rw [star_zero, single_zero])]
  rw [starOp, Finsupp.smul_sum]
  refine Finsupp.sum_congr fun w _ ↦ ?_
  rw [smul_eq_mul, star_mul, mul_comm, ← smul_single]

private lemma ind_finsupp {motive : WordAlg X → Prop} (x : WordAlg X)
    (h0 : motive 0)
    (hadd : ∀ a b, motive a → motive b → motive (a + b))
    (hsingle : ∀ (w : FreeSemigroup (Gen X)) (c : ℂ), motive (single w c)) : motive x :=
  Finsupp.induction_linear (motive := fun f ↦ motive (ofMA (MonoidAlgebra.ofCoeff f)))
    (toMA x).coeff (by simpa [ofMA_zero] using h0)
    (fun f₁ f₂ h₁ h₂ ↦ by simpa [ofMA_add] using hadd _ _ h₁ h₂)
    (fun w c ↦ by simpa [single] using hsingle w c)

private lemma starOp_mul (x y : WordAlg X) : starOp (x * y) = starOp y * starOp x := by
  refine ind_finsupp (motive := fun u ↦ starOp (u * y) = starOp y * starOp u) x
    (by simp [starOp_zero])
    (fun a b ha hb ↦ by rw [add_mul, starOp_add, starOp_add, mul_add, ha, hb]) fun w₁ c₁ ↦ ?_
  refine ind_finsupp (motive := fun v ↦
      starOp (single w₁ c₁ * v) = starOp v * starOp (single w₁ c₁)) y
    (by simp [starOp_zero])
    (fun a b ha hb ↦ by rw [mul_add, starOp_add, starOp_add, add_mul, ha, hb]) fun w₂ c₂ ↦ ?_
  rw [single_mul_single, starOp_single, starOp_single, starOp_single, single_mul_single,
    starWordFun_mul, star_mul]

private lemma starOp_involutive (x : WordAlg X) : starOp (starOp x) = x :=
  ind_finsupp (motive := fun u ↦ starOp (starOp u) = u) x (by simp [starOp_zero])
    (fun a b ha hb ↦ by rw [starOp_add, starOp_add, ha, hb])
    (fun w c ↦ by rw [starOp_single, starOp_single, starWordFun_involutive, star_star])

private noncomputable instance instStarRing : StarRing (WordAlg X) where
  star := starOp
  star_involutive := starOp_involutive
  star_mul := starOp_mul
  star_add := starOp_add

private noncomputable instance instStarModuleComplex : StarModule ℂ (WordAlg X) where
  star_smul := starOp_smul

private lemma star_single (w : FreeSemigroup (Gen X)) (c : ℂ) :
    star (single w c) = single (starWordFun w) (star c) := starOp_single w c

private lemma star_genVec (ξ : X.Carrier) :
    star (genVec ξ) = single (FreeSemigroup.of (.vecStar ξ)) 1 := by
  simp [genVec, star_single, starWordFun_of, starGen]

private lemma induction_on {motive : WordAlg X → Prop} (x : WordAlg X)
    (h0 : motive 0)
    (hvec : ∀ ξ : X.Carrier, motive (genVec ξ))
    (hvecStar : ∀ ξ : X.Carrier, motive (star (genVec ξ)))
    (hcoeff : ∀ a : X.Coeff, motive (genCoeff a))
    (hadd : ∀ a b, motive a → motive b → motive (a + b))
    (hmul : ∀ a b, motive a → motive b → motive (a * b))
    (hsmul : ∀ (c : ℂ) a, motive a → motive (c • a)) : motive x := by
  have hword : ∀ m : FreeSemigroup (Gen X), motive (single m 1) := by
    intro m; induction m using FreeSemigroup.recOnMul with
    | ih1 g =>
      cases g with
      | vec ξ => exact hvec ξ
      | vecStar ξ => rw [← star_genVec]; exact hvecStar ξ
      | coeff a => exact hcoeff a
    | ih2 g m ih1 ih2 =>
      rw [← mul_one (1 : ℂ), ← single_mul_single]; exact hmul _ _ ih1 ih2
  refine ind_finsupp x h0 hadd fun m c ↦ ?_
  rw [← mul_one c, ← smul_single]
  exact hsmul c _ (hword m)

private lemma starAlgHom_ext {B : Type*} [NonUnitalRing B] [StarRing B] [Module ℂ B]
    {φ ψ : WordAlg X →⋆ₙₐ[ℂ] B}
    (hvec : ∀ ξ : X.Carrier, φ (genVec ξ) = ψ (genVec ξ))
    (hcoeff : ∀ a : X.Coeff, φ (genCoeff a) = ψ (genCoeff a)) : φ = ψ :=
  NonUnitalStarAlgHom.ext fun x ↦ induction_on (motive := fun y ↦ φ y = ψ y) x
    (by rw [map_zero, map_zero]) hvec
    (fun ξ ↦ by rw [map_star, map_star, hvec]) hcoeff
    (fun _ _ h₁ h₂ ↦ by rw [map_add, map_add, h₁, h₂])
    (fun _ _ h₁ h₂ ↦ by rw [map_mul, map_mul, h₁, h₂])
    (fun c _ h ↦ by rw [map_smul, map_smul, h])

section Eval
variable {B : Type u} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  (f : CStarCorrespondence.Hom X (CStarCorrespondence.self B))

private def evalGen : Gen X → B
  | .vec ξ => f.mapVec ξ
  | .vecStar ξ => star (f.mapVec ξ)
  | .coeff a => f.mapCoeff a

private lemma evalGen_starGen (g : Gen X) : evalGen f (starGen g) = star (evalGen f g) := by
  cases g <;> simp [evalGen, starGen, map_star]

private def evalWord : FreeSemigroup (Gen X) →ₙ* B := FreeSemigroup.lift (evalGen f)

private lemma evalWord_starWordFun (w : FreeSemigroup (Gen X)) :
    evalWord f (starWordFun w) = star (evalWord f w) := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 g => simp [evalWord, starWordFun_of, evalGen_starGen]
  | ih2 g w _ ihw =>
    rw [starWordFun_mul, map_mul, map_mul, star_mul, ihw, starWordFun_of]
    simp [evalWord, evalGen_starGen]

private noncomputable def evalStarHom : WordAlg X →⋆ₙₐ[ℂ] B :=
  let φ : WordAlg X →ₙₐ[ℂ] B := MonoidAlgebra.liftMagma ℂ (evalWord f)
  have hsing : ∀ (w : FreeSemigroup (Gen X)) (r : ℂ), φ (single w r) = r • evalWord f w :=
    fun w r ↦ by
      change (MonoidAlgebra.liftMagma ℂ (evalWord f)) (MonoidAlgebra.single w r) = _
      simp [MonoidAlgebra.liftMagma]
  { toNonUnitalAlgHom := φ
    map_star' := fun x ↦ ind_finsupp (motive := fun y ↦ φ (star y) = star (φ y)) x
      (by rw [star_zero, map_zero, star_zero])
      (fun a b ha hb ↦ by rw [star_add, map_add, map_add, star_add, ha, hb])
      (fun w c ↦ by rw [star_single, hsing, hsing, evalWord_starWordFun, star_smul]) }

private lemma evalStarHom_single (w : FreeSemigroup (Gen X)) (c : ℂ) :
    evalStarHom f (single w c) = c • evalWord f w := by
  change (MonoidAlgebra.liftMagma ℂ (evalWord f)) (MonoidAlgebra.single w c) = _
  simp [MonoidAlgebra.liftMagma]

private lemma evalStarHom_genVec (ξ : X.Carrier) : evalStarHom f (genVec ξ) = f.mapVec ξ := by
  simpa [genVec, evalWord, evalGen] using evalStarHom_single f (FreeSemigroup.of (.vec ξ)) 1

private lemma evalStarHom_genCoeff (a : X.Coeff) : evalStarHom f (genCoeff a) = f.mapCoeff a := by
  simpa [genCoeff, evalWord, evalGen] using evalStarHom_single f (FreeSemigroup.of (.coeff a)) 1

end Eval

private noncomputable def genNorm : Gen X → ℝ
  | .vec ξ => ‖ξ‖
  | .vecStar ξ => ‖ξ‖
  | .coeff a => ‖a‖

private lemma genNorm_nonneg (g : Gen X) : 0 ≤ genNorm g := by cases g <;> exact norm_nonneg _

private noncomputable def wordNorm : FreeSemigroup (Gen X) →ₙ* ℝ := FreeSemigroup.lift genNorm

private lemma wordNorm_nonneg (w : FreeSemigroup (Gen X)) : 0 ≤ wordNorm w := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 g => exact genNorm_nonneg g
  | ih2 g w _ ihw => rw [map_mul]; exact mul_nonneg (genNorm_nonneg g) ihw

private lemma norm_evalWord_le {B : Type u} [NonUnitalCStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (f : CStarCorrespondence.Hom X (CStarCorrespondence.self B))
    (w : FreeSemigroup (Gen X)) : ‖evalWord f w‖ ≤ wordNorm w := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 g =>
    cases g with
    | vec ξ => exact f.norm_mapVec_le ξ
    | vecStar ξ => change ‖star (f.mapVec ξ)‖ ≤ ‖ξ‖; rw [norm_star]; exact f.norm_mapVec_le ξ
    | coeff a => exact NonUnitalStarAlgHom.norm_apply_le f.mapCoeff a
  | ih2 g w ihg ihw =>
    rw [map_mul, map_mul]
    exact (norm_mul_le _ _).trans (mul_le_mul ihg ihw (norm_nonneg _) (genNorm_nonneg g))

private noncomputable def boundSeminorm (X : CStarCorrespondence.{u}) :
    Seminorm ℂ (WordAlg X) :=
  Seminorm.of (fun x ↦ (toMA x).coeff.sum fun w c ↦ ‖c‖ * wordNorm w)
    (fun x y ↦ by
      classical
      simp only [Finsupp.sum]
      calc ∑ w ∈ (toMA (x + y)).coeff.support, ‖(toMA (x + y)).coeff w‖ * wordNorm w
          ≤ ∑ w ∈ (toMA x).coeff.support ∪ (toMA y).coeff.support,
              (‖(toMA x).coeff w‖ * wordNorm w + ‖(toMA y).coeff w‖ * wordNorm w) :=
            (Finset.sum_le_sum_of_subset_of_nonneg Finsupp.support_add fun w _ _ ↦
              mul_nonneg (norm_nonneg _) (wordNorm_nonneg w)).trans
              (Finset.sum_le_sum fun w _ ↦ by
                rw [← add_mul]; exact mul_le_mul_of_nonneg_right (norm_add_le _ _)
                  (wordNorm_nonneg w))
        _ = (∑ w ∈ (toMA x).coeff.support, ‖(toMA x).coeff w‖ * wordNorm w) +
            (∑ w ∈ (toMA y).coeff.support, ‖(toMA y).coeff w‖ * wordNorm w) := by
            rw [Finset.sum_add_distrib]
            congr 1
            · exact (Finset.sum_subset Finset.subset_union_left fun w _ hw ↦ by
                simp [Finsupp.notMem_support_iff.mp hw]).symm
            · exact (Finset.sum_subset Finset.subset_union_right fun w _ hw ↦ by
                simp [Finsupp.notMem_support_iff.mp hw]).symm)
    (fun c x ↦ by
      change (c • (toMA x).coeff).sum (fun w r ↦ ‖r‖ * wordNorm w) = _
      rw [Finsupp.sum_smul_index' (by intro w; simp)]
      simp only [Finsupp.sum, Finset.mul_sum, smul_eq_mul, norm_mul, mul_assoc])

private lemma evalStarHom_eq_sum {B : Type u} [NonUnitalCStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (f : CStarCorrespondence.Hom X (CStarCorrespondence.self B))
    (x : WordAlg X) :
    evalStarHom f x = (toMA x).coeff.sum fun w c ↦ c • evalWord f w := by
  refine ind_finsupp (motive := fun y ↦
      evalStarHom f y = (toMA y).coeff.sum fun w c ↦ c • evalWord f w) x
    (by simp [toMA_zero]) (fun a b ha hb ↦ ?_) (fun w c ↦ ?_)
  · rw [map_add, ha, hb, toMA_add, MonoidAlgebra.coeff_add]
    symm
    exact Finsupp.sum_add_index' (fun _ ↦ zero_smul ℂ _) (fun _ _ _ ↦ add_smul _ _ _)
  · rw [evalStarHom_single]
    symm
    change (MonoidAlgebra.single w c).coeff.sum (fun w' c' ↦ c' • evalWord f w') = _
    rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index]
    exact zero_smul ℂ _

private lemma norm_evalStarHom_le_boundSeminorm {B : Type u} [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B]
    (f : CStarCorrespondence.Hom X (CStarCorrespondence.self B)) (x : WordAlg X) :
    ‖evalStarHom f x‖ ≤ boundSeminorm X x := by
  rw [evalStarHom_eq_sum]
  change ‖(toMA x).coeff.sum fun w c ↦ c • evalWord f w‖ ≤
    (toMA x).coeff.sum fun w c ↦ ‖c‖ * wordNorm w
  simp only [Finsupp.sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ ↦ ?_)
  rw [norm_smul]; exact mul_le_mul_of_nonneg_left (norm_evalWord_le f w) (norm_nonneg _)

end WordAlg

/-! ### Helper for Rank-One Extensionality on `compactSubalgebra` and Zero Representations -/

private lemma compactSubalgebra_hom_ext_rankOne {X : CStarCorrespondence.{u}} {B : Type*}
    [NonUnitalCStarAlgebra B] {φ ψ : compactSubalgebra X.Coeffᵐᵒᵖ X.Carrier →⋆ₙₐ[ℂ] B}
    (h : ∀ ξ η : X.Carrier,
      φ ⟨AdjointableMap.rankOne X.Coeffᵐᵒᵖ ξ η,
          mem_compactSubalgebra_iff.mpr (rankOne_mem_compactIdeal ξ η)⟩ =
        ψ ⟨AdjointableMap.rankOne X.Coeffᵐᵒᵖ ξ η,
          mem_compactSubalgebra_iff.mpr (rankOne_mem_compactIdeal ξ η)⟩) : φ = ψ := by
  let s : Set (compactSubalgebra X.Coeffᵐᵒᵖ X.Carrier) :=
    {S | (S : AdjointableEnd X.Coeffᵐᵒᵖ X.Carrier) ∈ finiteRankSubmodule X.Coeffᵐᵒᵖ X.Carrier}
  have memC : ∀ {S : AdjointableEnd X.Coeffᵐᵒᵖ X.Carrier},
      S ∈ Submodule.span ℂ (Set.range fun p : X.Carrier × X.Carrier ↦
        AdjointableMap.rankOne X.Coeffᵐᵒᵖ p.1 p.2) →
      S ∈ compactSubalgebra X.Coeffᵐᵒᵖ X.Carrier :=
    fun hS ↦ mem_compactSubalgebra_iff.mpr (finiteRank_le_compactIdeal (mem_finiteRankIdeal.mpr hS))
  have hfin : ∀ S ∈ s, φ S = ψ S := by
    rintro ⟨T, _⟩ hT
    change T ∈ Submodule.span ℂ (Set.range fun p : X.Carrier × X.Carrier ↦
      AdjointableMap.rankOne X.Coeffᵐᵒᵖ p.1 p.2) at hT
    induction hT using Submodule.span_induction with
    | mem _ hp => obtain ⟨⟨ξ, η⟩, rfl⟩ := hp; exact h ξ η
    | zero => change φ 0 = ψ 0; rw [map_zero, map_zero]
    | add S₁ S₂ h₁ h₂ ih₁ ih₂ =>
      change φ (⟨S₁, memC h₁⟩ + ⟨S₂, memC h₂⟩) = ψ (⟨S₁, memC h₁⟩ + ⟨S₂, memC h₂⟩)
      rw [map_add, map_add, ih₁, ih₂]
    | smul c S hS ih =>
      change φ (c • ⟨S, memC hS⟩) = ψ (c • ⟨S, memC hS⟩)
      rw [map_smul, map_smul, ih]
  refine NonUnitalStarAlgHom.ext fun T ↦ ?_
  have hmem : T ∈ closure s := by
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    have himg : ((Subtype.val : compactSubalgebra X.Coeffᵐᵒᵖ X.Carrier → _) '' s) =
        (finiteRankSubmodule X.Coeffᵐᵒᵖ X.Carrier : Set _) := by
      ext S
      exact ⟨fun ⟨_, hS, hEq⟩ ↦ hEq ▸ hS, fun hS ↦ ⟨⟨S, memC hS⟩, hS, rfl⟩⟩
    change (T : AdjointableEnd X.Coeffᵐᵒᵖ X.Carrier) ∈ closure (Subtype.val '' s)
    rw [himg]
    exact mem_compactIdeal_iff.mp (mem_compactSubalgebra_iff.mp T.2)
  exact (isClosed_eq (map_continuous φ) (map_continuous ψ)).closure_subset_iff.mpr hfin hmem

private noncomputable def zeroRep (X : CStarCorrespondence.{u}) :
    CStarCorrespondence.Hom X (CStarCorrespondence.self X.Coeff) where
  mapVec := 0
  mapCoeff := 0
  map_leftAct _ _ := by simp
  map_inner _ _ := by simp

private lemma isCovariant_zeroRep (X : CStarCorrespondence.{u}) : (zeroRep X).IsCovariant := by
  rw [CStarCorrespondence.Hom.isCovariant_self_iff]; intro a _
  let zHom : compactSubalgebra X.Coeffᵐᵒᵖ X.Carrier →⋆ₙₐ[ℂ]
      compactSubalgebra (CStarCorrespondence.self X.Coeff).Coeffᵐᵒᵖ
        (CStarCorrespondence.self X.Coeff).Carrier :=
    { toFun := fun _ ↦ 0
      map_smul' := fun _ _ ↦ (smul_zero _).symm
      map_zero' := rfl
      map_add' := fun _ _ ↦ (add_zero _).symm
      map_mul' := fun _ _ ↦ (mul_zero _).symm
      map_star' := fun _ ↦ (@star_zero _).symm }
  have hzero : (zeroRep X).compactMap = zHom :=
    compactSubalgebra_hom_ext_rankOne fun ξ η ↦ Subtype.ext (by
      rw [(zeroRep X).compactMap_rankOne]
      change AdjointableMap.rankOne X.Coeffᵐᵒᵖ (0 : X.Coeff) 0 = 0
      ext x; simp)
  rw [hzero]
  simp [zeroRep, zHom]

/-! ### Parameterized Universal `C*`-Algebra Construction -/

private noncomputable def repSeminorms (X : CStarCorrespondence.{u}) (cov : Bool) :
    Set (Seminorm ℂ (WordAlg X)) :=
  {p | ∃ (B : Type u) (_ : NonUnitalCStarAlgebra B) (_ : PartialOrder B) (_ : StarOrderedRing B)
    (f : CStarCorrespondence.Hom X (CStarCorrespondence.self B)),
      (cov = true → f.IsCovariant) ∧
        p = (normSeminorm ℂ B).comp (WordAlg.evalStarHom f : WordAlg X →ₗ[ℂ] B)}

private lemma bddAbove_repSeminorms (X : CStarCorrespondence.{u}) (cov : Bool) :
    BddAbove (repSeminorms X cov) :=
  ⟨WordAlg.boundSeminorm X, by
    rintro _ ⟨_, _, _, _, f, _, rfl⟩ x
    exact WordAlg.norm_evalStarHom_le_boundSeminorm f x⟩

private noncomputable def univSeminorm (X : CStarCorrespondence.{u}) (cov : Bool) :
    Seminorm ℂ (WordAlg X) := sSup (repSeminorms X cov)

private lemma norm_evalStarHom_le_univSeminorm {X : CStarCorrespondence.{u}} {cov : Bool}
    {B : Type u} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (f : CStarCorrespondence.Hom X (CStarCorrespondence.self B))
    (hf : cov = true → f.IsCovariant) (x : WordAlg X) :
    ‖WordAlg.evalStarHom f x‖ ≤ univSeminorm X cov x :=
  le_csSup (bddAbove_repSeminorms X cov) ⟨B, _, _, _, f, hf, rfl⟩ x

private lemma univSeminorm_le_iff {X : CStarCorrespondence.{u}} {cov : Bool}
    {x : WordAlg X} {c : ℝ} :
    univSeminorm X cov x ≤ c ↔
      ∀ (B : Type u) [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
        (f : CStarCorrespondence.Hom X (CStarCorrespondence.self B)),
          (cov = true → f.IsCovariant) → ‖WordAlg.evalStarHom f x‖ ≤ c := by
  refine ⟨fun h _ _ _ _ f hf ↦ (norm_evalStarHom_le_univSeminorm f hf x).trans h, fun h ↦ ?_⟩
  rw [univSeminorm, Seminorm.sSup_apply (bddAbove_repSeminorms X cov)]
  refine Real.iSup_le (fun ⟨_, B, _, _, _, f, hf, hp⟩ ↦ ?_)
    ((norm_nonneg _).trans (h X.Coeff (zeroRep X) fun _ ↦ isCovariant_zeroRep X))
  subst hp
  exact h B f hf

private lemma univSeminorm_mul_le {X : CStarCorrespondence.{u}} {cov : Bool}
    (x y : WordAlg X) :
    univSeminorm X cov (x * y) ≤ univSeminorm X cov x * univSeminorm X cov y :=
  univSeminorm_le_iff.2 fun _ _ _ _ f hf ↦ by
    rw [map_mul]
    exact (norm_mul_le _ _).trans (mul_le_mul (norm_evalStarHom_le_univSeminorm f hf x)
      (norm_evalStarHom_le_univSeminorm f hf y) (norm_nonneg _) (apply_nonneg _ x))

private lemma univSeminorm_star {X : CStarCorrespondence.{u}} {cov : Bool} (x : WordAlg X) :
    univSeminorm X cov (star x) = univSeminorm X cov x := by
  have key : ∀ y : WordAlg X, univSeminorm X cov (star y) ≤ univSeminorm X cov y := fun y ↦
    univSeminorm_le_iff.2 fun _ _ _ _ f hf ↦ by
      rw [map_star, norm_star]; exact norm_evalStarHom_le_univSeminorm f hf y
  exact le_antisymm (key x) (by simpa using key (star x))

private lemma univSeminorm_star_mul_self {X : CStarCorrespondence.{u}} {cov : Bool}
    (x : WordAlg X) :
    univSeminorm X cov (star x * x) = univSeminorm X cov x * univSeminorm X cov x := by
  refine le_antisymm ((univSeminorm_mul_le _ _).trans_eq (by rw [univSeminorm_star])) ?_
  have hsqrt : univSeminorm X cov x ≤ √(univSeminorm X cov (star x * x)) :=
    univSeminorm_le_iff.2 fun _ _ _ _ f hf ↦ Real.le_sqrt_of_sq_le (by
      rw [sq, ← CStarRing.norm_star_mul_self, ← map_star, ← map_mul]
      exact norm_evalStarHom_le_univSeminorm f hf _)
  calc univSeminorm X cov x * univSeminorm X cov x
      ≤ √(univSeminorm X cov (star x * x)) * √(univSeminorm X cov (star x * x)) :=
        mul_le_mul hsqrt hsqrt (apply_nonneg _ x) (Real.sqrt_nonneg _)
    _ = univSeminorm X cov (star x * x) := Real.mul_self_sqrt (apply_nonneg _ _)

private def SeminormedWordAlg (X : CStarCorrespondence.{u}) (_cov : Bool) : Type u := WordAlg X

namespace SeminormedWordAlg
variable {X : CStarCorrespondence.{u}} {cov : Bool}

private def toS : WordAlg X ≃ SeminormedWordAlg X cov := Equiv.refl _
private def ofS : SeminormedWordAlg X cov ≃ WordAlg X := Equiv.refl _

private noncomputable instance : NonUnitalRing (SeminormedWordAlg X cov) :=
  inferInstanceAs (NonUnitalRing (WordAlg X))
private noncomputable instance : Module ℂ (SeminormedWordAlg X cov) :=
  inferInstanceAs (Module ℂ (WordAlg X))
private noncomputable instance :
    IsScalarTower ℂ (SeminormedWordAlg X cov) (SeminormedWordAlg X cov) :=
  inferInstanceAs (IsScalarTower ℂ (WordAlg X) (WordAlg X))
private noncomputable instance :
    SMulCommClass ℂ (SeminormedWordAlg X cov) (SeminormedWordAlg X cov) :=
  inferInstanceAs (SMulCommClass ℂ (WordAlg X) (WordAlg X))
private noncomputable instance : StarRing (SeminormedWordAlg X cov) :=
  inferInstanceAs (StarRing (WordAlg X))
private noncomputable instance : StarModule ℂ (SeminormedWordAlg X cov) :=
  inferInstanceAs (StarModule ℂ (WordAlg X))

private lemma toS_zero : toS (cov := cov) (0 : WordAlg X) = 0 := rfl
private lemma toS_add (x y : WordAlg X) : toS (cov := cov) (x + y) = toS x + toS y := rfl
private lemma toS_mul (x y : WordAlg X) : toS (cov := cov) (x * y) = toS x * toS y := rfl
private lemma toS_smul (c : ℂ) (x : WordAlg X) : toS (cov := cov) (c • x) = c • toS x := rfl
private lemma toS_star (x : WordAlg X) : toS (cov := cov) (star x) = star (toS x) := rfl
private lemma ofS_mul (x y : SeminormedWordAlg X cov) : ofS (x * y) = ofS x * ofS y := rfl
private lemma ofS_star (x : SeminormedWordAlg X cov) : ofS (star x) = star (ofS x) := rfl

private noncomputable def toSStarAlgEquiv : WordAlg X ≃⋆ₐ[ℂ] SeminormedWordAlg X cov where
  __ := toS
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

private noncomputable instance : SeminormedAddCommGroup (SeminormedWordAlg X cov) :=
  @AddGroupSeminorm.toSeminormedAddCommGroup (SeminormedWordAlg X cov) _
    (univSeminorm X cov).toAddGroupSeminorm

private lemma norm_toS (x : WordAlg X) : ‖toS (cov := cov) x‖ = univSeminorm X cov x := rfl
private lemma norm_def (x : SeminormedWordAlg X cov) : ‖x‖ = univSeminorm X cov (ofS x) := rfl

private noncomputable instance : NormedSpace ℂ (SeminormedWordAlg X cov) where
  __ : Module ℂ (SeminormedWordAlg X cov) := inferInstance
  norm_smul_le c x := (map_smul_eq_mul (univSeminorm X cov) c (ofS x)).le
private noncomputable instance : NonUnitalSeminormedRing (SeminormedWordAlg X cov) where
  __ : SeminormedAddCommGroup (SeminormedWordAlg X cov) := inferInstance
  __ : NonUnitalRing (SeminormedWordAlg X cov) := inferInstance
  norm_mul_le x y := univSeminorm_mul_le (ofS x) (ofS y)
private noncomputable instance : NormedStarGroup (SeminormedWordAlg X cov) where
  norm_star_le x := (univSeminorm_star (ofS x)).le

private lemma norm_star_mul_self (x : SeminormedWordAlg X cov) : ‖star x * x‖ = ‖x‖ * ‖x‖ := by
  simpa only [norm_def, ofS_mul, ofS_star] using univSeminorm_star_mul_self (cov := cov) (ofS x)

end SeminormedWordAlg

private noncomputable instance (X : CStarCorrespondence.{u}) (cov : Bool) :
    NonUnitalCStarAlgebra (Completion (SeminormedWordAlg X cov)) where
  toCStarRing := Completion.cstarRing fun x ↦ (SeminormedWordAlg.norm_star_mul_self x).ge

private abbrev UnivCStar (X : CStarCorrespondence.{u}) (cov : Bool) : Type u :=
  Completion (SeminormedWordAlg X cov)

namespace UnivCStar
variable {X : CStarCorrespondence.{u}} {cov : Bool}

private noncomputable instance instPartialOrder : PartialOrder (UnivCStar X cov) :=
  _root_.CStarAlgebra.spectralOrder (UnivCStar X cov)

private noncomputable instance instStarOrderedRing : StarOrderedRing (UnivCStar X cov) :=
  _root_.CStarAlgebra.spectralOrderedRing (UnivCStar X cov)

private noncomputable def ofWord : WordAlg X →⋆ₙₐ[ℂ] UnivCStar X cov where
  toFun x := (SeminormedWordAlg.toS (cov := cov) x : Completion (SeminormedWordAlg X cov))
  map_smul' c x := by rw [SeminormedWordAlg.toS_smul]; exact Completion.coe_smul c _
  map_zero' := by rw [SeminormedWordAlg.toS_zero]; exact Completion.coe_zero
  map_add' x y := by rw [SeminormedWordAlg.toS_add]; exact Completion.coe_add _ _
  map_mul' x y := by rw [SeminormedWordAlg.toS_mul]; exact Completion.coe_mul' _ _
  map_star' x := by rw [SeminormedWordAlg.toS_star]; exact Completion.coe_star _

private lemma norm_ofWord (x : WordAlg X) :
    ‖ofWord (cov := cov) x‖ = univSeminorm X cov x :=
  (Completion.norm_coe (SeminormedWordAlg.toS (cov := cov) x)).trans
    (SeminormedWordAlg.norm_toS x)

private lemma denseRange_ofWord : DenseRange (ofWord (X := X) (cov := cov)) :=
  Completion.denseRange_coe.comp (SeminormedWordAlg.toS (X := X) (cov := cov)).surjective.denseRange
    (Completion.continuous_coe _)

@[elab_as_elim]
private lemma induction_on {p : UnivCStar X cov → Prop} (x : UnivCStar X cov)
    (hp : IsClosed {y | p y}) (ih : ∀ w : WordAlg X, p (ofWord (cov := cov) w)) : p x :=
  Completion.induction_on (p := p) x hp fun w ↦ ih (SeminormedWordAlg.ofS w)

private noncomputable def liftCLM {B : Type u} [NonUnitalCStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (f : CStarCorrespondence.Hom X (CStarCorrespondence.self B))
    (hf : cov = true → f.IsCovariant) : SeminormedWordAlg X cov →L[ℂ] B :=
  (((WordAlg.evalStarHom f : WordAlg X →ₗ[ℂ] B).comp
    ((SeminormedWordAlg.toSStarAlgEquiv (X := X) (cov := cov)).symm :
      SeminormedWordAlg X cov →ₗ[ℂ] WordAlg X)).mkContinuous 1
    fun w ↦ by
      rw [one_mul, SeminormedWordAlg.norm_def]
      exact norm_evalStarHom_le_univSeminorm f hf (SeminormedWordAlg.ofS w))

private lemma fromCompletion_liftCLM_ofWord {B : Type u} [NonUnitalCStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (f : CStarCorrespondence.Hom X (CStarCorrespondence.self B))
    (hf : cov = true → f.IsCovariant) (w : WordAlg X) :
    (liftCLM (cov := cov) f hf).fromCompletion (ofWord (cov := cov) w) =
      WordAlg.evalStarHom f w :=
  (ContinuousLinearMap.fromCompletion_apply_coe (liftCLM (cov := cov) f hf)
    (SeminormedWordAlg.toS (cov := cov) w)).trans rfl

private noncomputable def lift {B : Type u} [NonUnitalCStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (f : CStarCorrespondence.Hom X (CStarCorrespondence.self B))
    (hf : cov = true → f.IsCovariant) : UnivCStar X cov →⋆ₙₐ[ℂ] B where
  toFun := (liftCLM (cov := cov) f hf).fromCompletion
  map_smul' := map_smul _
  map_zero' := map_zero _
  map_add' := map_add _
  map_mul' x y := by
    let φ := (liftCLM (cov := cov) f hf).fromCompletion
    refine induction_on x (isClosed_eq (φ.continuous.comp (continuous_id.mul continuous_const))
      (φ.continuous.mul continuous_const)) fun w₁ ↦ ?_
    refine induction_on y (isClosed_eq (φ.continuous.comp (continuous_const.mul continuous_id))
      (continuous_const.mul φ.continuous)) fun w₂ ↦ ?_
    simp only [← map_mul, fromCompletion_liftCLM_ofWord]
  map_star' x := by
    let φ := (liftCLM (cov := cov) f hf).fromCompletion
    refine induction_on x (isClosed_eq (φ.continuous.comp continuous_star)
      (continuous_star.comp φ.continuous)) fun w ↦ ?_
    simp only [← map_star, fromCompletion_liftCLM_ofWord]

private lemma lift_ofWord {B : Type u} [NonUnitalCStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (f : CStarCorrespondence.Hom X (CStarCorrespondence.self B))
    (hf : cov = true → f.IsCovariant) (w : WordAlg X) :
    lift (cov := cov) f hf (ofWord (cov := cov) w) = WordAlg.evalStarHom f w :=
  fromCompletion_liftCLM_ofWord (cov := cov) f hf w

private lemma norm_le_iff {x : UnivCStar X cov} {c : ℝ} :
    ‖x‖ ≤ c ↔
      ∀ (B : Type u) [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
        (f : CStarCorrespondence.Hom X (CStarCorrespondence.self B))
        (hf : cov = true → f.IsCovariant),
          ‖lift (cov := cov) f hf x‖ ≤ c := by
  refine ⟨fun h B _ _ _ f hf ↦ (NonUnitalStarAlgHom.norm_apply_le _ x).trans h, fun h ↦ ?_⟩
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨w, hw⟩ := (denseRange_ofWord (X := X) (cov := cov)).exists_dist_lt x (half_pos hε)
  have hw' : ‖x - ofWord (cov := cov) w‖ < ε / 2 := by rwa [← dist_eq_norm]
  have hwc : ‖ofWord (cov := cov) w‖ ≤ c + ε / 2 := by
    rw [norm_ofWord, univSeminorm_le_iff]; intro B _ _ _ f hf
    rw [← lift_ofWord (cov := cov) f hf w]
    calc ‖lift (cov := cov) f hf (ofWord (cov := cov) w)‖
        ≤ ‖lift f hf x‖ + ‖lift f hf (x - ofWord w)‖ := by
          rw [map_sub, norm_sub_rev]; exact norm_le_insert' _ _
      _ ≤ c + ε / 2 :=
          add_le_add (h B f hf) ((NonUnitalStarAlgHom.norm_apply_le _ _).trans hw'.le)
  calc ‖x‖ ≤ ‖ofWord w‖ + ‖x - ofWord w‖ := norm_le_insert' x (ofWord w)
    _ < c + ε := by linarith

private lemma eq_of_lift_eq {x y : UnivCStar X cov}
    (h : ∀ (B : Type u) [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
      (f : CStarCorrespondence.Hom X (CStarCorrespondence.self B))
      (hf : cov = true → f.IsCovariant),
        lift (cov := cov) f hf x = lift (cov := cov) f hf y) : x = y := by
  rw [← sub_eq_zero, ← norm_eq_zero]
  refine le_antisymm (norm_le_iff.2 fun B _ _ _ f hf ↦ ?_) (norm_nonneg _)
  rw [map_sub, h B f hf, sub_self, norm_zero]

private lemma hom_ext {B : Type*} [NonUnitalCStarAlgebra B] {φ ψ : UnivCStar X cov →⋆ₙₐ[ℂ] B}
    (hvec : ∀ ξ : X.Carrier,
      φ (ofWord (cov := cov) (WordAlg.genVec ξ)) = ψ (ofWord (cov := cov) (WordAlg.genVec ξ)))
    (hcoeff : ∀ a : X.Coeff,
      φ (ofWord (cov := cov) (WordAlg.genCoeff a)) =
        ψ (ofWord (cov := cov) (WordAlg.genCoeff a))) :
    φ = ψ := by
  have hcomp : φ.comp (ofWord (cov := cov)) = ψ.comp (ofWord (cov := cov)) :=
    WordAlg.starAlgHom_ext hvec hcoeff
  refine NonUnitalStarAlgHom.ext fun x ↦
    induction_on x (isClosed_eq (map_continuous φ) (map_continuous ψ)) fun w ↦
      DFunLike.congr_fun hcomp w

private noncomputable def universalRep :
    CStarCorrespondence.Hom X (CStarCorrespondence.self (UnivCStar X cov)) where
  mapVec :=
    { toFun := fun ξ ↦ ofWord (cov := cov) (WordAlg.genVec ξ)
      map_add' := fun ξ₁ ξ₂ ↦ eq_of_lift_eq fun _ _ _ _ f hf ↦ by
        simp [map_add, lift_ofWord, WordAlg.evalStarHom_genVec]
      map_smul' := fun c ξ ↦ eq_of_lift_eq fun _ _ _ _ f hf ↦ by
        simp [map_smul, lift_ofWord, WordAlg.evalStarHom_genVec] }
  mapCoeff :=
    { toFun := fun a ↦ ofWord (cov := cov) (WordAlg.genCoeff a)
      map_smul' := fun c a ↦ eq_of_lift_eq fun _ _ _ _ f hf ↦ by
        simp [map_smul, lift_ofWord, WordAlg.evalStarHom_genCoeff]
      map_zero' := eq_of_lift_eq fun _ _ _ _ f hf ↦ by
        simp [map_zero, lift_ofWord, WordAlg.evalStarHom_genCoeff]
      map_add' := fun a b ↦ eq_of_lift_eq fun _ _ _ _ f hf ↦ by
        simp [map_add, lift_ofWord, WordAlg.evalStarHom_genCoeff]
      map_mul' := fun a b ↦ eq_of_lift_eq fun _ _ _ _ f hf ↦ by
        simp [map_mul, lift_ofWord, WordAlg.evalStarHom_genCoeff]
      map_star' := fun a ↦ eq_of_lift_eq fun _ _ _ _ f hf ↦ by
        simp [map_star, lift_ofWord, WordAlg.evalStarHom_genCoeff] }
  map_leftAct := fun a ξ ↦ eq_of_lift_eq fun _ _ _ _ f hf ↦ by
    simp [map_mul, lift_ofWord, WordAlg.evalStarHom_genVec, WordAlg.evalStarHom_genCoeff,
      f.map_leftAct]
  map_inner := fun ξ η ↦ eq_of_lift_eq fun _ _ _ _ f hf ↦ by
    simp [map_mul, map_star, lift_ofWord, WordAlg.evalStarHom_genVec,
      WordAlg.evalStarHom_genCoeff, f.map_inner]

end UnivCStar

end UniversalConstruction

/-! ### Toeplitz–Pimsner Algebra `𝒯_X` -/

/-- The Toeplitz–Pimsner `C*`-algebra `𝒯_X` associated to a `C*`-correspondence `X`: the universal
`C*`-algebra generated by a representation `(t_X, t_A)` of `X`. -/
def ToeplitzPimsner (X : CStarCorrespondence.{u}) : Type u :=
  UnivCStar X false

namespace ToeplitzPimsner

/-- Non-unital `C*`-algebra structure on `ToeplitzPimsner X`. -/
@[no_expose]
noncomputable instance instNonUnitalCStarAlgebra (X : CStarCorrespondence.{u}) :
    NonUnitalCStarAlgebra (ToeplitzPimsner X) :=
  inferInstanceAs (NonUnitalCStarAlgebra (UnivCStar X false))

/-- Spectral partial order on `ToeplitzPimsner X`. -/
@[no_expose]
noncomputable instance instPartialOrder (X : CStarCorrespondence.{u}) :
    PartialOrder (ToeplitzPimsner X) :=
  UnivCStar.instPartialOrder

/-- Spectral star-ordered ring structure on `ToeplitzPimsner X`. -/
noncomputable instance instStarOrderedRing (X : CStarCorrespondence.{u}) :
    StarOrderedRing (ToeplitzPimsner X) :=
  UnivCStar.instStarOrderedRing

/-- Universal representation `(t_X, t_A) : Hom X (self (ToeplitzPimsner X))`. -/
noncomputable def universalRep (X : CStarCorrespondence.{u}) :
    CStarCorrespondence.Hom X (CStarCorrespondence.self (ToeplitzPimsner X)) :=
  UnivCStar.universalRep

/-- Canonical vector map `t_X : X.Carrier →ₗ[ℂ] ToeplitzPimsner X`. -/
noncomputable def repVec (X : CStarCorrespondence.{u}) : X.Carrier →ₗ[ℂ] ToeplitzPimsner X :=
  (universalRep X).mapVec

/-- Canonical coefficient map `t_A : X.Coeff →⋆ₙₐ[ℂ] ToeplitzPimsner X`. -/
noncomputable def repCoeff (X : CStarCorrespondence.{u}) : X.Coeff →⋆ₙₐ[ℂ] ToeplitzPimsner X :=
  (universalRep X).mapCoeff

@[simp, grind =] lemma universalRep_mapVec (X : CStarCorrespondence.{u}) (ξ : X.Carrier) :
    (universalRep X).mapVec ξ = repVec X ξ := by unfold repVec; rfl

@[simp, grind =] lemma universalRep_mapCoeff (X : CStarCorrespondence.{u}) (a : X.Coeff) :
    (universalRep X).mapCoeff a = repCoeff X a := by unfold repCoeff; rfl

/-- Universal lift of any representation `f : Hom X (self B)` to `ToeplitzPimsner X →⋆ₙₐ[ℂ] B`. -/
noncomputable def lift {X : CStarCorrespondence.{u}} {B : Type u} [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B]
    (f : CStarCorrespondence.Hom X (CStarCorrespondence.self B)) :
    ToeplitzPimsner X →⋆ₙₐ[ℂ] B :=
  UnivCStar.lift (cov := false) f (by simp)

@[simp, grind =] lemma lift_repVec {X : CStarCorrespondence.{u}} {B : Type u}
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (f : CStarCorrespondence.Hom X (CStarCorrespondence.self B)) (ξ : X.Carrier) :
    lift f (repVec X ξ) = f.mapVec ξ :=
  (UnivCStar.lift_ofWord (cov := false) f (by simp) (WordAlg.genVec ξ)).trans
    (WordAlg.evalStarHom_genVec f ξ)

@[simp, grind =] lemma lift_repCoeff {X : CStarCorrespondence.{u}} {B : Type u}
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (f : CStarCorrespondence.Hom X (CStarCorrespondence.self B)) (a : X.Coeff) :
    lift f (repCoeff X a) = f.mapCoeff a :=
  (UnivCStar.lift_ofWord (cov := false) f (by simp) (WordAlg.genCoeff a)).trans
    (WordAlg.evalStarHom_genCoeff f a)

/-- Uniqueness of `⋆`-homomorphisms out of `ToeplitzPimsner X` agreeing on `t_X` and `t_A`. -/
theorem hom_ext {X : CStarCorrespondence.{u}} {B : Type*} [NonUnitalCStarAlgebra B]
    {φ ψ : ToeplitzPimsner X →⋆ₙₐ[ℂ] B}
    (hvec : ∀ ξ : X.Carrier, φ (repVec X ξ) = ψ (repVec X ξ))
    (hcoeff : ∀ a : X.Coeff, φ (repCoeff X a) = ψ (repCoeff X a)) : φ = ψ :=
  UnivCStar.hom_ext (cov := false) hvec hcoeff

/-- Norm characterization of `ToeplitzPimsner X` as the supremum over all representations. -/
theorem norm_le_iff {X : CStarCorrespondence.{u}} {x : ToeplitzPimsner X} {c : ℝ} :
    ‖x‖ ≤ c ↔
      ∀ (B : Type u) [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
        (f : CStarCorrespondence.Hom X (CStarCorrespondence.self B)), ‖lift f x‖ ≤ c := by
  refine ⟨fun h B _ _ _ f ↦ (NonUnitalStarAlgHom.norm_apply_le _ x).trans h, fun h ↦ ?_⟩
  exact (UnivCStar.norm_le_iff (X := X) (cov := false) (x := x) (c := c)).2
    fun B _ _ _ f _ ↦ h B f

end ToeplitzPimsner

/-! ### Cuntz–Pimsner Algebra `𝒪_X` -/

/-- The Cuntz–Pimsner `C*`-algebra `𝒪_X` associated to a `C*`-correspondence `X`: the universal
`C*`-algebra generated by a covariant representation `(u_X, u_A)` of `X`. -/
def CuntzPimsner (X : CStarCorrespondence.{u}) : Type u :=
  UnivCStar X true

namespace CuntzPimsner

/-- Non-unital `C*`-algebra structure on `CuntzPimsner X`. -/
@[no_expose]
noncomputable instance instNonUnitalCStarAlgebra (X : CStarCorrespondence.{u}) :
    NonUnitalCStarAlgebra (CuntzPimsner X) :=
  inferInstanceAs (NonUnitalCStarAlgebra (UnivCStar X true))

/-- Spectral partial order on `CuntzPimsner X`. -/
@[no_expose]
noncomputable instance instPartialOrder (X : CStarCorrespondence.{u}) :
    PartialOrder (CuntzPimsner X) :=
  UnivCStar.instPartialOrder

/-- Spectral star-ordered ring structure on `CuntzPimsner X`. -/
noncomputable instance instStarOrderedRing (X : CStarCorrespondence.{u}) :
    StarOrderedRing (CuntzPimsner X) :=
  UnivCStar.instStarOrderedRing

private noncomputable def ofWord (X : CStarCorrespondence.{u}) :
    WordAlg X →⋆ₙₐ[ℂ] CuntzPimsner X :=
  UnivCStar.ofWord (X := X) (cov := true)

private lemma denseRange_ofWord (X : CStarCorrespondence.{u}) :
    DenseRange (ofWord X) :=
  UnivCStar.denseRange_ofWord (X := X) (cov := true)

@[elab_as_elim]
private lemma induction_on {X : CStarCorrespondence.{u}} {p : CuntzPimsner X → Prop}
    (x : CuntzPimsner X) (hp : IsClosed {y | p y})
    (ih : ∀ w : WordAlg X, p (ofWord X w)) : p x :=
  UnivCStar.induction_on (X := X) (cov := true) (p := p) x hp ih

/-- Universal covariant representation `(u_X, u_A) : Hom X (self (CuntzPimsner X))`. -/
noncomputable def universalRep (X : CStarCorrespondence.{u}) :
    CStarCorrespondence.Hom X (CStarCorrespondence.self (CuntzPimsner X)) :=
  UnivCStar.universalRep

/-- Canonical vector map `u_X : X.Carrier →ₗ[ℂ] CuntzPimsner X`. -/
noncomputable def repVec (X : CStarCorrespondence.{u}) : X.Carrier →ₗ[ℂ] CuntzPimsner X :=
  (universalRep X).mapVec

/-- Canonical coefficient map `u_A : X.Coeff →⋆ₙₐ[ℂ] CuntzPimsner X`. -/
noncomputable def repCoeff (X : CStarCorrespondence.{u}) : X.Coeff →⋆ₙₐ[ℂ] CuntzPimsner X :=
  (universalRep X).mapCoeff

@[simp, grind =] lemma universalRep_mapVec (X : CStarCorrespondence.{u}) (ξ : X.Carrier) :
    (universalRep X).mapVec ξ = repVec X ξ := by unfold repVec; rfl

@[simp, grind =] lemma universalRep_mapCoeff (X : CStarCorrespondence.{u}) (a : X.Coeff) :
    (universalRep X).mapCoeff a = repCoeff X a := by unfold repCoeff; rfl

/-- Universal lift `𝒪_{ψ, π} : CuntzPimsner X →⋆ₙₐ[ℂ] B` of a covariant representation
`f : Hom X (self B)`. -/
noncomputable def lift {X : CStarCorrespondence.{u}} {B : Type u} [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B]
    (f : CStarCorrespondence.Hom X (CStarCorrespondence.self B)) (hf : f.IsCovariant) :
    CuntzPimsner X →⋆ₙₐ[ℂ] B :=
  UnivCStar.lift (cov := true) f fun _ ↦ hf

@[simp, grind =] lemma lift_repVec {X : CStarCorrespondence.{u}} {B : Type u}
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (f : CStarCorrespondence.Hom X (CStarCorrespondence.self B)) (hf : f.IsCovariant)
    (ξ : X.Carrier) : lift f hf (repVec X ξ) = f.mapVec ξ :=
  (UnivCStar.lift_ofWord (cov := true) f (fun _ ↦ hf) (WordAlg.genVec ξ)).trans
    (WordAlg.evalStarHom_genVec f ξ)

@[simp, grind =] lemma lift_repCoeff {X : CStarCorrespondence.{u}} {B : Type u}
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (f : CStarCorrespondence.Hom X (CStarCorrespondence.self B)) (hf : f.IsCovariant)
    (a : X.Coeff) : lift f hf (repCoeff X a) = f.mapCoeff a :=
  (UnivCStar.lift_ofWord (cov := true) f (fun _ ↦ hf) (WordAlg.genCoeff a)).trans
    (WordAlg.evalStarHom_genCoeff f a)

/-- Uniqueness of `⋆`-homomorphisms out of `CuntzPimsner X` agreeing on `u_X` and `u_A`. -/
theorem hom_ext {X : CStarCorrespondence.{u}} {B : Type*} [NonUnitalCStarAlgebra B]
    {φ ψ : CuntzPimsner X →⋆ₙₐ[ℂ] B}
    (hvec : ∀ ξ : X.Carrier, φ (repVec X ξ) = ψ (repVec X ξ))
    (hcoeff : ∀ a : X.Coeff, φ (repCoeff X a) = ψ (repCoeff X a)) : φ = ψ :=
  UnivCStar.hom_ext (cov := true) hvec hcoeff

/-- Norm characterization of `CuntzPimsner X` as the supremum over all covariant
representations. -/
theorem norm_le_iff {X : CStarCorrespondence.{u}} {x : CuntzPimsner X} {c : ℝ} :
    ‖x‖ ≤ c ↔
      ∀ (B : Type u) [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
        (f : CStarCorrespondence.Hom X (CStarCorrespondence.self B)) (hf : f.IsCovariant),
          ‖lift f hf x‖ ≤ c := by
  refine ⟨fun h B _ _ _ f hf ↦ (NonUnitalStarAlgHom.norm_apply_le _ x).trans h, fun h ↦ ?_⟩
  exact (UnivCStar.norm_le_iff (X := X) (cov := true) (x := x) (c := c)).2
    fun B _ _ _ f hf ↦ h B f (hf rfl)

/-- Two elements of `CuntzPimsner X` are equal if they agree under every lift of a covariant
representation. -/
theorem eq_of_lift_eq {X : CStarCorrespondence.{u}} {x y : CuntzPimsner X}
    (h : ∀ (B : Type u) [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
      (f : CStarCorrespondence.Hom X (CStarCorrespondence.self B)) (hf : f.IsCovariant),
        lift f hf x = lift f hf y) : x = y :=
  UnivCStar.eq_of_lift_eq (cov := true) fun B _ _ _ f hf ↦ h B f (hf rfl)

/-- The universal representation `(u_X, u_A)` into `CuntzPimsner X` is covariant. -/
theorem universalRep_isCovariant (X : CStarCorrespondence.{u}) :
    (universalRep X).IsCovariant := by
  refine ⟨fun _ _ ↦ by rw [CStarCorrespondence.katsuraIdeal_self]; trivial, fun a ha ↦ ?_⟩
  ext y
  change repCoeff X a * y =
    ((universalRep X).compactMap ⟨X.leftAct a,
      mem_compactSubalgebra_iff.mpr (CStarCorrespondence.mem_katsuraIdeal_iff.mp ha).1⟩ :
      AdjointableEnd (CuntzPimsner X)ᵐᵒᵖ (CuntzPimsner X)) y
  refine eq_of_lift_eq fun B _ _ _ f hf ↦ ?_
  set Φ := lift f hf
  set K : compactSubalgebra X.Coeffᵐᵒᵖ X.Carrier :=
    ⟨X.leftAct a,
      mem_compactSubalgebra_iff.mpr (CStarCorrespondence.mem_katsuraIdeal_iff.mp ha).1⟩
  have hCLM_cp : Continuous (AdjointableMap.toContinuousLinearMap :
      AdjointableEnd (CuntzPimsner X)ᵐᵒᵖ (CuntzPimsner X) → _) :=
    AddMonoidHomClass.continuous_of_bound AdjointableMap.toContinuousLinearMapAddHom 1
      fun T ↦ by rw [one_mul]; rfl
  have hCLM_B : Continuous (AdjointableMap.toContinuousLinearMap :
      AdjointableEnd Bᵐᵒᵖ B → _) :=
    AddMonoidHomClass.continuous_of_bound AdjointableMap.toContinuousLinearMapAddHom 1
      fun T ↦ by rw [one_mul]; rfl
  have hinter : ∀ T : compactSubalgebra X.Coeffᵐᵒᵖ X.Carrier,
      Φ (((universalRep X).compactMap T :
          AdjointableEnd (CuntzPimsner X)ᵐᵒᵖ (CuntzPimsner X)) y) =
        ((f.compactMap T : AdjointableEnd Bᵐᵒᵖ B) (Φ y)) := by
    let φ₁ : compactSubalgebra X.Coeffᵐᵒᵖ X.Carrier →ₗ[ℂ] B :=
      { toFun := fun T ↦ Φ (((universalRep X).compactMap T :
          AdjointableEnd (CuntzPimsner X)ᵐᵒᵖ (CuntzPimsner X)) y)
        map_add' := fun _ _ ↦ by simp [map_add]
        map_smul' := fun _ _ ↦ by simp [map_smul] }
    let φ₂ : compactSubalgebra X.Coeffᵐᵒᵖ X.Carrier →ₗ[ℂ] B :=
      { toFun := fun T ↦ (f.compactMap T : AdjointableEnd Bᵐᵒᵖ B) (Φ y)
        map_add' := fun _ _ ↦ by simp [map_add]
        map_smul' := fun _ _ ↦ by simp [map_smul] }
    have hcont₁ : Continuous φ₁ :=
      (map_continuous Φ).comp
        ((ContinuousLinearMap.apply ℂ (CuntzPimsner X) y).continuous.comp
          (hCLM_cp.comp
            (continuous_subtype_val.comp (map_continuous (universalRep X).compactMap))))
    have hcont₂ : Continuous φ₂ :=
      (ContinuousLinearMap.apply ℂ B (Φ y)).continuous.comp
        (hCLM_B.comp
          (continuous_subtype_val.comp (map_continuous f.compactMap)))
    let s : Set (compactSubalgebra X.Coeffᵐᵒᵖ X.Carrier) :=
      {S | (S : AdjointableEnd X.Coeffᵐᵒᵖ X.Carrier) ∈ finiteRankSubmodule X.Coeffᵐᵒᵖ X.Carrier}
    have memC : ∀ {S : AdjointableEnd X.Coeffᵐᵒᵖ X.Carrier},
        S ∈ Submodule.span ℂ (Set.range fun p : X.Carrier × X.Carrier ↦
          AdjointableMap.rankOne X.Coeffᵐᵒᵖ p.1 p.2) →
        S ∈ compactSubalgebra X.Coeffᵐᵒᵖ X.Carrier :=
      fun hS ↦
        mem_compactSubalgebra_iff.mpr (finiteRank_le_compactIdeal (mem_finiteRankIdeal.mpr hS))
    have hfin : ∀ S ∈ s, φ₁ S = φ₂ S := by
      rintro ⟨S, _⟩ hS
      change S ∈ Submodule.span ℂ (Set.range fun p : X.Carrier × X.Carrier ↦
        AdjointableMap.rankOne X.Coeffᵐᵒᵖ p.1 p.2) at hS
      induction hS using Submodule.span_induction with
      | mem _ hp =>
        obtain ⟨⟨ξ, η⟩, rfl⟩ := hp
        change Φ (((universalRep X).compactMap ⟨AdjointableMap.rankOne X.Coeffᵐᵒᵖ ξ η, _⟩ :
            AdjointableEnd (CuntzPimsner X)ᵐᵒᵖ (CuntzPimsner X)) y) =
          (f.compactMap ⟨AdjointableMap.rankOne X.Coeffᵐᵒᵖ ξ η, _⟩ : AdjointableEnd Bᵐᵒᵖ B) (Φ y)
        rw [(universalRep X).compactMap_rankOne, f.compactMap_rankOne,
          AdjointableMap.rankOne_apply, AdjointableMap.rankOne_apply]
        change Φ (inner (CuntzPimsner X)ᵐᵒᵖ (repVec X η) y • repVec X ξ) =
          inner Bᵐᵒᵖ (f.mapVec η) (Φ y) • f.mapVec ξ
        rw [← op_unop (inner (CuntzPimsner X)ᵐᵒᵖ (repVec X η) y),
          ← op_unop (inner Bᵐᵒᵖ (f.mapVec η) (Φ y)),
          CStarModule.unop_inner_mulOpposite, CStarModule.unop_inner_mulOpposite]
        change Φ (repVec X ξ * (star (repVec X η) * y)) =
          f.mapVec ξ * (star (f.mapVec η) * Φ y)
        simp only [Φ, map_mul, map_star, lift_repVec]
      | zero => change φ₁ 0 = φ₂ 0; simp [φ₁, φ₂]
      | add S₁ S₂ h₁ h₂ ih₁ ih₂ =>
        change φ₁ (⟨S₁, memC h₁⟩ + ⟨S₂, memC h₂⟩) = φ₂ (⟨S₁, memC h₁⟩ + ⟨S₂, memC h₂⟩)
        rw [map_add, map_add, ih₁, ih₂]
      | smul c S hS ih =>
        change φ₁ (c • ⟨S, memC hS⟩) = φ₂ (c • ⟨S, memC hS⟩)
        rw [map_smul, map_smul, ih]
    intro T
    have hmem : T ∈ closure s := by
      rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
      have himg : ((Subtype.val : compactSubalgebra X.Coeffᵐᵒᵖ X.Carrier → _) '' s) =
          (finiteRankSubmodule X.Coeffᵐᵒᵖ X.Carrier : Set _) := by
        ext S
        exact ⟨fun ⟨_, hS, hEq⟩ ↦ hEq ▸ hS, fun hS ↦ ⟨⟨S, memC hS⟩, hS, rfl⟩⟩
      change (T : AdjointableEnd X.Coeffᵐᵒᵖ X.Carrier) ∈ closure (Subtype.val '' s)
      rw [himg]
      exact mem_compactIdeal_iff.mp (mem_compactSubalgebra_iff.mp T.2)
    exact (isClosed_eq hcont₁ hcont₂).closure_subset_iff.mpr hfin hmem
  rw [map_mul, lift_repCoeff f hf a, hinter K, ← hf.map_leftAct_eq_compactMap a ha]
  rfl

end CuntzPimsner

/-- Canonical quotient `⋆`-homomorphism `𝒯_X →⋆ₙₐ[ℂ] 𝒪_X` sending `(t_X, t_A)` to `(u_X, u_A)`. -/
noncomputable def ToeplitzPimsner.toCuntzPimsner (X : CStarCorrespondence.{u}) :
    ToeplitzPimsner X →⋆ₙₐ[ℂ] CuntzPimsner X :=
  ToeplitzPimsner.lift (CuntzPimsner.universalRep X)

@[simp, grind =] lemma ToeplitzPimsner.toCuntzPimsner_repVec (X : CStarCorrespondence.{u})
    (ξ : X.Carrier) : toCuntzPimsner X (repVec X ξ) = CuntzPimsner.repVec X ξ :=
  ToeplitzPimsner.lift_repVec (CuntzPimsner.universalRep X) ξ

@[simp, grind =] lemma ToeplitzPimsner.toCuntzPimsner_repCoeff (X : CStarCorrespondence.{u})
    (a : X.Coeff) : toCuntzPimsner X (repCoeff X a) = CuntzPimsner.repCoeff X a :=
  ToeplitzPimsner.lift_repCoeff (CuntzPimsner.universalRep X) a

/-! ### Functoriality, Gauge Action, and `Corr*_cov ⥤ C*_𝕋` -/

namespace CuntzPimsner

/-- Induced `⋆`-homomorphism `𝒪_X →⋆ₙₐ[ℂ] 𝒪_Y` associated to a covariant correspondence morphism
`f : Hom X Y`. -/
noncomputable def mapAlg {X Y : CStarCorrespondence.{u}}
    (f : CStarCorrespondence.Hom X Y) (hf : f.IsCovariant) :
    CuntzPimsner X →⋆ₙₐ[ℂ] CuntzPimsner Y :=
  lift ((universalRep Y).comp f) ((universalRep_isCovariant Y).comp hf)

@[simp, grind =] lemma mapAlg_repVec {X Y : CStarCorrespondence.{u}}
    (f : CStarCorrespondence.Hom X Y) (hf : f.IsCovariant) (ξ : X.Carrier) :
    mapAlg f hf (repVec X ξ) = repVec Y (f.mapVec ξ) :=
  lift_repVec ((universalRep Y).comp f) ((universalRep_isCovariant Y).comp hf) ξ

@[simp, grind =] lemma mapAlg_repCoeff {X Y : CStarCorrespondence.{u}}
    (f : CStarCorrespondence.Hom X Y) (hf : f.IsCovariant) (a : X.Coeff) :
    mapAlg f hf (repCoeff X a) = repCoeff Y (f.mapCoeff a) :=
  lift_repCoeff ((universalRep Y).comp f) ((universalRep_isCovariant Y).comp hf) a

@[simp, grind =] lemma mapAlg_id (X : CStarCorrespondence.{u}) :
    mapAlg (CStarCorrespondence.Hom.id X) (CStarCorrespondence.Hom.IsCovariant.id X) =
      NonUnitalStarAlgHom.id ℂ (CuntzPimsner X) :=
  hom_ext (fun ξ ↦ (mapAlg_repVec _ _ ξ).trans rfl)
    (fun a ↦ (mapAlg_repCoeff _ _ a).trans rfl)

@[simp, grind =] lemma mapAlg_comp {X Y Z : CStarCorrespondence.{u}}
    {g : CStarCorrespondence.Hom Y Z} {f : CStarCorrespondence.Hom X Y}
    (hg : g.IsCovariant) (hf : f.IsCovariant) :
    mapAlg (g.comp f) (hg.comp hf) = (mapAlg g hg).comp (mapAlg f hf) :=
  hom_ext
    (fun ξ ↦ (mapAlg_repVec (g.comp f) (hg.comp hf) ξ).trans
      ((mapAlg_repVec g hg (f.mapVec ξ)).symm.trans
        (congrArg (mapAlg g hg) (mapAlg_repVec f hf ξ).symm)))
    (fun a ↦ (mapAlg_repCoeff (g.comp f) (hg.comp hf) a).trans
      ((mapAlg_repCoeff g hg (f.mapCoeff a)).symm.trans
        (congrArg (mapAlg g hg) (mapAlg_repCoeff f hf a).symm)))

private lemma circle_star_mul_self (z : Circle) : star (z : ℂ) * (z : ℂ) = 1 := by
  have h : star (z : ℂ) = ↑z⁻¹ := by
    rw [Complex.star_def, Circle.coe_inv_eq_conj]
  rw [h, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]

private def gaugeCorrHom (X : CStarCorrespondence.{u}) (z : Circle) :
    CStarCorrespondence.Hom X X where
  mapVec := (z : ℂ) • LinearMap.id
  mapCoeff := NonUnitalStarAlgHom.id ℂ X.Coeff
  map_leftAct a ξ := by simp
  map_inner ξ η := by
    simp only [NonUnitalStarAlgHom.coe_id, id_eq, LinearMap.smul_apply, LinearMap.id_apply,
      CStarCorrespondence.rightInner_smul_right_complex,
      CStarCorrespondence.rightInner_smul_left_complex, smul_smul]
    rw [mul_comm (z : ℂ), circle_star_mul_self, one_smul]

private lemma gaugeCorrHom_isCovariant (X : CStarCorrespondence.{u}) (z : Circle) :
    (gaugeCorrHom X z).IsCovariant := by
  have hcomp : (gaugeCorrHom X z).compactMap =
      NonUnitalStarAlgHom.id ℂ (compactSubalgebra X.Coeffᵐᵒᵖ X.Carrier) :=
    compactSubalgebra_hom_ext_rankOne fun ξ η ↦ Subtype.ext (by
      rw [(gaugeCorrHom X z).compactMap_rankOne]
      change AdjointableMap.rankOne X.Coeffᵐᵒᵖ ((z : ℂ) • ξ) ((z : ℂ) • η) =
        AdjointableMap.rankOne X.Coeffᵐᵒᵖ ξ η
      rw [AdjointableMap.rankOne_smul_left, AdjointableMap.rankOne_smul_right, smul_smul,
        mul_comm (z : ℂ), circle_star_mul_self, one_smul])
  exact ⟨fun _ ha ↦ ha, fun a _ ↦ by rw [hcomp]; rfl⟩

private noncomputable def gaugeAutEquiv (X : CStarCorrespondence.{u}) (z : Circle) :
    CuntzPimsner X ≃⋆ₐ[ℂ] CuntzPimsner X :=
  let fwd := mapAlg (gaugeCorrHom X z) (gaugeCorrHom_isCovariant X z)
  let inv := mapAlg (gaugeCorrHom X z⁻¹) (gaugeCorrHom_isCovariant X z⁻¹)
  have hleft : inv.comp fwd = NonUnitalStarAlgHom.id ℂ (CuntzPimsner X) :=
    hom_ext (fun ξ ↦ by simp [fwd, inv, gaugeCorrHom, smul_smul])
      (fun a ↦ by simp [fwd, inv, gaugeCorrHom])
  have hright : fwd.comp inv = NonUnitalStarAlgHom.id ℂ (CuntzPimsner X) :=
    hom_ext (fun ξ ↦ by simp [fwd, inv, gaugeCorrHom, smul_smul])
      (fun a ↦ by simp [fwd, inv, gaugeCorrHom])
  { toFun := fwd
    invFun := inv
    left_inv := DFunLike.congr_fun hleft
    right_inv := DFunLike.congr_fun hright
    map_mul' := map_mul fwd
    map_add' := map_add fwd
    map_smul' := map_smul fwd
    map_star' := map_star fwd }

private lemma gaugeAutEquiv_repVec (X : CStarCorrespondence.{u}) (z : Circle) (ξ : X.Carrier) :
    gaugeAutEquiv X z (repVec X ξ) = (z : ℂ) • repVec X ξ := by
  change mapAlg (gaugeCorrHom X z) (gaugeCorrHom_isCovariant X z) (repVec X ξ) = _
  simp [gaugeCorrHom]

private lemma gaugeAutEquiv_repCoeff (X : CStarCorrespondence.{u}) (z : Circle) (a : X.Coeff) :
    gaugeAutEquiv X z (repCoeff X a) = repCoeff X a := by
  change mapAlg (gaugeCorrHom X z) (gaugeCorrHom_isCovariant X z) (repCoeff X a) = _
  simp [gaugeCorrHom]

private lemma continuous_gaugeAutEquiv_word (X : CStarCorrespondence.{u}) (w : WordAlg X) :
    Continuous (fun z : Circle ↦ gaugeAutEquiv X z (ofWord X w)) := by
  refine WordAlg.induction_on (motive := fun u ↦ Continuous (fun z : Circle ↦
      gaugeAutEquiv X z (ofWord X u))) w
    (by
      have h : (fun z : Circle ↦ gaugeAutEquiv X z (ofWord X 0)) =
          fun _ : Circle ↦ (0 : CuntzPimsner X) :=
        funext fun z ↦ by rw [map_zero, map_zero]
      rw [h]; exact continuous_const)
    (fun ξ ↦ by
      have h : (fun z : Circle ↦ gaugeAutEquiv X z (ofWord X (WordAlg.genVec ξ))) =
          fun z : Circle ↦ (z : ℂ) • repVec X ξ :=
        funext fun z ↦ gaugeAutEquiv_repVec X z ξ
      rw [h]; exact continuous_subtype_val.smul continuous_const)
    (fun ξ ↦ by
      have h : (fun z : Circle ↦ gaugeAutEquiv X z (ofWord X (star (WordAlg.genVec ξ)))) =
          fun z : Circle ↦ star ((z : ℂ) • repVec X ξ) := funext fun z ↦ by
        rw [map_star, map_star]; exact congrArg star (gaugeAutEquiv_repVec X z ξ)
      rw [h]; exact continuous_star.comp (continuous_subtype_val.smul continuous_const))
    (fun a ↦ by
      have h : (fun z : Circle ↦ gaugeAutEquiv X z (ofWord X (WordAlg.genCoeff a))) =
          fun _ : Circle ↦ repCoeff X a :=
        funext fun z ↦ gaugeAutEquiv_repCoeff X z a
      rw [h]; exact continuous_const)
    (fun u v h₁ h₂ ↦ by
      have h : (fun z : Circle ↦ gaugeAutEquiv X z (ofWord X (u + v))) =
          fun z : Circle ↦ gaugeAutEquiv X z (ofWord X u) + gaugeAutEquiv X z (ofWord X v) :=
        funext fun z ↦ by rw [map_add, map_add]
      rw [h]; exact h₁.add h₂)
    (fun u v h₁ h₂ ↦ by
      have h : (fun z : Circle ↦ gaugeAutEquiv X z (ofWord X (u * v))) =
          fun z : Circle ↦ gaugeAutEquiv X z (ofWord X u) * gaugeAutEquiv X z (ofWord X v) :=
        funext fun z ↦ by rw [map_mul, map_mul]
      rw [h]; exact h₁.mul h₂)
    (fun c u ih ↦ by
      have h : (fun z : Circle ↦ gaugeAutEquiv X z (ofWord X (c • u))) =
          fun z : Circle ↦ c • gaugeAutEquiv X z (ofWord X u) :=
        funext fun z ↦ by rw [map_smul, map_smul]
      rw [h]; exact (continuous_const : Continuous fun _ : Circle ↦ c).smul ih)

/-- The point-norm continuous gauge action `α : Circle → Aut(𝒪_X)` on `CuntzPimsner X`,
characterized by `α_z(u_X(ξ)) = z • u_X(ξ)` and `α_z(u_A(a)) = u_A(a)`. -/
noncomputable def gaugeAction (X : CStarCorrespondence.{u}) :
    TauCeti.CStarAction Circle (CuntzPimsner X) where
  toMonoidHom :=
    { toFun := gaugeAutEquiv X
      map_one' := StarAlgEquiv.ext fun x ↦
        DFunLike.congr_fun
          (hom_ext (fun ξ ↦ by
              change gaugeAutEquiv X 1 (repVec X ξ) = repVec X ξ
              rw [gaugeAutEquiv_repVec, Circle.coe_one, one_smul])
            (fun a ↦ by
              change gaugeAutEquiv X 1 (repCoeff X a) = repCoeff X a
              exact gaugeAutEquiv_repCoeff X 1 a) :
            (gaugeAutEquiv X 1).toNonUnitalStarAlgHom =
              NonUnitalStarAlgHom.id ℂ (CuntzPimsner X)) x
      map_mul' := fun z₁ z₂ ↦ StarAlgEquiv.ext fun x ↦
        DFunLike.congr_fun
          (hom_ext (fun ξ ↦ by
              change gaugeAutEquiv X (z₁ * z₂) (repVec X ξ) =
                gaugeAutEquiv X z₁ (gaugeAutEquiv X z₂ (repVec X ξ))
              rw [gaugeAutEquiv_repVec, gaugeAutEquiv_repVec, map_smul, gaugeAutEquiv_repVec,
                Circle.coe_mul, smul_smul, mul_comm])
            (fun a ↦ by
              change gaugeAutEquiv X (z₁ * z₂) (repCoeff X a) =
                gaugeAutEquiv X z₁ (gaugeAutEquiv X z₂ (repCoeff X a))
              rw [gaugeAutEquiv_repCoeff, gaugeAutEquiv_repCoeff, gaugeAutEquiv_repCoeff]) :
            (gaugeAutEquiv X (z₁ * z₂)).toNonUnitalStarAlgHom =
              (gaugeAutEquiv X z₁).toNonUnitalStarAlgHom.comp
                (gaugeAutEquiv X z₂).toNonUnitalStarAlgHom) x }
  continuous_orbit x := by
    rw [Metric.continuous_iff]; intro z₀ ε hε
    obtain ⟨w, hw⟩ := (denseRange_ofWord X).exists_dist_lt x (by linarith : 0 < ε / 3)
    set y : CuntzPimsner X := ofWord X w
    obtain ⟨δ, hδ, hcont⟩ := Metric.continuous_iff.mp (continuous_gaugeAutEquiv_word X w) z₀ (ε / 3)
      (by linarith)
    refine ⟨δ, hδ, fun z hz ↦ ?_⟩
    have h1 : dist (gaugeAutEquiv X z x) (gaugeAutEquiv X z y) < ε / 3 := by
      rw [(StarAlgEquiv.isometry (gaugeAutEquiv X z)).dist_eq]; exact hw
    have h2 : dist (gaugeAutEquiv X z y) (gaugeAutEquiv X z₀ y) < ε / 3 := hcont z hz
    have h3 : dist (gaugeAutEquiv X z₀ y) (gaugeAutEquiv X z₀ x) < ε / 3 := by
      rw [(StarAlgEquiv.isometry (gaugeAutEquiv X z₀)).dist_eq, dist_comm]; exact hw
    calc dist (gaugeAutEquiv X z x) (gaugeAutEquiv X z₀ x)
        ≤ dist (gaugeAutEquiv X z x) (gaugeAutEquiv X z y) +
            dist (gaugeAutEquiv X z y) (gaugeAutEquiv X z₀ y) +
            dist (gaugeAutEquiv X z₀ y) (gaugeAutEquiv X z₀ x) :=
          dist_triangle4 _ _ _ _
      _ < ε := by linarith

@[simp, grind =] lemma gaugeAction_repVec (X : CStarCorrespondence.{u}) (z : Circle)
    (ξ : X.Carrier) : gaugeAction X z (repVec X ξ) = (z : ℂ) • repVec X ξ :=
  gaugeAutEquiv_repVec X z ξ

@[simp, grind =] lemma gaugeAction_repCoeff (X : CStarCorrespondence.{u}) (z : Circle)
    (a : X.Coeff) : gaugeAction X z (repCoeff X a) = repCoeff X a :=
  gaugeAutEquiv_repCoeff X z a

/-- Every induced `⋆`-homomorphism `mapAlg f hf` is equivariant for the gauge actions. -/
theorem isEquivariant_mapAlg {X Y : CStarCorrespondence.{u}}
    (f : CStarCorrespondence.Hom X Y) (hf : f.IsCovariant) :
    (gaugeAction X).IsEquivariant (gaugeAction Y) (mapAlg f hf) := by
  rw [TauCeti.CStarAction.isEquivariant_iff]
  intro z x
  exact DFunLike.congr_fun (hom_ext (fun ξ ↦ by simp) (fun a ↦ by simp) :
    (mapAlg f hf).comp (gaugeAction X z).toNonUnitalStarAlgHom =
      (gaugeAction Y z).toNonUnitalStarAlgHom.comp (mapAlg f hf)) x

/-- The Cuntz–Pimsner algebra `𝒪_X` equipped with its gauge action as an object of
`CircleCStarAlgCat`. -/
@[expose]
noncomputable def circleObj (X : CStarCorrespondence.Cov.{u}) : CircleCStarAlgCat.{u} where
  Carrier := CuntzPimsner X.toCorrespondence
  action := gaugeAction X.toCorrespondence

@[simp, grind =] lemma circleObj_carrier (X : CStarCorrespondence.Cov.{u}) :
    (circleObj X).Carrier = CuntzPimsner X.toCorrespondence := by unfold circleObj; rfl

@[simp, grind =] lemma circleObj_action (X : CStarCorrespondence.Cov.{u}) :
    (circleObj X).action = gaugeAction X.toCorrespondence := by unfold circleObj; rfl

/-- The gauge-equivariant `⋆`-homomorphism `𝒪_X ⟶ 𝒪_Y` induced by a covariant correspondence
morphism `f : X ⟶ Y`. -/
@[expose]
noncomputable def map {X Y : CStarCorrespondence.Cov.{u}} (f : X ⟶ Y) :
    circleObj X ⟶ circleObj Y where
  toStarAlgHom := mapAlg f.toHom f.isCovariant
  equivariant := isEquivariant_mapAlg f.toHom f.isCovariant

@[simp, grind =] lemma map_toStarAlgHom {X Y : CStarCorrespondence.Cov.{u}} (f : X ⟶ Y) :
    (map f).toStarAlgHom = mapAlg f.toHom f.isCovariant := by unfold map; rfl

@[grind =] lemma map_repVec {X Y : CStarCorrespondence.Cov.{u}} (f : X ⟶ Y)
    (ξ : X.toCorrespondence.Carrier) :
    (map f).toStarAlgHom (repVec X.toCorrespondence ξ) =
      repVec Y.toCorrespondence (f.toHom.mapVec ξ) :=
  mapAlg_repVec f.toHom f.isCovariant ξ

@[grind =] lemma map_repCoeff {X Y : CStarCorrespondence.Cov.{u}} (f : X ⟶ Y)
    (a : X.toCorrespondence.Coeff) :
    (map f).toStarAlgHom (repCoeff X.toCorrespondence a) =
      repCoeff Y.toCorrespondence (f.toHom.mapCoeff a) :=
  mapAlg_repCoeff f.toHom f.isCovariant a

/-- Uniqueness of the gauge-equivariant `⋆`-homomorphism `𝒪_X ⟶ 𝒪_Y` intertwining the universal
covariant representations. -/
theorem map_unique {X Y : CStarCorrespondence.Cov.{u}} (f : X ⟶ Y)
    {Ψ : circleObj X ⟶ circleObj Y}
    (hvec : ∀ ξ : X.toCorrespondence.Carrier,
      Ψ.toStarAlgHom (repVec X.toCorrespondence ξ) =
        repVec Y.toCorrespondence (f.toHom.mapVec ξ))
    (hcoeff : ∀ a : X.toCorrespondence.Coeff,
      Ψ.toStarAlgHom (repCoeff X.toCorrespondence a) =
        repCoeff Y.toCorrespondence (f.toHom.mapCoeff a)) : Ψ = map f :=
  CircleCStarAlgCat.Hom.ext (hom_ext (X := X.toCorrespondence)
    (fun ξ ↦ (hvec ξ).trans (map_repVec f ξ).symm)
    (fun a ↦ (hcoeff a).trans (map_repCoeff f a).symm))

@[simp, grind =] lemma map_id (X : CStarCorrespondence.Cov.{u}) :
    map (𝟙 X) = 𝟙 (circleObj X) :=
  CircleCStarAlgCat.Hom.ext (mapAlg_id X.toCorrespondence)

@[simp, grind =] lemma map_comp {X Y Z : CStarCorrespondence.Cov.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) : map (f ≫ g) = map f ≫ map g :=
  CircleCStarAlgCat.Hom.ext (mapAlg_comp g.isCovariant f.isCovariant)

/-- The covariant Cuntz–Pimsner functor `Corr*_cov ⥤ C*_𝕋`. -/
@[expose]
noncomputable def functor : CStarCorrespondence.Cov.{u} ⥤ CircleCStarAlgCat.{u} where
  obj := circleObj
  map := map
  map_id := map_id
  map_comp := map_comp

@[simp, grind =] lemma functor_obj (X : CStarCorrespondence.Cov.{u}) :
    functor.obj X = circleObj X := by unfold functor; rfl

@[simp, grind =] lemma functor_map {X Y : CStarCorrespondence.Cov.{u}} (f : X ⟶ Y) :
    functor.map f = map f := by unfold functor; rfl

/-! ### Unitality of `CuntzPimsner X` -/

section Unitality

private lemma star_eq_self_of_isUnit {A : Type*} [NonUnitalRing A] [StarRing A] {e : A}
    (he_mul : ∀ a : A, e * a = a) : star e = e := by
  have h1 : e * star e = star e := he_mul (star e)
  have h2 : star (e * star e) = e * star e := by rw [star_mul, star_star]
  calc star e = e * star e := h1.symm
    _ = star (e * star e) := h2.symm
    _ = e := by rw [h1, star_star]

private lemma op_smul_eq_self_of_isUnit {X : CStarCorrespondence.{u}} {e : X.Coeff}
    (he_mul : ∀ a : X.Coeff, e * a = a) (hmul_e : ∀ a : X.Coeff, a * e = a) (ξ : X.Carrier) :
    op e • ξ = ξ := by
  have hstar : star e = e := star_eq_self_of_isUnit he_mul
  rw [← sub_eq_zero, ← CStarCorrespondence.rightInner_self_eq_zero_iff (X := X)]
  simp [hstar, he_mul, hmul_e]

/-- If `e : X.Coeff` is a two-sided multiplicative identity of `X.Coeff` acting as the identity on
the left of `X.Carrier`, then `repCoeff X e` is a left multiplicative identity of
`CuntzPimsner X`. -/
theorem repCoeff_mul_of_isUnit {X : CStarCorrespondence.{u}} {e : X.Coeff}
    (he_mul : ∀ a : X.Coeff, e * a = a) (hmul_e : ∀ a : X.Coeff, a * e = a)
    (hleft : ∀ ξ : X.Carrier, X.leftAct e ξ = ξ) (x : CuntzPimsner X) :
    repCoeff X e * x = x := by
  have hstar : star e = e := star_eq_self_of_isUnit he_mul
  refine induction_on (p := fun y : CuntzPimsner X ↦ repCoeff X e * y = y) x
    (isClosed_eq (continuous_const.mul continuous_id) continuous_id) fun w ↦ ?_
  refine WordAlg.induction_on (motive := fun u ↦ repCoeff X e * ofWord X u = ofWord X u) w
    (by simp [map_zero])
    (fun ξ ↦ by
      have hl : repVec X (X.leftAct e ξ) = repCoeff X e * repVec X ξ :=
        (universalRep X).map_leftAct e ξ
      rw [hleft ξ] at hl
      exact hl.symm)
    (fun ξ ↦ by
      rw [map_star]
      change repCoeff X e * star (repVec X ξ) = star (repVec X ξ)
      have hright : repVec X ξ * repCoeff X e = repVec X ξ := by
        have hr : repVec X (op e • ξ) = repVec X ξ * repCoeff X e :=
          (universalRep X).map_right_smul e ξ
        rw [op_smul_eq_self_of_isUnit he_mul hmul_e ξ] at hr; exact hr.symm
      calc repCoeff X e * star (repVec X ξ)
          = star (repCoeff X e) * star (repVec X ξ) := by
              rw [← map_star (repCoeff X) e, hstar]
        _ = star (repVec X ξ * repCoeff X e) := (star_mul _ _).symm
        _ = star (repVec X ξ) := by rw [hright])
    (fun a ↦ by
      change repCoeff X e * repCoeff X a = repCoeff X a
      rw [← map_mul, he_mul])
    (fun _ _ h₁ h₂ ↦ by rw [map_add, mul_add, h₁, h₂])
    (fun _ _ h₁ _ ↦ by rw [map_mul, ← mul_assoc, h₁])
    (fun c _ h ↦ by rw [map_smul, mul_smul_comm, h])

/-- If `e : X.Coeff` is a two-sided multiplicative identity of `X.Coeff` acting as the identity on
the left of `X.Carrier`, then `repCoeff X e` is a right multiplicative identity of
`CuntzPimsner X`. -/
theorem mul_repCoeff_of_isUnit {X : CStarCorrespondence.{u}} {e : X.Coeff}
    (he_mul : ∀ a : X.Coeff, e * a = a) (hmul_e : ∀ a : X.Coeff, a * e = a)
    (hleft : ∀ ξ : X.Carrier, X.leftAct e ξ = ξ) (x : CuntzPimsner X) :
    x * repCoeff X e = x := by
  have hstar : star e = e := star_eq_self_of_isUnit he_mul
  calc x * repCoeff X e
      = star (star x) * star (repCoeff X e) := by rw [star_star, ← map_star, hstar]
    _ = star (repCoeff X e * star x) := (star_mul _ _).symm
    _ = x := by rw [repCoeff_mul_of_isUnit he_mul hmul_e hleft, star_star]

/-- Unital `C*`-algebra structure on `CuntzPimsner X` with unit `repCoeff X e`, given a two-sided
unit `e : X.Coeff` acting as the identity on the left of `X.Carrier`. -/
@[expose, instance_reducible]
noncomputable def cstarAlgebraOfUnit {X : CStarCorrespondence.{u}} (e : X.Coeff)
    (he_mul : ∀ a : X.Coeff, e * a = a) (hmul_e : ∀ a : X.Coeff, a * e = a)
    (hleft : ∀ ξ : X.Carrier, X.leftAct e ξ = ξ) :
    _root_.CStarAlgebra (CuntzPimsner X) :=
  let _ : NormedRing (CuntzPimsner X) :=
    { __ := (inferInstance : NonUnitalNormedRing (CuntzPimsner X))
      one := repCoeff X e
      one_mul := repCoeff_mul_of_isUnit he_mul hmul_e hleft
      mul_one := mul_repCoeff_of_isUnit he_mul hmul_e hleft }
  { algebraMap :=
      { toFun := fun c ↦ c • repCoeff X e
        map_one' := one_smul ℂ _
        map_mul' := fun c₁ c₂ ↦ by
          rw [smul_mul_smul_comm, repCoeff_mul_of_isUnit he_mul hmul_e hleft]
        map_zero' := zero_smul ℂ _
        map_add' := fun c₁ c₂ ↦ add_smul c₁ c₂ _ }
    commutes' := fun c x ↦ by
      change (c • repCoeff X e) * x = x * (c • repCoeff X e)
      rw [smul_mul_assoc, mul_smul_comm, repCoeff_mul_of_isUnit he_mul hmul_e hleft,
        mul_repCoeff_of_isUnit he_mul hmul_e hleft]
    smul_def' := fun c x ↦ by
      change c • x = (c • repCoeff X e) * x
      rw [smul_mul_assoc, repCoeff_mul_of_isUnit he_mul hmul_e hleft]
    norm_smul_le := norm_smul_le }

/-- If a covariant morphism `f : X ⟶ Y` maps `eX` to `eY` on coefficients, then `CuntzPimsner.map f`
maps `u_A(eX)` to `u_B(eY)`. -/
theorem map_repCoeff_eq {X Y : CStarCorrespondence.Cov.{u}} (f : X ⟶ Y)
    {eX : X.toCorrespondence.Coeff} {eY : Y.toCorrespondence.Coeff}
    (he : f.toHom.mapCoeff eX = eY) :
    (map f).toStarAlgHom (repCoeff X.toCorrespondence eX) = repCoeff Y.toCorrespondence eY := by
  rw [map_repCoeff, he]

end Unitality

/-! ### Non-Vacuity Witnesses -/

section Witnesses

/-- Non-vacuity witness: `CuntzPimsner (self ℂ)` is nontrivial. -/
theorem nontrivial_self_complex : Nontrivial (CuntzPimsner (CStarCorrespondence.self ℂ)) := by
  refine ⟨⟨repCoeff (CStarCorrespondence.self ℂ) 1, 0, fun h ↦ ?_⟩⟩
  let Φ := lift (CStarCorrespondence.Hom.id (CStarCorrespondence.self ℂ))
    (CStarCorrespondence.Hom.IsCovariant.id _)
  have h1 : Φ (repCoeff (CStarCorrespondence.self ℂ) 1) = Φ 0 := congrArg Φ h
  rw [lift_repCoeff, map_zero] at h1
  exact one_ne_zero h1

/-- Non-vacuity witness: the gauge action on `CuntzPimsner (self ℂ)` acts nontrivially. -/
theorem exists_gaugeAction_ne_self_complex :
    ∃ (z : Circle) (x : CuntzPimsner (CStarCorrespondence.self ℂ)),
      gaugeAction (CStarCorrespondence.self ℂ) z x ≠ x := by
  refine ⟨-1, repVec (CStarCorrespondence.self ℂ) 1, fun h ↦ ?_⟩
  rw [gaugeAction_repVec, Circle.coe_neg, Circle.coe_one, neg_one_smul] at h
  let Φ := lift (CStarCorrespondence.Hom.id (CStarCorrespondence.self ℂ))
    (CStarCorrespondence.Hom.IsCovariant.id _)
  have h1 := congrArg Φ h
  rw [map_neg, lift_repVec] at h1
  change -(1 : ℂ) = 1 at h1
  norm_num at h1

end Witnesses

end CuntzPimsner

/-- Non-vacuity witness: `ToeplitzPimsner (self ℂ)` is nontrivial. -/
theorem ToeplitzPimsner.nontrivial_self_complex :
    Nontrivial (ToeplitzPimsner (CStarCorrespondence.self ℂ)) := by
  refine ⟨⟨repCoeff (CStarCorrespondence.self ℂ) 1, 0, fun h ↦ ?_⟩⟩
  let Φ := lift (CStarCorrespondence.Hom.id (CStarCorrespondence.self ℂ))
  have h1 : Φ (repCoeff (CStarCorrespondence.self ℂ) 1) = Φ 0 := congrArg Φ h
  rw [lift_repCoeff, map_zero] at h1
  exact one_ne_zero h1

end PaperLib.CStarAlgebra
