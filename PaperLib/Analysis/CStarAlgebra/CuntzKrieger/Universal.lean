module

public import PaperLib.Analysis.CStarAlgebra.CuntzKrieger.Basic

import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.Normed.Module.Seminorm.Basic
import TauCeti.Analysis.CStarAlgebra.Completion
import TauCeti.Analysis.CStarAlgebra.Quotient

/-!
# Universal Cuntz–Krieger and Cuntz $C^*$-Algebras and Circle Gauge Actions

This module constructs the universal unital Cuntz–Krieger $C^*$-algebra
`PaperLib.CuntzKrieger.CuntzKriegerAlgebra.{u} A` ($\mathcal{O}_A$) associated to any square matrix
`A : Matrix (Fin k) (Fin k) ℕ` by equipping the free unital `ℂ`-`⋆`-algebra on `k` generators with
the supremum `C*`-seminorm over all Cuntz–Krieger `A`-families in `Type u` and passing to the
Hausdorff uniform completion. Specializing to `allOnesMatrix n` defines the universal Cuntz
$C^*$-algebra `PaperLib.CuntzKrieger.CuntzAlgebra.{u} n` ($\mathcal{O}_n$).

## Main declarations

* `PaperLib.CuntzKrieger.CuntzKriegerAlgebra`, `PaperLib.CuntzKrieger.CuntzKriegerAlgebra.gen`,
  `PaperLib.CuntzKrieger.CuntzKriegerAlgebra.isCuntzKriegerFamily_gen`,
  `PaperLib.CuntzKrieger.CuntzKriegerAlgebra.adjoin_gen_topologicalClosure`,
  `PaperLib.CuntzKrieger.CuntzKriegerAlgebra.lift`,
  `PaperLib.CuntzKrieger.CuntzKriegerAlgebra.lift_gen`,
  `PaperLib.CuntzKrieger.CuntzKriegerAlgebra.hom_ext`,
  `PaperLib.CuntzKrieger.CuntzKriegerAlgebra.norm_le_iff`,
  `PaperLib.CuntzKrieger.CuntzKriegerAlgebra.eq_of_lift_eq`,
  `PaperLib.CuntzKrieger.CuntzKriegerAlgebra.lift_mem_adjoin_topologicalClosure`,
  `PaperLib.CuntzKrieger.CuntzKriegerAlgebra.liftToAdjoin`,
  `PaperLib.CuntzKrieger.CuntzKriegerAlgebra.surjective_liftToAdjoin`,
  `PaperLib.CuntzKrieger.CuntzKriegerAlgebra.gaugeAut`,
  `PaperLib.CuntzKrieger.CuntzKriegerAlgebra.continuous_gaugeAut_orbit`.
* `PaperLib.CuntzKrieger.CuntzAlgebra`, `PaperLib.CuntzKrieger.CuntzAlgebra.gen`,
  `PaperLib.CuntzKrieger.CuntzAlgebra.isCuntzFamily_gen`,
  `PaperLib.CuntzKrieger.CuntzAlgebra.adjoin_gen_topologicalClosure`,
  `PaperLib.CuntzKrieger.CuntzAlgebra.lift`, `PaperLib.CuntzKrieger.CuntzAlgebra.lift_gen`,
  `PaperLib.CuntzKrieger.CuntzAlgebra.hom_ext`,
  `PaperLib.CuntzKrieger.CuntzAlgebra.liftToAdjoin`,
  `PaperLib.CuntzKrieger.CuntzAlgebra.surjective_liftToAdjoin`,
  `PaperLib.CuntzKrieger.CuntzAlgebra.gaugeAut`,
  `PaperLib.CuntzKrieger.CuntzAlgebra.continuous_gaugeAut_orbit`,
  `PaperLib.CuntzKrieger.CuntzAlgebra.nontrivial`,
  `PaperLib.CuntzKrieger.CuntzAlgebra.subsingleton_zero`.
-/

public section

open MulOpposite UniformSpace
open scoped CStarAlgebra ComplexOrder Topology

universe u

namespace PaperLib.CuntzKrieger

/-! ### Private Free Unital `⋆`-Algebra and Maximal `C*`-Seminorm Completion -/

section UniversalConstruction
private abbrev CKLetter (k : ℕ) : Type u := ULift.{u} (Fin k × Bool)

private def starLetter {k : ℕ} (p : CKLetter.{u} k) : CKLetter.{u} k :=
  ⟨(p.down.1, !p.down.2)⟩

private lemma starLetter_involutive {k : ℕ} (p : CKLetter.{u} k) :
    starLetter (starLetter p) = p := by
  rcases p with ⟨⟨i, b⟩⟩; cases b <;> rfl

private def starWordHom (k : ℕ) :
    FreeMonoid (CKLetter.{u} k) →* (FreeMonoid (CKLetter.{u} k))ᵐᵒᵖ :=
  FreeMonoid.lift fun p ↦ op (FreeMonoid.of (starLetter p))

private def starWord {k : ℕ} (w : FreeMonoid (CKLetter.{u} k)) : FreeMonoid (CKLetter.{u} k) :=
  (starWordHom k w).unop

private lemma starWord_one {k : ℕ} : starWord (1 : FreeMonoid (CKLetter.{u} k)) = 1 := rfl

private lemma starWord_of {k : ℕ} (p : CKLetter.{u} k) :
    starWord (FreeMonoid.of p) = FreeMonoid.of (starLetter p) := rfl

private lemma starWord_mul {k : ℕ} (u v : FreeMonoid (CKLetter.{u} k)) :
    starWord (u * v) = starWord v * starWord u := by simp [starWord, starWordHom]

private lemma starWord_involutive {k : ℕ} (w : FreeMonoid (CKLetter.{u} k)) :
    starWord (starWord w) = w := by
  rcases w with ⟨l⟩
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [FreeMonoid.ofList_cons, starWord_mul, starWord_mul, starWord_of, starWord_of,
      starLetter_involutive, ih]

private def CKWordAlg (k : ℕ) : Type u :=
  MonoidAlgebra ℂ (FreeMonoid (CKLetter.{u} k))
namespace CKWordAlg
variable {k : ℕ}
private def ofMA : MonoidAlgebra ℂ (FreeMonoid (CKLetter.{u} k)) ≃ CKWordAlg.{u} k := Equiv.refl _

private def toMA : CKWordAlg.{u} k ≃ MonoidAlgebra ℂ (FreeMonoid (CKLetter.{u} k)) := Equiv.refl _

private noncomputable instance : Ring (CKWordAlg.{u} k) :=
  inferInstanceAs (Ring (MonoidAlgebra ℂ (FreeMonoid (CKLetter.{u} k))))

private noncomputable instance : Algebra ℂ (CKWordAlg.{u} k) :=
  inferInstanceAs (Algebra ℂ (MonoidAlgebra ℂ (FreeMonoid (CKLetter.{u} k))))

private lemma ofMA_zero : ofMA (k := k) 0 = 0 := rfl

private lemma ofMA_add (x y : MonoidAlgebra ℂ (FreeMonoid (CKLetter.{u} k))) :
    ofMA (x + y) = ofMA x + ofMA y := rfl

private lemma ofMA_mul (x y : MonoidAlgebra ℂ (FreeMonoid (CKLetter.{u} k))) :
    ofMA (x * y) = ofMA x * ofMA y := rfl

private lemma ofMA_smul (c : ℂ) (x : MonoidAlgebra ℂ (FreeMonoid (CKLetter.{u} k))) :
    ofMA (c • x) = c • ofMA x := rfl

private lemma toMA_zero : toMA (0 : CKWordAlg.{u} k) = 0 := rfl

private lemma toMA_add (x y : CKWordAlg.{u} k) : toMA (x + y) = toMA x + toMA y := rfl

private noncomputable def single (w : FreeMonoid (CKLetter.{u} k)) (c : ℂ) : CKWordAlg.{u} k :=
  ofMA (MonoidAlgebra.single w c)

private lemma single_zero (w : FreeMonoid (CKLetter.{u} k)) : single w (0 : ℂ) = 0 := by
  simp [single, ofMA_zero]

private lemma single_add (w : FreeMonoid (CKLetter.{u} k)) (c₁ c₂ : ℂ) :
    single w (c₁ + c₂) = single w c₁ + single w c₂ := by
  simp [single, MonoidAlgebra.single_add, ofMA_add]

private lemma smul_single (c : ℂ) (w : FreeMonoid (CKLetter.{u} k)) (r : ℂ) :
    c • single w r = single w (c * r) := by
  simp [single, ← ofMA_smul, MonoidAlgebra.smul_single]

private lemma single_mul_single (u v : FreeMonoid (CKLetter.{u} k)) (c₁ c₂ : ℂ) :
    single u c₁ * single v c₂ = single (u * v) (c₁ * c₂) := by
  simp [single, ← ofMA_mul]

private noncomputable def genWord (i : Fin k) : CKWordAlg.{u} k :=
  single (FreeMonoid.of ⟨(i, false)⟩) 1

private noncomputable def starOp (x : CKWordAlg.{u} k) : CKWordAlg.{u} k :=
  (toMA x).coeff.sum fun w c ↦ single (starWord w) (star c)

private lemma starOp_zero : starOp (0 : CKWordAlg.{u} k) = 0 := by simp [starOp, toMA_zero]

private lemma starOp_single (w : FreeMonoid (CKLetter.{u} k)) (c : ℂ) :
    starOp (single w c) = single (starWord w) (star c) := by
  change (MonoidAlgebra.single w c).coeff.sum (fun w' c' ↦ single (starWord w') (star c')) = _
  rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index]
  rw [star_zero, single_zero]

private lemma starOp_add (x y : CKWordAlg.{u} k) : starOp (x + y) = starOp x + starOp y := by
  change ((toMA x).coeff + (toMA y).coeff).sum (fun w c ↦ single (starWord w) (star c)) = _
  rw [Finsupp.sum_add_index' (fun _ ↦ by rw [star_zero, single_zero])
    (fun _ _ _ ↦ by rw [star_add, single_add])]
  rfl

private lemma starOp_smul (c : ℂ) (x : CKWordAlg.{u} k) : starOp (c • x) = star c • starOp x := by
  change (c • (toMA x).coeff).sum (fun w r ↦ single (starWord w) (star r)) = _
  rw [Finsupp.sum_smul_index' (fun _ ↦ by rw [star_zero, single_zero]), starOp, Finsupp.smul_sum]
  exact Finsupp.sum_congr fun _ _ ↦ by rw [smul_eq_mul, star_mul, mul_comm, ← smul_single]

private lemma ind_finsupp {motive : CKWordAlg.{u} k → Prop} (x : CKWordAlg.{u} k)
    (h0 : motive 0) (hadd : ∀ a b, motive a → motive b → motive (a + b))
    (hsingle : ∀ (w : FreeMonoid (CKLetter.{u} k)) (c : ℂ), motive (single w c)) : motive x :=
  Finsupp.induction_linear (motive := fun f ↦ motive (ofMA (MonoidAlgebra.ofCoeff f)))
    (toMA x).coeff (by simpa [ofMA_zero] using h0)
    (fun f₁ f₂ h₁ h₂ ↦ by simpa [ofMA_add] using hadd _ _ h₁ h₂)
    (fun w c ↦ by simpa [single] using hsingle w c)

private lemma starOp_mul (x y : CKWordAlg.{u} k) : starOp (x * y) = starOp y * starOp x := by
  refine ind_finsupp (motive := fun u ↦ starOp (u * y) = starOp y * starOp u) x
    (by simp [starOp_zero])
    (fun a b ha hb ↦ by rw [add_mul, starOp_add, starOp_add, mul_add, ha, hb]) fun w₁ c₁ ↦ ?_
  refine ind_finsupp (motive := fun v ↦
      starOp (single w₁ c₁ * v) = starOp v * starOp (single w₁ c₁)) y
    (by simp [starOp_zero])
    (fun a b ha hb ↦ by rw [mul_add, starOp_add, starOp_add, add_mul, ha, hb]) fun w₂ c₂ ↦ ?_
  rw [single_mul_single, starOp_single, starOp_single, starOp_single, single_mul_single,
    starWord_mul, star_mul]

private lemma starOp_involutive (x : CKWordAlg.{u} k) : starOp (starOp x) = x :=
  ind_finsupp (motive := fun u ↦ starOp (starOp u) = u) x (by simp [starOp_zero])
    (fun a b ha hb ↦ by rw [starOp_add, starOp_add, ha, hb])
    (fun w c ↦ by rw [starOp_single, starOp_single, starWord_involutive, star_star])

private noncomputable instance : StarRing (CKWordAlg.{u} k) where
  star := starOp
  star_involutive := starOp_involutive
  star_mul := starOp_mul
  star_add := starOp_add

private noncomputable instance : StarModule ℂ (CKWordAlg.{u} k) where
  star_smul := starOp_smul

private lemma star_single (w : FreeMonoid (CKLetter.{u} k)) (c : ℂ) :
    star (single w c) = single (starWord w) (star c) := starOp_single w c

private lemma star_genWord (i : Fin k) :
    star (genWord.{u} i) = single (FreeMonoid.of ⟨(i, true)⟩) 1 := by
  simp [genWord, star_single, starWord_of, starLetter]

private lemma induction_on {motive : CKWordAlg.{u} k → Prop} (x : CKWordAlg.{u} k)
    (h0 : motive 0) (h1 : motive 1)
    (hgen : ∀ i : Fin k, motive (genWord i)) (hgenStar : ∀ i : Fin k, motive (star (genWord i)))
    (hadd : ∀ a b, motive a → motive b → motive (a + b))
    (hmul : ∀ a b, motive a → motive b → motive (a * b))
    (hsmul : ∀ (c : ℂ) a, motive a → motive (c • a)) : motive x := by
  have hword : ∀ w : FreeMonoid (CKLetter.{u} k), motive (single w 1) := by
    intro ⟨l⟩; induction l with
    | nil => exact h1
    | cons p l ih =>
      rw [FreeMonoid.ofList_cons, ← mul_one (1 : ℂ), ← single_mul_single]
      refine hmul _ _ ?_ ih
      rcases p with ⟨⟨i, b⟩⟩; cases b
      · exact hgen i
      · rw [← star_genWord]; exact hgenStar i
  refine ind_finsupp x h0 hadd fun w c ↦ ?_
  rw [← mul_one c, ← smul_single]; exact hsmul c _ (hword w)

private lemma starAlgHom_ext {D : Type*} [Ring D] [StarRing D] [Algebra ℂ D]
    {φ ψ : CKWordAlg.{u} k →⋆ₐ[ℂ] D} (h : ∀ i : Fin k, φ (genWord i) = ψ (genWord i)) :
    φ = ψ :=
  StarAlgHom.ext fun x ↦ induction_on (motive := fun y ↦ φ y = ψ y) x
    (by rw [map_zero, map_zero]) (by rw [map_one, map_one]) h
    (fun i ↦ by rw [map_star, map_star, h i])
    (fun _ _ h₁ h₂ ↦ by rw [map_add, map_add, h₁, h₂])
    (fun _ _ h₁ h₂ ↦ by rw [map_mul, map_mul, h₁, h₂])
    (fun c _ hc ↦ by rw [map_smul, map_smul, hc])
section EvalWord
variable {D : Type*} [Ring D] [StarRing D] (S : Fin k → D)
private def evalLetter (p : CKLetter.{u} k) : D :=
  if p.down.2 then star (S p.down.1) else S p.down.1

private lemma evalLetter_starLetter (p : CKLetter.{u} k) :
    evalLetter S (starLetter p) = star (evalLetter S p) := by
  rcases p with ⟨⟨i, b⟩⟩; cases b <;> simp [evalLetter, starLetter]

private def evalWord : FreeMonoid (CKLetter.{u} k) →* D :=
  FreeMonoid.lift (evalLetter S)

private lemma evalWord_starWord (w : FreeMonoid (CKLetter.{u} k)) :
    evalWord S (starWord w) = star (evalWord S w) := by
  rcases w with ⟨l⟩; induction l with
  | nil => simp [evalWord, starWord_one]
  | cons p l ih =>
    rw [FreeMonoid.ofList_cons, starWord_mul, map_mul, map_mul, star_mul, ih, starWord_of]
    simp [evalWord, evalLetter_starLetter]
end EvalWord
section EvalAlg
variable {D : Type*} [Ring D] [StarRing D] [Algebra ℂ D] [StarModule ℂ D] (S : Fin k → D)
private noncomputable def evalStarAlgHom : CKWordAlg.{u} k →⋆ₐ[ℂ] D :=
  let φ : CKWordAlg.{u} k →ₐ[ℂ] D :=
    MonoidAlgebra.lift ℂ D (FreeMonoid (CKLetter.{u} k)) (evalWord S)
  have hsing : ∀ (w : FreeMonoid (CKLetter.{u} k)) (c : ℂ), φ (single w c) = c • evalWord S w :=
    fun w c ↦ MonoidAlgebra.lift_single (R := ℂ) (evalWord S) w c
  { toAlgHom := φ
    map_star' := fun x ↦ ind_finsupp (motive := fun y ↦ φ (star y) = star (φ y)) x
      (by rw [star_zero, map_zero, star_zero])
      (fun a b ha hb ↦ by rw [star_add, map_add, map_add, star_add, ha, hb])
      (fun w c ↦ by rw [star_single, hsing, hsing, evalWord_starWord, star_smul]) }

private lemma evalStarAlgHom_single (w : FreeMonoid (CKLetter.{u} k)) (c : ℂ) :
    evalStarAlgHom S (single w c) = c • evalWord S w :=
  MonoidAlgebra.lift_single (R := ℂ) (evalWord S) w c

private lemma evalStarAlgHom_genWord (i : Fin k) :
    evalStarAlgHom S (genWord.{u} i) = S i := by
  simpa [genWord, evalWord, evalLetter] using
    evalStarAlgHom_single S (FreeMonoid.of ⟨(i, false)⟩) 1

private lemma evalStarAlgHom_eq_sum (x : CKWordAlg.{u} k) :
    evalStarAlgHom S x = (toMA x).coeff.sum fun w c ↦ c • evalWord S w := by
  refine ind_finsupp (motive := fun y ↦
      evalStarAlgHom S y = (toMA y).coeff.sum fun w c ↦ c • evalWord S w) x
    (by simp [toMA_zero]) (fun a b ha hb ↦ ?_) (fun w c ↦ ?_)
  · rw [map_add, ha, hb, toMA_add, MonoidAlgebra.coeff_add]; symm
    exact Finsupp.sum_add_index' (fun _ ↦ zero_smul ℂ _) (fun _ _ _ ↦ add_smul _ _ _)
  · rw [evalStarAlgHom_single]; symm
    change (MonoidAlgebra.single w c).coeff.sum (fun w' c' ↦ c' • evalWord S w') = _
    rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index]; exact zero_smul ℂ _
end EvalAlg
private lemma norm_one_le_one (D : Type*) [CStarAlgebra D] : ‖(1 : D)‖ ≤ 1 := by
  rcases subsingleton_or_nontrivial D with _ | _
  · rw [Subsingleton.elim (1 : D) 0, norm_zero]; exact zero_le_one
  · exact CStarRing.norm_one.le

private lemma norm_evalWord_le_one {D : Type*} [CStarAlgebra D] {A : Matrix (Fin k) (Fin k) ℕ}
    {S : Fin k → D} (hS : IsCuntzKriegerFamily A S) (w : FreeMonoid (CKLetter.{u} k)) :
    ‖evalWord S w‖ ≤ 1 := by
  rcases w with ⟨l⟩; induction l with
  | nil => exact norm_one_le_one D
  | cons p l ih =>
    rw [FreeMonoid.ofList_cons, map_mul]
    have hp : ‖evalWord S (FreeMonoid.of p)‖ ≤ 1 := by
      rcases p with ⟨⟨i, b⟩⟩; cases b <;> simpa [evalWord, evalLetter] using hS.norm_le_one i
    exact (norm_mul_le _ _).trans ((mul_le_mul hp ih (norm_nonneg _) zero_le_one).trans_eq
      (one_mul 1))

private noncomputable def l1Seminorm (k : ℕ) : Seminorm ℂ (CKWordAlg.{u} k) :=
  Seminorm.of (fun x ↦ (toMA x).coeff.sum fun _ c ↦ ‖c‖)
    (fun x y ↦ by
      classical
      simp only [Finsupp.sum]
      calc ∑ w ∈ (toMA (x + y)).coeff.support, ‖(toMA (x + y)).coeff w‖
          ≤ ∑ w ∈ (toMA x).coeff.support ∪ (toMA y).coeff.support,
              (‖(toMA x).coeff w‖ + ‖(toMA y).coeff w‖) :=
            (Finset.sum_le_sum_of_subset_of_nonneg Finsupp.support_add fun _ _ _ ↦
              norm_nonneg _).trans (Finset.sum_le_sum fun _ _ ↦ norm_add_le _ _)
        _ = (∑ w ∈ (toMA x).coeff.support, ‖(toMA x).coeff w‖) +
            (∑ w ∈ (toMA y).coeff.support, ‖(toMA y).coeff w‖) := by
            rw [Finset.sum_add_distrib]; congr 1
            · exact (Finset.sum_subset Finset.subset_union_left fun _ _ hw ↦ by
                simp [Finsupp.notMem_support_iff.mp hw]).symm
            · exact (Finset.sum_subset Finset.subset_union_right fun _ _ hw ↦ by
                simp [Finsupp.notMem_support_iff.mp hw]).symm)
    (fun c x ↦ by
      change (c • (toMA x).coeff).sum (fun _ r ↦ ‖r‖) = _
      rw [Finsupp.sum_smul_index' (by intro _; simp)]
      simp only [Finsupp.sum, Finset.mul_sum, smul_eq_mul, norm_mul])

private lemma norm_evalStarAlgHom_le_l1Seminorm {D : Type*} [CStarAlgebra D]
    {A : Matrix (Fin k) (Fin k) ℕ} {S : Fin k → D} (hS : IsCuntzKriegerFamily A S)
    (x : CKWordAlg.{u} k) : ‖evalStarAlgHom S x‖ ≤ l1Seminorm k x := by
  rw [evalStarAlgHom_eq_sum]
  change ‖(toMA x).coeff.sum fun w c ↦ c • evalWord S w‖ ≤ (toMA x).coeff.sum fun _ c ↦ ‖c‖
  simp only [Finsupp.sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ ↦ ?_)
  rw [norm_smul]
  exact (mul_le_mul_of_nonneg_left (norm_evalWord_le_one hS w) (norm_nonneg _)).trans_eq
    (mul_one _)
end CKWordAlg
/-! ### Private Universe-Lifted `C*`-Algebra Helper -/
private def LiftedCStar (B : Type*) : Type _ := ULift.{u} B
namespace LiftedCStar
private noncomputable instance {B : Type*} [NormedRing B] : NormedRing (LiftedCStar.{u} B) :=
  inferInstanceAs (NormedRing (ULift.{u} B))

private noncomputable instance {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] :
    NormedAlgebra ℂ (LiftedCStar.{u} B) :=
  inferInstanceAs (NormedAlgebra ℂ (ULift.{u} B))

private instance {B : Type*} [NormedRing B] [CompleteSpace B] :
    CompleteSpace (LiftedCStar.{u} B) :=
  inferInstanceAs (CompleteSpace (ULift.{u} B))

private instance {B : Type*} [Star B] : Star (LiftedCStar.{u} B) where
  star x := ULift.up (star (ULift.down x))

private instance {B : Type*} [NormedRing B] [StarRing B] : StarRing (LiftedCStar.{u} B) where
  star_involutive x := ULift.ext (star_star x.down)
  star_mul x y := ULift.ext (star_mul x.down y.down)
  star_add x y := ULift.ext (star_add x.down y.down)

private instance {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [StarRing B] [StarModule ℂ B] :
    StarModule ℂ (LiftedCStar.{u} B) where
  star_smul c x := ULift.ext (star_smul c x.down)

private noncomputable instance {B : Type*} [CStarAlgebra B] : CStarAlgebra (LiftedCStar.{u} B) where
  norm_mul_self_le x := CStarRing.norm_mul_self_le (x := x.down)

private def upStarAlgEquiv (B : Type*) [CStarAlgebra B] : B ≃⋆ₐ[ℂ] LiftedCStar.{u} B where
  toFun := ULift.up
  invFun := ULift.down
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl
end LiftedCStar
/-! ### Universal `C*`-Seminorm and Internal Completion `UnivCK` -/
private noncomputable def ckRepSeminorms {k : ℕ} (A : Matrix (Fin k) (Fin k) ℕ) :
    Set (Seminorm ℂ (CKWordAlg.{u} k)) :=
  {p | ∃ (D : Type u) (_ : CStarAlgebra D) (S : Fin k → D),
    IsCuntzKriegerFamily A S ∧
      p = (normSeminorm ℂ D).comp (CKWordAlg.evalStarAlgHom S : CKWordAlg.{u} k →ₗ[ℂ] D)}

private lemma bddAbove_ckRepSeminorms {k : ℕ} (A : Matrix (Fin k) (Fin k) ℕ) :
    BddAbove (ckRepSeminorms.{u} A) :=
  ⟨CKWordAlg.l1Seminorm k, by
    rintro _ ⟨_, _, _, hS, rfl⟩ x; exact CKWordAlg.norm_evalStarAlgHom_le_l1Seminorm hS x⟩

private noncomputable def ckUnivSeminorm {k : ℕ} (A : Matrix (Fin k) (Fin k) ℕ) :
    Seminorm ℂ (CKWordAlg.{u} k) :=
  sSup (ckRepSeminorms.{u} A)

private lemma norm_evalStarAlgHom_le_ckUnivSeminorm {k : ℕ} {A : Matrix (Fin k) (Fin k) ℕ}
    {D : Type u} [CStarAlgebra D] {S : Fin k → D} (hS : IsCuntzKriegerFamily A S)
    (x : CKWordAlg.{u} k) : ‖CKWordAlg.evalStarAlgHom S x‖ ≤ ckUnivSeminorm.{u} A x := by
  have hmem :
      (normSeminorm ℂ D).comp (CKWordAlg.evalStarAlgHom S : CKWordAlg.{u} k →ₗ[ℂ] D) ∈
        ckRepSeminorms.{u} A := ⟨D, inferInstance, S, hS, rfl⟩
  exact le_csSup (bddAbove_ckRepSeminorms.{u} A) hmem x

private lemma ckUnivSeminorm_le_iff {k : ℕ} {A : Matrix (Fin k) (Fin k) ℕ}
    {x : CKWordAlg.{u} k} {c : ℝ} :
    ckUnivSeminorm.{u} A x ≤ c ↔
      ∀ (D : Type u) [CStarAlgebra D] (S : Fin k → D),
        IsCuntzKriegerFamily A S → ‖CKWordAlg.evalStarAlgHom S x‖ ≤ c := by
  refine ⟨fun h D _ S hS ↦ (norm_evalStarAlgHom_le_ckUnivSeminorm hS x).trans h, fun h ↦ ?_⟩
  rw [ckUnivSeminorm, Seminorm.sSup_apply (bddAbove_ckRepSeminorms.{u} A)]
  let D₀ : Type u := PEmpty.{u + 1} → ℂ
  have h0 : IsCuntzKriegerFamily A (fun _ : Fin k ↦ (0 : D₀)) :=
    isCuntzKriegerFamily_zero_of_subsingleton A
  refine Real.iSup_le (fun ⟨_, D, _, S, hS, hp⟩ ↦ ?_) ((norm_nonneg _).trans (h D₀ _ h0))
  subst hp; exact h D S hS

private lemma ckUnivSeminorm_mul_le {k : ℕ} (A : Matrix (Fin k) (Fin k) ℕ)
    (x y : CKWordAlg.{u} k) :
    ckUnivSeminorm.{u} A (x * y) ≤ ckUnivSeminorm.{u} A x * ckUnivSeminorm.{u} A y :=
  ckUnivSeminorm_le_iff.2 fun _ _ _ hS ↦ by
    rw [map_mul]
    exact (norm_mul_le _ _).trans (mul_le_mul (norm_evalStarAlgHom_le_ckUnivSeminorm hS x)
      (norm_evalStarAlgHom_le_ckUnivSeminorm hS y) (norm_nonneg _) (apply_nonneg _ x))

private lemma ckUnivSeminorm_star {k : ℕ} (A : Matrix (Fin k) (Fin k) ℕ) (x : CKWordAlg.{u} k) :
    ckUnivSeminorm.{u} A (star x) = ckUnivSeminorm.{u} A x := by
  have key : ∀ y : CKWordAlg.{u} k, ckUnivSeminorm.{u} A (star y) ≤ ckUnivSeminorm.{u} A y :=
    fun y ↦ ckUnivSeminorm_le_iff.2 fun _ _ _ hS ↦ by
      rw [map_star, norm_star]; exact norm_evalStarAlgHom_le_ckUnivSeminorm hS y
  exact le_antisymm (key x) (by simpa using key (star x))

private lemma ckUnivSeminorm_star_mul_self {k : ℕ} (A : Matrix (Fin k) (Fin k) ℕ)
    (x : CKWordAlg.{u} k) :
    ckUnivSeminorm.{u} A (star x * x) = ckUnivSeminorm.{u} A x * ckUnivSeminorm.{u} A x := by
  refine le_antisymm ((ckUnivSeminorm_mul_le A _ _).trans_eq (by rw [ckUnivSeminorm_star])) ?_
  have hsqrt : ckUnivSeminorm.{u} A x ≤ √(ckUnivSeminorm.{u} A (star x * x)) :=
    ckUnivSeminorm_le_iff.2 fun _ _ _ hS ↦ Real.le_sqrt_of_sq_le (by
      rw [sq, ← CStarRing.norm_star_mul_self, ← map_star, ← map_mul]
      exact norm_evalStarAlgHom_le_ckUnivSeminorm hS _)
  calc ckUnivSeminorm.{u} A x * ckUnivSeminorm.{u} A x
      ≤ √(ckUnivSeminorm.{u} A (star x * x)) * √(ckUnivSeminorm.{u} A (star x * x)) :=
        mul_le_mul hsqrt hsqrt (apply_nonneg _ x) (Real.sqrt_nonneg _)
    _ = ckUnivSeminorm.{u} A (star x * x) := Real.mul_self_sqrt (apply_nonneg _ _)

private def SeminormedCKWordAlg {k : ℕ} (_A : Matrix (Fin k) (Fin k) ℕ) : Type u :=
  CKWordAlg.{u} k
namespace SeminormedCKWordAlg
variable {k : ℕ} {A : Matrix (Fin k) (Fin k) ℕ}
private def toS : CKWordAlg.{u} k ≃ SeminormedCKWordAlg.{u} A := Equiv.refl _

private def ofS : SeminormedCKWordAlg.{u} A ≃ CKWordAlg.{u} k := Equiv.refl _

private noncomputable instance : Ring (SeminormedCKWordAlg.{u} A) :=
  inferInstanceAs (Ring (CKWordAlg.{u} k))

private noncomputable instance : Algebra ℂ (SeminormedCKWordAlg.{u} A) :=
  inferInstanceAs (Algebra ℂ (CKWordAlg.{u} k))

private noncomputable instance : StarRing (SeminormedCKWordAlg.{u} A) :=
  inferInstanceAs (StarRing (CKWordAlg.{u} k))

private noncomputable instance : StarModule ℂ (SeminormedCKWordAlg.{u} A) :=
  inferInstanceAs (StarModule ℂ (CKWordAlg.{u} k))

private lemma toS_zero : toS (A := A) 0 = 0 := rfl

private lemma toS_one : toS (A := A) 1 = 1 := rfl

private lemma toS_add (x y : CKWordAlg.{u} k) : toS (A := A) (x + y) = toS x + toS y := rfl

private lemma toS_mul (x y : CKWordAlg.{u} k) : toS (A := A) (x * y) = toS x * toS y := rfl

private lemma toS_smul (c : ℂ) (x : CKWordAlg.{u} k) : toS (A := A) (c • x) = c • toS x := rfl

private lemma toS_star (x : CKWordAlg.{u} k) : toS (A := A) (star x) = star (toS x) := rfl

private lemma ofS_mul (x y : SeminormedCKWordAlg.{u} A) : ofS (x * y) = ofS x * ofS y := rfl

private lemma ofS_star (x : SeminormedCKWordAlg.{u} A) : ofS (star x) = star (ofS x) := rfl

private noncomputable def ofSLinearMap : SeminormedCKWordAlg.{u} A →ₗ[ℂ] CKWordAlg.{u} k where
  toFun := ofS
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable instance : SeminormedAddCommGroup (SeminormedCKWordAlg.{u} A) :=
  @AddGroupSeminorm.toSeminormedAddCommGroup (SeminormedCKWordAlg.{u} A) _
    (ckUnivSeminorm.{u} A).toAddGroupSeminorm

private lemma norm_toS (x : CKWordAlg.{u} k) : ‖toS (A := A) x‖ = ckUnivSeminorm.{u} A x := rfl

private lemma norm_def (x : SeminormedCKWordAlg.{u} A) :
    ‖x‖ = ckUnivSeminorm.{u} A (ofS x) := rfl

private noncomputable instance : NormedSpace ℂ (SeminormedCKWordAlg.{u} A) where
  __ : Module ℂ (SeminormedCKWordAlg.{u} A) := inferInstance
  norm_smul_le c x := (map_smul_eq_mul (ckUnivSeminorm.{u} A) c (ofS x)).le

private noncomputable instance : SeminormedRing (SeminormedCKWordAlg.{u} A) where
  __ : SeminormedAddCommGroup (SeminormedCKWordAlg.{u} A) := inferInstance
  __ : Ring (SeminormedCKWordAlg.{u} A) := inferInstance
  norm_mul_le x y := ckUnivSeminorm_mul_le A (ofS x) (ofS y)

private noncomputable instance : NormedStarGroup (SeminormedCKWordAlg.{u} A) where
  norm_star_le x := (ckUnivSeminorm_star A (ofS x)).le

private lemma norm_star_mul_self (x : SeminormedCKWordAlg.{u} A) : ‖star x * x‖ = ‖x‖ * ‖x‖ := by
  simpa only [norm_def, ofS_mul, ofS_star] using ckUnivSeminorm_star_mul_self A (ofS x)
end SeminormedCKWordAlg
private noncomputable instance {k : ℕ} (A : Matrix (Fin k) (Fin k) ℕ) :
    NormedAlgebra ℂ (Completion (SeminormedCKWordAlg.{u} A)) where
  norm_smul_le := norm_smul_le

private noncomputable instance {k : ℕ} (A : Matrix (Fin k) (Fin k) ℕ) :
    CStarAlgebra (Completion (SeminormedCKWordAlg.{u} A)) where
  toCStarRing := Completion.cstarRing fun x ↦ (SeminormedCKWordAlg.norm_star_mul_self x).ge

private abbrev UnivCK {k : ℕ} (A : Matrix (Fin k) (Fin k) ℕ) : Type u :=
  Completion (SeminormedCKWordAlg.{u} A)
namespace UnivCK
variable {k : ℕ} {A : Matrix (Fin k) (Fin k) ℕ}
private noncomputable def ofWord (A : Matrix (Fin k) (Fin k) ℕ) :
    CKWordAlg.{u} k →⋆ₐ[ℂ] UnivCK.{u} A where
  toFun x := (SeminormedCKWordAlg.toS (A := A) x : Completion (SeminormedCKWordAlg.{u} A))
  map_one' := by
    rw [SeminormedCKWordAlg.toS_one]
    exact Completion.coe_one (SeminormedCKWordAlg.{u} A)
  map_mul' x y := by rw [SeminormedCKWordAlg.toS_mul]; exact Completion.coe_mul _ _
  map_zero' := by rw [SeminormedCKWordAlg.toS_zero]; exact Completion.coe_zero
  map_add' x y := by rw [SeminormedCKWordAlg.toS_add]; exact Completion.coe_add _ _
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, SeminormedCKWordAlg.toS_smul, SeminormedCKWordAlg.toS_one,
      Completion.coe_smul, Completion.coe_one (SeminormedCKWordAlg.{u} A),
      ← Algebra.algebraMap_eq_smul_one]
  map_star' x := by rw [SeminormedCKWordAlg.toS_star]; exact Completion.coe_star _

private lemma norm_ofWord (x : CKWordAlg.{u} k) :
    ‖ofWord.{u} A x‖ = ckUnivSeminorm.{u} A x :=
  (Completion.norm_coe (SeminormedCKWordAlg.toS (A := A) x)).trans
    (SeminormedCKWordAlg.norm_toS x)

private lemma denseRange_ofWord : DenseRange (ofWord.{u} A) :=
  Completion.denseRange_coe.comp (SeminormedCKWordAlg.toS (A := A)).surjective.denseRange
    (Completion.continuous_coe _)

@[elab_as_elim]
private lemma induction_on {p : UnivCK.{u} A → Prop} (x : UnivCK.{u} A)
    (hp : IsClosed {y | p y}) (ih : ∀ w : CKWordAlg.{u} k, p (ofWord.{u} A w)) : p x :=
  Completion.induction_on (p := p) x hp fun w ↦ ih (SeminormedCKWordAlg.ofS w)

private noncomputable def liftCLM {D : Type u} [CStarAlgebra D] {S : Fin k → D}
    (hS : IsCuntzKriegerFamily A S) : SeminormedCKWordAlg.{u} A →L[ℂ] D :=
  (((CKWordAlg.evalStarAlgHom S : CKWordAlg.{u} k →ₗ[ℂ] D).comp
    SeminormedCKWordAlg.ofSLinearMap).mkContinuous 1
    fun w ↦ by
      rw [one_mul, SeminormedCKWordAlg.norm_def]
      exact norm_evalStarAlgHom_le_ckUnivSeminorm hS (SeminormedCKWordAlg.ofS w))

private lemma fromCompletion_liftCLM_ofWord {D : Type u} [CStarAlgebra D] {S : Fin k → D}
    (hS : IsCuntzKriegerFamily A S) (w : CKWordAlg.{u} k) :
    (liftCLM hS).fromCompletion (ofWord.{u} A w) = CKWordAlg.evalStarAlgHom S w :=
  (ContinuousLinearMap.fromCompletion_apply_coe (liftCLM hS)
    (SeminormedCKWordAlg.toS (A := A) w)).trans rfl

private noncomputable def lift {D : Type u} [CStarAlgebra D] {S : Fin k → D}
    (hS : IsCuntzKriegerFamily A S) : UnivCK.{u} A →⋆ₐ[ℂ] D where
  toFun := (liftCLM hS).fromCompletion
  map_one' := by
    have h1 : (1 : UnivCK.{u} A) = ofWord.{u} A 1 := (map_one (ofWord.{u} A)).symm
    rw [h1, fromCompletion_liftCLM_ofWord, map_one]
  map_mul' x y := by
    let φ := (liftCLM hS).fromCompletion
    refine induction_on x (isClosed_eq (φ.continuous.comp (continuous_id.mul continuous_const))
      (φ.continuous.mul continuous_const)) fun w₁ ↦ ?_
    refine induction_on y (isClosed_eq (φ.continuous.comp (continuous_const.mul continuous_id))
      (continuous_const.mul φ.continuous)) fun w₂ ↦ ?_
    simp only [← map_mul, fromCompletion_liftCLM_ofWord]
  map_zero' := map_zero _
  map_add' := map_add _
  commutes' c := by
    have h1 : (1 : UnivCK.{u} A) = ofWord.{u} A 1 := (map_one (ofWord.{u} A)).symm
    rw [Algebra.algebraMap_eq_smul_one, map_smul, h1,
      fromCompletion_liftCLM_ofWord, map_one, ← Algebra.algebraMap_eq_smul_one]
  map_star' x := by
    let φ := (liftCLM hS).fromCompletion
    refine induction_on x (isClosed_eq (φ.continuous.comp continuous_star)
      (continuous_star.comp φ.continuous)) fun w ↦ ?_
    simp only [← map_star, fromCompletion_liftCLM_ofWord]

private lemma lift_ofWord {D : Type u} [CStarAlgebra D] {S : Fin k → D}
    (hS : IsCuntzKriegerFamily A S) (w : CKWordAlg.{u} k) :
    lift hS (ofWord.{u} A w) = CKWordAlg.evalStarAlgHom S w :=
  fromCompletion_liftCLM_ofWord hS w
end UnivCK
end UniversalConstruction

/-! ### Universal Cuntz–Krieger $C^*$-Algebra $\mathcal{O}_A$ -/

/-- The **universal Cuntz–Krieger $C^*$-algebra** $\mathcal{O}_A$ in universe `u` associated to a
matrix `A : Matrix (Fin k) (Fin k) ℕ`, constructed as the Hausdorff uniform completion of the free
unital `ℂ`-`⋆`-algebra on `k` generators with respect to the supremum `C*`-seminorm over all
Cuntz–Krieger `A`-families in `Type u`. -/
def CuntzKriegerAlgebra {k : ℕ} (A : Matrix (Fin k) (Fin k) ℕ) : Type u :=
  UnivCK.{u} A

namespace CuntzKriegerAlgebra
/-- Unital `C*`-algebra structure on `CuntzKriegerAlgebra.{u} A`. -/
@[no_expose]
noncomputable instance instCStarAlgebra {k : ℕ} (A : Matrix (Fin k) (Fin k) ℕ) :
    CStarAlgebra (CuntzKriegerAlgebra.{u} A) :=
  inferInstanceAs (CStarAlgebra (UnivCK.{u} A))

/-- Spectral partial order on `CuntzKriegerAlgebra.{u} A`. -/
noncomputable instance instPartialOrder {k : ℕ} (A : Matrix (Fin k) (Fin k) ℕ) :
    PartialOrder (CuntzKriegerAlgebra.{u} A) :=
  CStarAlgebra.spectralOrder (CuntzKriegerAlgebra.{u} A)

/-- Spectral star-ordered ring structure on `CuntzKriegerAlgebra.{u} A`. -/
noncomputable instance instStarOrderedRing {k : ℕ} (A : Matrix (Fin k) (Fin k) ℕ) :
    StarOrderedRing (CuntzKriegerAlgebra.{u} A) :=
  CStarAlgebra.spectralOrderedRing (CuntzKriegerAlgebra.{u} A)

private noncomputable def ofWord {k : ℕ} (A : Matrix (Fin k) (Fin k) ℕ) :
    CKWordAlg.{u} k →⋆ₐ[ℂ] CuntzKriegerAlgebra.{u} A :=
  UnivCK.ofWord.{u} A

private lemma denseRange_ofWord {k : ℕ} (A : Matrix (Fin k) (Fin k) ℕ) :
    DenseRange (ofWord.{u} A) :=
  UnivCK.denseRange_ofWord (A := A)

@[elab_as_elim]
private lemma induction_on {k : ℕ} {A : Matrix (Fin k) (Fin k) ℕ}
    {p : CuntzKriegerAlgebra.{u} A → Prop} (x : CuntzKriegerAlgebra.{u} A)
    (hp : IsClosed {y | p y}) (ih : ∀ w : CKWordAlg.{u} k, p (ofWord.{u} A w)) : p x :=
  UnivCK.induction_on (A := A) (p := p) x hp ih

/-- The `i`-th canonical generator $s_i \in \mathcal{O}_A$ of `CuntzKriegerAlgebra.{u} A`. -/
noncomputable def gen {k : ℕ} (A : Matrix (Fin k) (Fin k) ℕ) (i : Fin k) :
    CuntzKriegerAlgebra.{u} A :=
  ofWord.{u} A (CKWordAlg.genWord i)

/-- **Universal property of $\mathcal{O}_A$.** Any Cuntz–Krieger `A`-family `S : Fin k → D` in a
unital `C*`-algebra `D : Type u` lifts to a unital `⋆`-algebra homomorphism
`CuntzKriegerAlgebra.{u} A →⋆ₐ[ℂ] D` sending `gen A i` to `S i`. -/
noncomputable def lift {k : ℕ} {A : Matrix (Fin k) (Fin k) ℕ}
    {D : Type u} [CStarAlgebra D] {S : Fin k → D} (hS : IsCuntzKriegerFamily A S) :
    CuntzKriegerAlgebra.{u} A →⋆ₐ[ℂ] D :=
  UnivCK.lift hS

private lemma lift_ofWord {k : ℕ} {A : Matrix (Fin k) (Fin k) ℕ}
    {D : Type u} [CStarAlgebra D] {S : Fin k → D} (hS : IsCuntzKriegerFamily A S)
    (w : CKWordAlg.{u} k) :
    lift hS (ofWord.{u} A w) = CKWordAlg.evalStarAlgHom S w :=
  UnivCK.lift_ofWord hS w

@[simp, grind =]
theorem lift_gen {k : ℕ} {A : Matrix (Fin k) (Fin k) ℕ}
    {D : Type u} [CStarAlgebra D] {S : Fin k → D} (hS : IsCuntzKriegerFamily A S) (i : Fin k) :
    lift hS (gen.{u} A i) = S i :=
  (lift_ofWord hS (CKWordAlg.genWord i)).trans (CKWordAlg.evalStarAlgHom_genWord S i)

/-- Supremum characterization of the `C*`-norm on `CuntzKriegerAlgebra.{u} A` over all
Cuntz–Krieger `A`-families in `Type u`. -/
theorem norm_le_iff {k : ℕ} {A : Matrix (Fin k) (Fin k) ℕ}
    {x : CuntzKriegerAlgebra.{u} A} {c : ℝ} :
    ‖x‖ ≤ c ↔
      ∀ (D : Type u) [CStarAlgebra D] (S : Fin k → D) (hS : IsCuntzKriegerFamily A S),
        ‖lift hS x‖ ≤ c := by
  refine ⟨fun h D _ S hS ↦
    (NonUnitalStarAlgHom.norm_apply_le (lift hS).toNonUnitalStarAlgHom x).trans h, fun h ↦ ?_⟩
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨w, hw⟩ := (denseRange_ofWord.{u} A).exists_dist_lt x (half_pos hε)
  have hw' : ‖x - ofWord.{u} A w‖ < ε / 2 := by rwa [← dist_eq_norm]
  have hwc : ‖ofWord.{u} A w‖ ≤ c + ε / 2 := by
    change ‖UnivCK.ofWord.{u} A w‖ ≤ c + ε / 2
    rw [UnivCK.norm_ofWord, ckUnivSeminorm_le_iff]
    intro D _ S hS
    rw [← lift_ofWord hS w]
    calc ‖lift hS (ofWord.{u} A w)‖
        ≤ ‖lift hS x‖ + ‖lift hS (x - ofWord.{u} A w)‖ := by
          rw [map_sub, norm_sub_rev]; exact norm_le_insert' _ _
      _ ≤ c + ε / 2 :=
          add_le_add (h D S hS)
            ((NonUnitalStarAlgHom.norm_apply_le (lift hS).toNonUnitalStarAlgHom _).trans hw'.le)
  calc ‖x‖ ≤ ‖ofWord.{u} A w‖ + ‖x - ofWord.{u} A w‖ := norm_le_insert' x (ofWord.{u} A w)
    _ < c + ε := by linarith

/-- Two elements of `CuntzKriegerAlgebra.{u} A` are equal if their images under `lift hS` agree for
every Cuntz–Krieger `A`-family `S` in `Type u`. -/
theorem eq_of_lift_eq {k : ℕ} {A : Matrix (Fin k) (Fin k) ℕ}
    {x y : CuntzKriegerAlgebra.{u} A}
    (h : ∀ (D : Type u) [CStarAlgebra D] (S : Fin k → D) (hS : IsCuntzKriegerFamily A S),
      lift hS x = lift hS y) : x = y := by
  rw [← sub_eq_zero, ← norm_eq_zero]
  refine le_antisymm (norm_le_iff.2 fun D _ S hS ↦ ?_) (norm_nonneg _)
  rw [map_sub, h D S hS, sub_self, norm_zero]

/-- The canonical generators `gen A : Fin k → CuntzKriegerAlgebra.{u} A` form a Cuntz–Krieger
`A`-family. -/
theorem isCuntzKriegerFamily_gen {k : ℕ} (A : Matrix (Fin k) (Fin k) ℕ) :
    IsCuntzKriegerFamily A (gen.{u} A) := by
  refine ⟨fun j ↦ ?_, ?_, fun j ↦ ?_⟩
  · refine eq_of_lift_eq fun D _ S hS ↦ ?_
    simp only [map_mul, map_star, lift_gen]; exact hS.mul_star_mul_self j
  · refine eq_of_lift_eq fun D _ S hS ↦ ?_
    simp only [map_sum, map_mul, map_star, map_one, lift_gen]; exact hS.sum_mul_star
  · refine eq_of_lift_eq fun D _ S hS ↦ ?_
    simp only [map_mul, map_star, map_sum, map_nsmul, lift_gen]; exact hS.star_mul_self j

/-- Uniqueness of unital `⋆`-homomorphisms out of `CuntzKriegerAlgebra.{u} A` agreeing on the
canonical generators `gen A i`. -/
theorem hom_ext {k : ℕ} {A : Matrix (Fin k) (Fin k) ℕ} {D : Type*} [CStarAlgebra D]
    {φ ψ : CuntzKriegerAlgebra.{u} A →⋆ₐ[ℂ] D}
    (h : ∀ i : Fin k, φ (gen.{u} A i) = ψ (gen.{u} A i)) : φ = ψ := by
  have hcomp : φ.comp (ofWord.{u} A) = ψ.comp (ofWord.{u} A) := CKWordAlg.starAlgHom_ext h
  exact StarAlgHom.ext fun x ↦
    induction_on x (isClosed_eq (map_continuous φ) (map_continuous ψ)) fun w ↦
      DFunLike.congr_fun hcomp w

private lemma ofWord_mem_adjoin_gen {k : ℕ} (A : Matrix (Fin k) (Fin k) ℕ) (w : CKWordAlg.{u} k) :
    ofWord.{u} A w ∈ StarAlgebra.adjoin ℂ (Set.range (gen.{u} A)) := by
  let S := StarAlgebra.adjoin ℂ (Set.range (gen.{u} A))
  refine CKWordAlg.induction_on (motive := fun u ↦ ofWord.{u} A u ∈ S) w
    (by rw [map_zero]; exact S.zero_mem) (by rw [map_one]; exact S.one_mem)
    (fun i ↦ StarAlgebra.subset_adjoin ℂ _ ⟨i, rfl⟩)
    (fun i ↦ by rw [map_star]; exact star_mem (StarAlgebra.subset_adjoin ℂ _ ⟨i, rfl⟩))
    (fun _ _ h₁ h₂ ↦ by rw [map_add]; exact S.add_mem h₁ h₂)
    (fun _ _ h₁ h₂ ↦ by rw [map_mul]; exact S.mul_mem h₁ h₂)
    (fun c _ hc ↦ by rw [map_smul]; exact S.smul_mem hc c)

/-- `CuntzKriegerAlgebra.{u} A` is topologically generated as a unital `⋆`-algebra by `gen A`. -/
theorem adjoin_gen_topologicalClosure {k : ℕ} (A : Matrix (Fin k) (Fin k) ℕ) :
    (StarAlgebra.adjoin ℂ (Set.range (gen.{u} A))).topologicalClosure = ⊤ := by
  rw [eq_top_iff]; intro x _
  exact induction_on x
    (StarAlgebra.adjoin ℂ (Set.range (gen.{u} A))).isClosed_topologicalClosure fun w ↦
      (StarAlgebra.adjoin ℂ (Set.range (gen.{u} A))).le_topologicalClosure
        (ofWord_mem_adjoin_gen A w)

/-- Every element in the image of `CuntzKriegerAlgebra.lift hS` belongs to the norm-closed unital
`⋆`-subalgebra generated by `Set.range S`. -/
theorem lift_mem_adjoin_topologicalClosure {k : ℕ} {A : Matrix (Fin k) (Fin k) ℕ}
    {D : Type u} [CStarAlgebra D] {S : Fin k → D} (hS : IsCuntzKriegerFamily A S)
    (x : CuntzKriegerAlgebra.{u} A) :
    lift hS x ∈ (StarAlgebra.adjoin ℂ (Set.range S)).topologicalClosure := by
  let B₀ := StarAlgebra.adjoin ℂ (Set.range S)
  refine induction_on x (B₀.isClosed_topologicalClosure.preimage (map_continuous (lift hS)))
    fun w ↦ B₀.le_topologicalClosure ?_
  refine CKWordAlg.induction_on (motive := fun u ↦ lift hS (ofWord.{u} A u) ∈ B₀) w
    (by rw [map_zero, map_zero]; exact B₀.zero_mem)
    (by rw [map_one, map_one]; exact B₀.one_mem)
    (fun i ↦ by
      rw [show ofWord.{u} A (CKWordAlg.genWord i) = gen.{u} A i from rfl, lift_gen]
      exact StarAlgebra.subset_adjoin ℂ _ ⟨i, rfl⟩)
    (fun i ↦ by
      rw [map_star, map_star, show ofWord.{u} A (CKWordAlg.genWord i) = gen.{u} A i from rfl,
        lift_gen]
      exact star_mem (StarAlgebra.subset_adjoin ℂ _ ⟨i, rfl⟩))
    (fun _ _ h₁ h₂ ↦ by rw [map_add, map_add]; exact B₀.add_mem h₁ h₂)
    (fun _ _ h₁ h₂ ↦ by rw [map_mul, map_mul]; exact B₀.mul_mem h₁ h₂)
    (fun c _ hc ↦ by rw [map_smul, map_smul]; exact B₀.smul_mem hc c)

/-- The canonical unital `⋆`-homomorphism from `CuntzKriegerAlgebra.{u} A` onto the generated
unital $C^*$-subalgebra `(StarAlgebra.adjoin ℂ (Set.range S)).topologicalClosure` of `D`. -/
noncomputable def liftToAdjoin {k : ℕ} {A : Matrix (Fin k) (Fin k) ℕ}
    {D : Type u} [CStarAlgebra D] {S : Fin k → D} (hS : IsCuntzKriegerFamily A S) :
    CuntzKriegerAlgebra.{u} A →⋆ₐ[ℂ] (StarAlgebra.adjoin ℂ (Set.range S)).topologicalClosure :=
  (lift hS).codRestrict (StarAlgebra.adjoin ℂ (Set.range S)).topologicalClosure
    (lift_mem_adjoin_topologicalClosure hS)

/-- Definitional unfolding of `CuntzKriegerAlgebra.liftToAdjoin`. -/
theorem liftToAdjoin_def {k : ℕ} {A : Matrix (Fin k) (Fin k) ℕ}
    {D : Type u} [CStarAlgebra D] {S : Fin k → D} (hS : IsCuntzKriegerFamily A S) :
    liftToAdjoin hS =
      (lift hS).codRestrict (StarAlgebra.adjoin ℂ (Set.range S)).topologicalClosure
        (lift_mem_adjoin_topologicalClosure hS) := by
  unfold liftToAdjoin; rfl

@[simp, grind =]
theorem coe_liftToAdjoin_apply {k : ℕ} {A : Matrix (Fin k) (Fin k) ℕ}
    {D : Type u} [CStarAlgebra D] {S : Fin k → D} (hS : IsCuntzKriegerFamily A S)
    (x : CuntzKriegerAlgebra.{u} A) :
    (liftToAdjoin hS x : D) = lift hS x := by
  unfold liftToAdjoin; rfl

@[simp, grind =]
theorem liftToAdjoin_gen {k : ℕ} {A : Matrix (Fin k) (Fin k) ℕ}
    {D : Type u} [CStarAlgebra D] {S : Fin k → D} (hS : IsCuntzKriegerFamily A S) (i : Fin k) :
    liftToAdjoin hS (gen.{u} A i) =
      ⟨S i, (StarAlgebra.adjoin ℂ (Set.range S)).le_topologicalClosure
        (StarAlgebra.subset_adjoin ℂ _ ⟨i, rfl⟩)⟩ :=
  Subtype.ext (lift_gen hS i)

/-- For every unital `C*`-algebra `D : Type u` and Cuntz–Krieger `A`-family `S : Fin k → D`, the
corestricted `⋆`-homomorphism `liftToAdjoin hS` onto
`(StarAlgebra.adjoin ℂ (Set.range S)).topologicalClosure` is **surjective**. -/
theorem surjective_liftToAdjoin {k : ℕ} {A : Matrix (Fin k) (Fin k) ℕ}
    {D : Type u} [CStarAlgebra D] {S : Fin k → D} (hS : IsCuntzKriegerFamily A S) :
    Function.Surjective (liftToAdjoin hS) := by
  have hclosed : IsClosed
      (((StarAlgebra.adjoin ℂ (Set.range S)).topologicalClosure : StarSubalgebra ℂ D) : Set D) :=
    StarSubalgebra.isClosed_topologicalClosure _
  have hadj_sub : (StarAlgebra.adjoin ℂ (Set.range S) : Set D) ⊆ Set.range (lift hS) := by
    intro d hd
    refine StarAlgebra.adjoin_induction (p := fun y _ ↦ y ∈ Set.range (lift hS))
      (fun y hy ↦ by obtain ⟨i, rfl⟩ := hy; exact ⟨gen.{u} A i, lift_gen hS i⟩)
      (fun r ↦ ⟨algebraMap ℂ _ r, AlgHomClass.commutes (lift hS) r⟩)
      (fun _ _ _ _ ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ ↦ ⟨x₁ + x₂, by rw [map_add, hx₁, hx₂]⟩)
      (fun _ _ _ _ ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ ↦ ⟨x₁ * x₂, by rw [map_mul, hx₁, hx₂]⟩)
      (fun _ _ ⟨x₁, hx₁⟩ ↦ ⟨star x₁, by rw [map_star, hx₁]⟩) hd
  refine StarAlgHom.surjective_of_denseRange ?_
  rw [Metric.denseRange_iff]; intro y ε hε
  obtain ⟨d, hd, hdist⟩ := Metric.mem_closure_iff.mp y.2 ε hε
  obtain ⟨x, rfl⟩ := hadj_sub hd
  exact ⟨x, by simpa only [Subtype.dist_eq, coe_liftToAdjoin_apply] using hdist⟩

/-! ### Circle Gauge Action on $\mathcal{O}_A$ -/

/-- The **circle gauge automorphism** $\gamma_z \in \mathrm{Aut}(\mathcal{O}_A)$ (`z : Circle`)
scaling each generator `gen A i` by `(z : ℂ)`. -/
noncomputable def gaugeAut {k : ℕ} (A : Matrix (Fin k) (Fin k) ℕ) (z : Circle) :
    CuntzKriegerAlgebra.{u} A ≃⋆ₐ[ℂ] CuntzKriegerAlgebra.{u} A :=
  let hSz := (isCuntzKriegerFamily_gen.{u} A).smul_circle z
  let hSinv := (isCuntzKriegerFamily_gen.{u} A).smul_circle z⁻¹
  have hz_inv_mul : ((z⁻¹ : Circle) : ℂ) * (z : ℂ) = 1 := by
    simpa only [Circle.coe_mul, Circle.coe_one] using
      congrArg (Subtype.val : Circle → ℂ) (inv_mul_cancel z)
  have hz_mul_inv : (z : ℂ) * ((z⁻¹ : Circle) : ℂ) = 1 := by
    simpa only [Circle.coe_mul, Circle.coe_one] using
      congrArg (Subtype.val : Circle → ℂ) (mul_inv_cancel z)
  have hleft : (lift hSinv).comp (lift hSz) = StarAlgHom.id ℂ (CuntzKriegerAlgebra.{u} A) :=
    hom_ext fun i ↦ by
      change lift hSinv (lift hSz (gen.{u} A i)) = gen.{u} A i
      rw [lift_gen, map_smul, lift_gen, smul_smul, hz_mul_inv, one_smul]
  have hright : (lift hSz).comp (lift hSinv) = StarAlgHom.id ℂ (CuntzKriegerAlgebra.{u} A) :=
    hom_ext fun i ↦ by
      change lift hSz (lift hSinv (gen.{u} A i)) = gen.{u} A i
      rw [lift_gen, map_smul, lift_gen, smul_smul, hz_inv_mul, one_smul]
  { toFun := lift hSz
    invFun := lift hSinv
    left_inv := DFunLike.congr_fun hleft
    right_inv := DFunLike.congr_fun hright
    map_mul' := map_mul _
    map_add' := map_add _
    map_smul' := map_smul _
    map_star' := map_star _ }

@[simp, grind =]
theorem gaugeAut_gen {k : ℕ} (A : Matrix (Fin k) (Fin k) ℕ) (z : Circle) (i : Fin k) :
    gaugeAut.{u} A z (gen.{u} A i) = (z : ℂ) • gen.{u} A i :=
  lift_gen ((isCuntzKriegerFamily_gen.{u} A).smul_circle z) i

@[simp, grind =]
theorem gaugeAut_symm {k : ℕ} (A : Matrix (Fin k) (Fin k) ℕ) (z : Circle) :
    (gaugeAut.{u} A z).symm = gaugeAut.{u} A z⁻¹ :=
  StarAlgEquiv.ext fun _ ↦ rfl

@[simp, grind =]
theorem gaugeAut_one_circle {k : ℕ} (A : Matrix (Fin k) (Fin k) ℕ)
    (x : CuntzKriegerAlgebra.{u} A) :
    gaugeAut.{u} A 1 x = x := by
  have heq : (gaugeAut.{u} A 1).toStarAlgHom = StarAlgHom.id ℂ (CuntzKriegerAlgebra.{u} A) :=
    hom_ext fun i ↦ by
      change gaugeAut.{u} A 1 (gen.{u} A i) = gen.{u} A i
      rw [gaugeAut_gen, Circle.coe_one, one_smul]
  exact DFunLike.congr_fun heq x

/-- Group law $\gamma_{z_1 z_2}(x) = \gamma_{z_1}(\gamma_{z_2}(x))$ for the circle gauge action on
`CuntzKriegerAlgebra.{u} A`. -/
theorem gaugeAut_mul_circle {k : ℕ} (A : Matrix (Fin k) (Fin k) ℕ) (z₁ z₂ : Circle)
    (x : CuntzKriegerAlgebra.{u} A) :
    gaugeAut.{u} A (z₁ * z₂) x = gaugeAut.{u} A z₁ (gaugeAut.{u} A z₂ x) := by
  have heq : (gaugeAut.{u} A (z₁ * z₂)).toStarAlgHom =
      (gaugeAut.{u} A z₁).toStarAlgHom.comp (gaugeAut.{u} A z₂).toStarAlgHom :=
    hom_ext fun i ↦ by
      change gaugeAut.{u} A (z₁ * z₂) (gen.{u} A i) =
        gaugeAut.{u} A z₁ (gaugeAut.{u} A z₂ (gen.{u} A i))
      rw [gaugeAut_gen, gaugeAut_gen, map_smul, gaugeAut_gen, Circle.coe_mul, smul_smul,
        mul_comm (z₁ : ℂ) (z₂ : ℂ)]
  exact DFunLike.congr_fun heq x

private lemma continuous_gaugeAut_ofWord {k : ℕ} (A : Matrix (Fin k) (Fin k) ℕ)
    (w : CKWordAlg.{u} k) :
    Continuous (fun z : Circle ↦ gaugeAut.{u} A z (ofWord.{u} A w)) := by
  refine CKWordAlg.induction_on
    (motive := fun u ↦ Continuous (fun z : Circle ↦ gaugeAut.{u} A z (ofWord.{u} A u))) w
    (by
      have h : (fun z : Circle ↦ gaugeAut.{u} A z (ofWord.{u} A 0)) = fun _ ↦ 0 :=
        funext fun _ ↦ by rw [map_zero, map_zero]
      rw [h]; exact continuous_const)
    (by
      have h : (fun z : Circle ↦ gaugeAut.{u} A z (ofWord.{u} A 1)) = fun _ ↦ 1 :=
        funext fun _ ↦ by rw [map_one, map_one]
      rw [h]; exact continuous_const)
    (fun i ↦ by
      have h : (fun z : Circle ↦ gaugeAut.{u} A z (ofWord.{u} A (CKWordAlg.genWord i))) =
          fun z : Circle ↦ (z : ℂ) • gen.{u} A i := funext fun z ↦ gaugeAut_gen A z i
      rw [h]; exact continuous_subtype_val.smul continuous_const)
    (fun i ↦ by
      have h : (fun z : Circle ↦ gaugeAut.{u} A z (ofWord.{u} A (star (CKWordAlg.genWord i)))) =
          fun z : Circle ↦ star ((z : ℂ) • gen.{u} A i) := funext fun z ↦ by
        rw [map_star, map_star]; exact congrArg star (gaugeAut_gen A z i)
      rw [h]; exact continuous_star.comp (continuous_subtype_val.smul continuous_const))
    (fun u v h₁ h₂ ↦ by
      have h : (fun z : Circle ↦ gaugeAut.{u} A z (ofWord.{u} A (u + v))) =
          fun z ↦ gaugeAut.{u} A z (ofWord.{u} A u) + gaugeAut.{u} A z (ofWord.{u} A v) :=
        funext fun _ ↦ by rw [map_add, map_add]
      rw [h]; exact h₁.add h₂)
    (fun u v h₁ h₂ ↦ by
      have h : (fun z : Circle ↦ gaugeAut.{u} A z (ofWord.{u} A (u * v))) =
          fun z ↦ gaugeAut.{u} A z (ofWord.{u} A u) * gaugeAut.{u} A z (ofWord.{u} A v) :=
        funext fun _ ↦ by rw [map_mul, map_mul]
      rw [h]; exact h₁.mul h₂)
    (fun c u ih ↦ by
      have h : (fun z : Circle ↦ gaugeAut.{u} A z (ofWord.{u} A (c • u))) =
          fun z ↦ c • gaugeAut.{u} A z (ofWord.{u} A u) :=
        funext fun _ ↦ by rw [map_smul, map_smul]
      rw [h]; exact (continuous_const : Continuous fun _ : Circle ↦ c).smul ih)

/-- **Point-norm continuity of the circle gauge action.** For every `x : CuntzKriegerAlgebra.{u} A`,
the orbit map `z ↦ gaugeAut A z x` is norm-continuous on `Circle`. -/
theorem continuous_gaugeAut_orbit {k : ℕ} (A : Matrix (Fin k) (Fin k) ℕ)
    (x : CuntzKriegerAlgebra.{u} A) :
    Continuous (fun z : Circle ↦ gaugeAut.{u} A z x) := by
  rw [Metric.continuous_iff]; intro z₀ ε hε
  obtain ⟨w, hw⟩ := (denseRange_ofWord.{u} A).exists_dist_lt x (by linarith : 0 < ε / 3)
  set y : CuntzKriegerAlgebra.{u} A := ofWord.{u} A w
  obtain ⟨δ, hδ, hcont⟩ :=
    Metric.continuous_iff.mp (continuous_gaugeAut_ofWord.{u} A w) z₀ (ε / 3) (by linarith)
  refine ⟨δ, hδ, fun z hz ↦ ?_⟩
  have h1 : dist (gaugeAut.{u} A z x) (gaugeAut.{u} A z y) < ε / 3 := by
    rw [(StarAlgEquiv.isometry (gaugeAut.{u} A z)).dist_eq]; exact hw
  have h2 : dist (gaugeAut.{u} A z y) (gaugeAut.{u} A z₀ y) < ε / 3 := hcont z hz
  have h3 : dist (gaugeAut.{u} A z₀ y) (gaugeAut.{u} A z₀ x) < ε / 3 := by
    rw [(StarAlgEquiv.isometry (gaugeAut.{u} A z₀)).dist_eq, dist_comm]; exact hw
  calc dist (gaugeAut.{u} A z x) (gaugeAut.{u} A z₀ x)
      ≤ dist (gaugeAut.{u} A z x) (gaugeAut.{u} A z y) +
          dist (gaugeAut.{u} A z y) (gaugeAut.{u} A z₀ y) +
          dist (gaugeAut.{u} A z₀ y) (gaugeAut.{u} A z₀ x) := dist_triangle4 _ _ _ _
    _ < ε := by linarith
end CuntzKriegerAlgebra

/-! ### Universal Cuntz $C^*$-Algebra $\mathcal{O}_n$ -/

/-- The **universal Cuntz $C^*$-algebra** $\mathcal{O}_n := \mathcal{O}_{\mathbf{1}_n}$ in universe
`u`. -/
@[expose] def CuntzAlgebra (n : ℕ) : Type u :=
  CuntzKriegerAlgebra.{u} (allOnesMatrix n)

/-- Definitional unfolding of `PaperLib.CuntzKrieger.CuntzAlgebra`. -/
theorem cuntzAlgebra_def (n : ℕ) :
    CuntzAlgebra.{u} n = CuntzKriegerAlgebra.{u} (allOnesMatrix n) := rfl

namespace CuntzAlgebra
/-- Unital `C*`-algebra structure on `CuntzAlgebra.{u} n`. -/
noncomputable instance instCStarAlgebra (n : ℕ) : CStarAlgebra (CuntzAlgebra.{u} n) :=
  inferInstanceAs (CStarAlgebra (CuntzKriegerAlgebra.{u} (allOnesMatrix n)))

/-- Spectral partial order on `CuntzAlgebra.{u} n`. -/
noncomputable instance instPartialOrder (n : ℕ) : PartialOrder (CuntzAlgebra.{u} n) :=
  inferInstanceAs (PartialOrder (CuntzKriegerAlgebra.{u} (allOnesMatrix n)))

/-- Spectral star-ordered ring structure on `CuntzAlgebra.{u} n`. -/
noncomputable instance instStarOrderedRing (n : ℕ) : StarOrderedRing (CuntzAlgebra.{u} n) :=
  inferInstanceAs (StarOrderedRing (CuntzKriegerAlgebra.{u} (allOnesMatrix n)))

/-- The `i`-th canonical generator $s_i \in \mathcal{O}_n$ of `CuntzAlgebra.{u} n`. -/
noncomputable def gen (n : ℕ) (i : Fin n) : CuntzAlgebra.{u} n :=
  CuntzKriegerAlgebra.gen.{u} (allOnesMatrix n) i

/-- Definitional unfolding of `CuntzAlgebra.gen`. -/
theorem gen_def (n : ℕ) (i : Fin n) :
    gen.{u} n i = CuntzKriegerAlgebra.gen.{u} (allOnesMatrix n) i := by
  unfold gen; rfl

/-- For `1 ≤ n`, the canonical generators `gen n : Fin n → CuntzAlgebra.{u} n` form a Cuntz family.
-/
theorem isCuntzFamily_gen {n : ℕ} (hn : 1 ≤ n) :
    StarAlgHom.IsCuntzFamily (gen.{u} n) := by
  unfold gen
  exact (isCuntzKriegerFamily_allOnesMatrix_iff hn).mp
    (CuntzKriegerAlgebra.isCuntzKriegerFamily_gen.{u} (allOnesMatrix n))

/-- `CuntzAlgebra.{u} n` is topologically generated as a unital `⋆`-algebra by `gen n`. -/
theorem adjoin_gen_topologicalClosure (n : ℕ) :
    (StarAlgebra.adjoin ℂ (Set.range (gen.{u} n))).topologicalClosure = ⊤ := by
  unfold gen
  exact CuntzKriegerAlgebra.adjoin_gen_topologicalClosure.{u} (allOnesMatrix n)

/-- **Universal property of $\mathcal{O}_n$.** Any Cuntz family `S : Fin n → D` in a unital
`C*`-algebra `D : Type u` lifts to a unital `⋆`-algebra homomorphism
`CuntzAlgebra.{u} n →⋆ₐ[ℂ] D` sending `gen n i` to `S i`. -/
noncomputable def lift {n : ℕ} {D : Type u} [CStarAlgebra D] {S : Fin n → D}
    (hS : StarAlgHom.IsCuntzFamily S) : CuntzAlgebra.{u} n →⋆ₐ[ℂ] D :=
  CuntzKriegerAlgebra.lift (isCuntzKriegerFamily_of_isCuntzFamily hS)

/-- Definitional unfolding of `CuntzAlgebra.lift`. -/
theorem lift_def {n : ℕ} {D : Type u} [CStarAlgebra D] {S : Fin n → D}
    (hS : StarAlgHom.IsCuntzFamily S) :
    lift hS = CuntzKriegerAlgebra.lift (isCuntzKriegerFamily_of_isCuntzFamily hS) := by
  unfold lift; rfl

@[simp, grind =]
theorem lift_gen {n : ℕ} {D : Type u} [CStarAlgebra D] {S : Fin n → D}
    (hS : StarAlgHom.IsCuntzFamily S) (i : Fin n) :
    lift hS (gen.{u} n i) = S i := by
  unfold lift gen
  exact CuntzKriegerAlgebra.lift_gen (isCuntzKriegerFamily_of_isCuntzFamily hS) i

/-- Uniqueness of unital `⋆`-homomorphisms out of `CuntzAlgebra.{u} n` agreeing on `gen n i`. -/
theorem hom_ext {n : ℕ} {D : Type*} [CStarAlgebra D]
    {φ ψ : CuntzAlgebra.{u} n →⋆ₐ[ℂ] D}
    (h : ∀ i : Fin n, φ (gen.{u} n i) = ψ (gen.{u} n i)) : φ = ψ := by
  unfold gen at h
  exact CuntzKriegerAlgebra.hom_ext h

/-- The canonical unital `⋆`-homomorphism from `CuntzAlgebra.{u} n` onto the generated unital
$C^*$-subalgebra `(StarAlgebra.adjoin ℂ (Set.range S)).topologicalClosure` of `D`. -/
noncomputable def liftToAdjoin {n : ℕ} {D : Type u} [CStarAlgebra D] {S : Fin n → D}
    (hS : StarAlgHom.IsCuntzFamily S) :
    CuntzAlgebra.{u} n →⋆ₐ[ℂ] (StarAlgebra.adjoin ℂ (Set.range S)).topologicalClosure :=
  CuntzKriegerAlgebra.liftToAdjoin (isCuntzKriegerFamily_of_isCuntzFamily hS)

/-- Definitional unfolding of `CuntzAlgebra.liftToAdjoin`. -/
theorem liftToAdjoin_def {n : ℕ} {D : Type u} [CStarAlgebra D] {S : Fin n → D}
    (hS : StarAlgHom.IsCuntzFamily S) :
    liftToAdjoin hS =
      CuntzKriegerAlgebra.liftToAdjoin (isCuntzKriegerFamily_of_isCuntzFamily hS) := by
  unfold liftToAdjoin; rfl

@[simp, grind =]
theorem coe_liftToAdjoin_apply {n : ℕ} {D : Type u} [CStarAlgebra D] {S : Fin n → D}
    (hS : StarAlgHom.IsCuntzFamily S) (x : CuntzAlgebra.{u} n) :
    (liftToAdjoin hS x : D) = lift hS x := by
  unfold liftToAdjoin lift
  exact CuntzKriegerAlgebra.coe_liftToAdjoin_apply (isCuntzKriegerFamily_of_isCuntzFamily hS) x

@[simp, grind =]
theorem liftToAdjoin_gen {n : ℕ} {D : Type u} [CStarAlgebra D] {S : Fin n → D}
    (hS : StarAlgHom.IsCuntzFamily S) (i : Fin n) :
    liftToAdjoin hS (gen.{u} n i) =
      ⟨S i, (StarAlgebra.adjoin ℂ (Set.range S)).le_topologicalClosure
        (StarAlgebra.subset_adjoin ℂ _ ⟨i, rfl⟩)⟩ := by
  unfold liftToAdjoin gen
  exact CuntzKriegerAlgebra.liftToAdjoin_gen (isCuntzKriegerFamily_of_isCuntzFamily hS) i

/-- For every Cuntz family `S : Fin n → D` in a unital `C*`-algebra `D : Type u`, the corestricted
`⋆`-homomorphism `CuntzAlgebra.liftToAdjoin hS` onto
`(StarAlgebra.adjoin ℂ (Set.range S)).topologicalClosure` is **surjective**. -/
theorem surjective_liftToAdjoin {n : ℕ} {D : Type u} [CStarAlgebra D] {S : Fin n → D}
    (hS : StarAlgHom.IsCuntzFamily S) :
    Function.Surjective (liftToAdjoin hS) := by
  unfold liftToAdjoin
  exact CuntzKriegerAlgebra.surjective_liftToAdjoin (isCuntzKriegerFamily_of_isCuntzFamily hS)

/-- The **circle gauge automorphism** $\gamma_z \in \mathrm{Aut}(\mathcal{O}_n)$ (`z : Circle`)
scaling each generator `gen n i` by `(z : ℂ)`. -/
noncomputable def gaugeAut (n : ℕ) (z : Circle) :
    CuntzAlgebra.{u} n ≃⋆ₐ[ℂ] CuntzAlgebra.{u} n :=
  CuntzKriegerAlgebra.gaugeAut.{u} (allOnesMatrix n) z

/-- Definitional unfolding of `CuntzAlgebra.gaugeAut`. -/
theorem gaugeAut_def (n : ℕ) (z : Circle) :
    gaugeAut.{u} n z = CuntzKriegerAlgebra.gaugeAut.{u} (allOnesMatrix n) z := by
  unfold gaugeAut; rfl

@[simp, grind =]
theorem gaugeAut_gen (n : ℕ) (z : Circle) (i : Fin n) :
    gaugeAut.{u} n z (gen.{u} n i) = (z : ℂ) • gen.{u} n i := by
  unfold gaugeAut gen
  exact CuntzKriegerAlgebra.gaugeAut_gen (allOnesMatrix n) z i

@[simp, grind =]
theorem gaugeAut_symm (n : ℕ) (z : Circle) :
    (gaugeAut.{u} n z).symm = gaugeAut.{u} n z⁻¹ := by
  unfold gaugeAut
  exact CuntzKriegerAlgebra.gaugeAut_symm (allOnesMatrix n) z

@[simp, grind =]
theorem gaugeAut_one_circle (n : ℕ) (x : CuntzAlgebra.{u} n) :
    gaugeAut.{u} n 1 x = x := by
  unfold gaugeAut
  exact CuntzKriegerAlgebra.gaugeAut_one_circle (allOnesMatrix n) x

/-- Group law $\gamma_{z_1 z_2}(x) = \gamma_{z_1}(\gamma_{z_2}(x))$ for the circle gauge action on
`CuntzAlgebra.{u} n`. -/
theorem gaugeAut_mul_circle (n : ℕ) (z₁ z₂ : Circle) (x : CuntzAlgebra.{u} n) :
    gaugeAut.{u} n (z₁ * z₂) x = gaugeAut.{u} n z₁ (gaugeAut.{u} n z₂ x) := by
  unfold gaugeAut
  exact CuntzKriegerAlgebra.gaugeAut_mul_circle (allOnesMatrix n) z₁ z₂ x

/-- Point-norm continuity of `z ↦ gaugeAut n z x` on `Circle`. -/
theorem continuous_gaugeAut_orbit (n : ℕ) (x : CuntzAlgebra.{u} n) :
    Continuous (fun z : Circle ↦ gaugeAut.{u} n z x) := by
  unfold gaugeAut
  exact CuntzKriegerAlgebra.continuous_gaugeAut_orbit (allOnesMatrix n) x

/-- **Nontriviality of $\mathcal{O}_n$ (`1 ≤ n`).** Every `CuntzAlgebra.{u} n` with `1 ≤ n` is
nontrivial, witnessed by lifting the `n`-adic shift Cuntz family on `ℓ²(ℕ, ℂ)`. -/
theorem nontrivial {n : ℕ} (hn : 1 ≤ n) : Nontrivial (CuntzAlgebra.{u} n) := by
  open ContinuousLinearMap in
  let B := lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2
  let D : Type u := LiftedCStar.{u} B
  let e : B ≃⋆ₐ[ℂ] D := LiftedCStar.upStarAlgEquiv.{u} B
  have hS_B : IsCuntzKriegerFamily (allOnesMatrix n) (fun i : Fin n ↦ cuntzShift n i.1) :=
    isCuntzKriegerFamily_cuntzShift hn
  have hS_D : IsCuntzKriegerFamily (allOnesMatrix n) (fun i : Fin n ↦ e (cuntzShift n i.1)) :=
    hS_B.map e.toStarAlgHom
  have hC_D : StarAlgHom.IsCuntzFamily (fun i : Fin n ↦ e (cuntzShift n i.1)) :=
    (isCuntzKriegerFamily_allOnesMatrix_iff hn).mp hS_D
  refine ⟨⟨1, 0, fun h10 ↦ ?_⟩⟩
  have hmap := congrArg (e.symm ∘ lift hC_D) h10
  simp only [Function.comp_apply, map_one, map_zero] at hmap
  have happ := congrArg (fun u : lp (fun _ : ℕ ↦ ℂ) 2 ↦ u 0)
    (DFunLike.congr_fun hmap (lp.single 2 0 (1 : ℂ)))
  simp only [one_apply_eq_self, zero_apply, lp.coeFn_zero, Pi.zero_apply] at happ
  exact one_ne_zero happ

/-- Sharpness at `n = 0`: `CuntzAlgebra.{u} 0` is a subsingleton (`1 = 0`). -/
theorem subsingleton_zero : Subsingleton (CuntzAlgebra.{u} 0) := by
  have h1 : (1 : CuntzAlgebra.{u} 0) = 0 := by
    change (1 : CuntzKriegerAlgebra.{u} (allOnesMatrix 0)) = 0
    have hsum :=
      (CuntzKriegerAlgebra.isCuntzKriegerFamily_gen.{u} (allOnesMatrix 0)).sum_mul_star
    simpa using hsum.symm
  exact subsingleton_of_zero_eq_one h1.symm
end CuntzAlgebra

end PaperLib.CuntzKrieger
