module

public import PaperLib.AlgebraicGeometry.LogCrystallineCohomology.ExactLogThickening.Thickening
public import Mathlib.Algebra.DualNumber

import Mathlib.RingTheory.DividedPowers.RatAlgebra
import Mathlib.RingTheory.DualNumber

/-!
# Kato's Charted Exactification Pushout Algebra and Dual-Number Witnesses

This module constructs Kato's charted exactification pushout algebra
`MonoidHom.exactifiedChartAlgebra α₀ f` (`C₀ ⊗_{ℤ[P]} ℤ[P^ex]`), its exactified monoid chart
`MonoidHom.exactifiedChart`, universal pushout lift `MonoidHom.exactifiedChartLift`, canonical
augmentation `MonoidHom.exactifiedChartAugmentation`, and universal bijection
`MonoidHom.exactifiedChartUniversalEquiv`, together with concrete dual-number logarithmic
divided-power thickening and exact-but-non-strict separation witnesses over `DualNumber ℤ →+* ℤ`.

## Main declarations

- `MonoidHom.exactifiedChartAlgebra`, `MonoidHom.instCommRingExactifiedChartAlgebra`,
  `MonoidHom.instAlgebraExactifiedChartAlgebra`,
  `MonoidHom.instIsScalarTowerExactifiedChartAlgebra`: Kato's charted exactification algebra
  `C₀ ⊗_{ℤ[P]} ℤ[P^ex]` and its ring and scalar-tower instances.
- `MonoidHom.exactifiedChart`, `MonoidHom.exactifiedChart_toExactification`,
  `MonoidHom.exactifiedChart_comp_toExactification`: canonical exactified monoid chart
  `f.exactification →* α₀.exactifiedChartAlgebra f`.
- `MonoidHom.exactifiedChartAlgebra_algHom_ext`, `MonoidHom.exactifiedChartLift`,
  `MonoidHom.exactifiedChartLift_algebraMap`, `MonoidHom.exactifiedChartLift_comp_toAlgHom`,
  `MonoidHom.exactifiedChartLift_exactifiedChart`,
  `MonoidHom.exactifiedChartLift_comp_exactifiedChart`: extensionality and universal pushout lift.
- `MonoidHom.exactifiedChartAugmentation`, `MonoidHom.exactifiedChartAugmentation_algebraMap`,
  `MonoidHom.exactifiedChartAugmentation_exactifiedChart`,
  `MonoidHom.exactifiedChartAugmentation_surjective`, `MonoidHom.exactifiedChartUniversalEquiv`,
  `MonoidHom.map_ker_exactifiedChartAugmentation_le`: canonical augmentation, universal equivalence,
  and kernel-mapping corollary.
- `DividedPowers.dualNumberIntKerDividedPowers`,
  `DividedPowers.isLogDPThickening_dualNumber_hollow`,
  `MonoidHom.isExactHom_and_not_isStrictLogMorphism_dualNumber`,
  `DividedPowers.not_isLogDPThickening_dualNumber_nonStrict`: nontrivial dual-number logarithmic
  divided-power thickening witness, exact-vs.-strict separation witness, and negative
  `IsLogDPThickening` witness.
-/

open scoped TensorProduct

section PrivatePushout
variable {R₀ A R₁ R₂ C : Type*} [CommRing R₀] [CommSemiring A]
  [CommRing R₁] [alg1 : Algebra R₀ R₁] [Algebra A R₁] [comm : SMulCommClass R₀ A R₁]
  [CommRing R₂] [alg2 : Algebra R₀ R₂] [CommRing C] [algC : Algebra R₀ C] [Algebra A C]
private noncomputable def pushoutInr : R₂ →ₐ[ℤ] (R₁ ⊗[R₀] R₂) :=
  AlgHom.mk Algebra.TensorProduct.includeRight.toRingHom
    (map_intCast Algebra.TensorProduct.includeRight.toRingHom)

private lemma pushoutInr_algebraMap (r : R₀) :
    pushoutInr (alg1 := alg1) (alg2 := alg2) (algebraMap R₀ R₂ r) =
      algebraMap R₁ (R₁ ⊗[R₀] R₂) (algebraMap R₀ R₁ r) := by
  change Algebra.TensorProduct.includeRight (algebraMap R₀ R₂ r) = _
  rw [Algebra.TensorProduct.includeRight_apply, ← Algebra.TensorProduct.algebraMap_apply']; rfl

private noncomputable def pushoutLiftAlgHom (h₀ : R₁ →ₐ[A] C) (g : R₂ →ₐ[R₀] C)
    (hh : ∀ r : R₀, h₀ (algebraMap R₀ R₁ r) = algebraMap R₀ C r) : (R₁ ⊗[R₀] R₂) →ₐ[A] C :=
  let φ : (R₁ ⊗[R₀] R₂) →ₐ[R₀] C := Algebra.TensorProduct.lift (AlgHom.mk h₀.toRingHom hh) g
    fun _ _ ↦ Commute.all _ _
  AlgHom.mk φ.toRingHom fun a ↦ by
    change φ (algebraMap R₁ (R₁ ⊗[R₀] R₂) (algebraMap A R₁ a)) = algebraMap A C a
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    exact h₀.commutes a

private lemma pushoutLiftAlgHom_algebraMap (h₀ : R₁ →ₐ[A] C) (g : R₂ →ₐ[R₀] C)
    (hh : ∀ r : R₀, h₀ (algebraMap R₀ R₁ r) = algebraMap R₀ C r) (c : R₁) :
    pushoutLiftAlgHom (alg1 := alg1) (alg2 := alg2) (algC := algC) (comm := comm) h₀ g hh
      (algebraMap R₁ (R₁ ⊗[R₀] R₂) c) = h₀ c := by change h₀ c * g 1 = h₀ c; rw [map_one, mul_one]

private lemma pushoutLiftAlgHom_inr (h₀ : R₁ →ₐ[A] C) (g : R₂ →ₐ[R₀] C)
    (hh : ∀ r : R₀, h₀ (algebraMap R₀ R₁ r) = algebraMap R₀ C r) (z : R₂) :
    pushoutLiftAlgHom (alg1 := alg1) (alg2 := alg2) (algC := algC) (comm := comm) h₀ g hh
      (pushoutInr (alg1 := alg1) (alg2 := alg2) z) = g z := by
  change h₀ 1 * g z = g z; rw [map_one, one_mul]
end PrivatePushout

private lemma pushout_algHom_ext {R₀ A R₁ R₂ C : Type*} [CommRing R₀] [CommSemiring A]
    [CommRing R₁] [alg1 : Algebra R₀ R₁] [Algebra A R₁] [comm : SMulCommClass R₀ A R₁]
    [CommRing R₂] [alg2 : Algebra R₀ R₂] [CommRing C] [Algebra A C] {φ₁ φ₂ : (R₁ ⊗[R₀] R₂) →ₐ[A] C}
    (hl : ∀ c₀ : R₁, φ₁ (algebraMap R₁ (R₁ ⊗[R₀] R₂) c₀) = φ₂ (algebraMap R₁ (R₁ ⊗[R₀] R₂) c₀))
    (hr : ∀ z : R₂, φ₁ (pushoutInr (alg1 := alg1) (alg2 := alg2) z) =
      φ₂ (pushoutInr (alg1 := alg1) (alg2 := alg2) z)) : φ₁ = φ₂ := by
  ext x; refine TensorProduct.inductionOn x (fun c₀ z ↦ ?_) (fun _ _ _ _ ↦ by simp [map_add, *])
  have h : (c₀ ⊗ₜ[R₀] z) = algebraMap R₁ _ c₀ * pushoutInr (alg1 := alg1) (alg2 := alg2) z := by
    simp [pushoutInr]
  rw [h, map_mul, map_mul, hl c₀, hr z]

@[expose] public section

namespace MonoidHom
section ChartedExactificationCarrier
variable {A C₀ P Q : Type*} [CommRing C₀] [CommMonoid P] [CommMonoid Q]
/-- **Kato's charted exactification algebra** `C₀^ex = C₀ ⊗_{ℤ[P]} ℤ[P^ex]`. -/
noncomputable def exactifiedChartAlgebra (α₀ : P →* C₀) (f : P →* Q) : Type _ :=
  @TensorProduct (MonoidAlgebra ℤ P) inferInstance C₀ (MonoidAlgebra ℤ f.exactification)
    inferInstance inferInstance (MonoidAlgebra.lift ℤ C₀ P α₀).toRingHom.toAlgebra.toModule
    (MonoidAlgebra.lift ℤ (MonoidAlgebra ℤ f.exactification) P
      ((MonoidAlgebra.of ℤ f.exactification).comp f.toExactification)).toRingHom.toAlgebra.toModule

/-- Commutative ring structure on `α₀.exactifiedChartAlgebra f`. -/
noncomputable instance instCommRingExactifiedChartAlgebra (α₀ : P →* C₀) (f : P →* Q) :
    CommRing (α₀.exactifiedChartAlgebra f) :=
  @Algebra.TensorProduct.instCommRing (MonoidAlgebra ℤ P) C₀ (MonoidAlgebra ℤ f.exactification)
    inferInstance inferInstance (MonoidAlgebra.lift ℤ C₀ P α₀).toRingHom.toAlgebra inferInstance
    (MonoidAlgebra.lift ℤ (MonoidAlgebra ℤ f.exactification) P
      ((MonoidAlgebra.of ℤ f.exactification).comp f.toExactification)).toRingHom.toAlgebra

/-- Scalar `A`-algebra structure on `α₀.exactifiedChartAlgebra f` from `[Algebra A C₀]`. -/
noncomputable instance (priority := 100) instAlgebraExactifiedChartAlgebra
    [CommSemiring A] [Algebra A C₀] (α₀ : P →* C₀) (f : P →* Q) :
    Algebra A (α₀.exactifiedChartAlgebra f) :=
  @Algebra.TensorProduct.leftAlgebra (MonoidAlgebra ℤ P) A C₀ (MonoidAlgebra ℤ f.exactification)
    inferInstance inferInstance (MonoidAlgebra.lift ℤ C₀ P α₀).toRingHom.toAlgebra inferInstance
    (MonoidAlgebra.lift ℤ (MonoidAlgebra ℤ f.exactification) P
      ((MonoidAlgebra.of ℤ f.exactification).comp f.toExactification)).toRingHom.toAlgebra
    inferInstance inferInstance (@SMulCommClass.mk (MonoidAlgebra ℤ P) A C₀
      (MonoidAlgebra.lift ℤ C₀ P α₀).toRingHom.toAlgebra.toSMul _ fun r s c ↦ by
        change (MonoidAlgebra.lift ℤ C₀ P α₀) r * (s • c) =
          s • ((MonoidAlgebra.lift ℤ C₀ P α₀) r * c)
        rw [Algebra.smul_def, Algebra.smul_def, mul_left_comm])

/-- Scalar-tower compatibility `A → C₀ → α₀.exactifiedChartAlgebra f`. -/
instance (priority := 100) instIsScalarTowerExactifiedChartAlgebra
    [CommSemiring A] [Algebra A C₀] (α₀ : P →* C₀) (f : P →* Q) :
    IsScalarTower A C₀ (α₀.exactifiedChartAlgebra f) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
end ChartedExactificationCarrier
end MonoidHom

end

public section

namespace MonoidHom
section ChartedExactificationAPI
variable {A B C₀ C P Q M : Type*} [CommRing C₀] [CommMonoid P] [CommMonoid Q]
@[instance_reducible] private noncomputable def chartLeftAlg (α₀ : P →* C₀) :
    Algebra (MonoidAlgebra ℤ P) C₀ :=
  (MonoidAlgebra.lift ℤ C₀ P α₀).toRingHom.toAlgebra

@[instance_reducible] private noncomputable def chartRightAlg (f : P →* Q) :
    Algebra (MonoidAlgebra ℤ P) (MonoidAlgebra ℤ f.exactification) :=
  (MonoidAlgebra.lift ℤ (MonoidAlgebra ℤ f.exactification) P
    ((MonoidAlgebra.of ℤ f.exactification).comp f.toExactification)).toRingHom.toAlgebra

private lemma chartSMulComm [CommSemiring A] [Algebra A C₀] (α₀ : P →* C₀) :
    @SMulCommClass (MonoidAlgebra ℤ P) A C₀ (chartLeftAlg α₀).toSMul _ :=
  @SMulCommClass.mk (MonoidAlgebra ℤ P) A C₀ (chartLeftAlg α₀).toSMul _ fun r s c ↦ by
    change (MonoidAlgebra.lift ℤ C₀ P α₀) r * (s • c) = s • ((MonoidAlgebra.lift ℤ C₀ P α₀) r * c)
    rw [Algebra.smul_def, Algebra.smul_def, mul_left_comm]

/-- Canonical exactified monoid chart `α₀^ex : f.exactification →* α₀.exactifiedChartAlgebra f`
sending `x ↦ 1 ⊗ e^x`. -/
noncomputable def exactifiedChart (α₀ : P →* C₀) (f : P →* Q) :
    f.exactification →* α₀.exactifiedChartAlgebra f :=
  (pushoutInr (alg1 := chartLeftAlg α₀) (alg2 := chartRightAlg f)).toRingHom.toMonoidHom.comp
    (MonoidAlgebra.of ℤ f.exactification)

/-- Compatibility of `exactifiedChart` with `toExactification` and `algebraMap C₀ _`. -/
@[simp, grind =] theorem exactifiedChart_toExactification (α₀ : P →* C₀) (f : P →* Q) (p : P) :
    α₀.exactifiedChart f (f.toExactification p) =
      algebraMap C₀ (α₀.exactifiedChartAlgebra f) (α₀ p) := by
  have h2 : (chartRightAlg f).algebraMap (MonoidAlgebra.of ℤ P p) =
      MonoidAlgebra.of ℤ f.exactification (f.toExactification p) := by
    change (MonoidAlgebra.lift ℤ _ P _) (MonoidAlgebra.of ℤ P p) = _; simp
  have h1 : (chartLeftAlg α₀).algebraMap (MonoidAlgebra.of ℤ P p) = α₀ p := by
    change (MonoidAlgebra.lift ℤ C₀ P α₀) (MonoidAlgebra.of ℤ P p) = α₀ p; simp
  exact (congrArg (pushoutInr (alg1 := chartLeftAlg α₀) (alg2 := chartRightAlg f)) h2.symm).trans
    ((pushoutInr_algebraMap (alg1 := chartLeftAlg α₀) (alg2 := chartRightAlg f) _).trans
      (congrArg (algebraMap C₀ (α₀.exactifiedChartAlgebra f)) h1))

/-- Composing `exactifiedChart` with `toExactification` equals `algebraMap C₀ _ ∘ α₀`. -/
@[simp] theorem exactifiedChart_comp_toExactification (α₀ : P →* C₀) (f : P →* Q) :
    (α₀.exactifiedChart f).comp f.toExactification =
      (algebraMap C₀ (α₀.exactifiedChartAlgebra f)).toMonoidHom.comp α₀ :=
  MonoidHom.ext (α₀.exactifiedChart_toExactification f)

section BaseAlgebra
variable [CommSemiring A] [Algebra A C₀] [CommRing C] [Algebra A C]
/-- Extensionality for `A`-algebra homomorphisms out of `α₀.exactifiedChartAlgebra f`. -/
@[ext] theorem exactifiedChartAlgebra_algHom_ext {α₀ : P →* C₀} {f : P →* Q}
    {φ₁ φ₂ : α₀.exactifiedChartAlgebra f →ₐ[A] C}
    (hC₀ : φ₁.comp (IsScalarTower.toAlgHom A C₀ _) = φ₂.comp (IsScalarTower.toAlgHom A C₀ _))
    (hchart : φ₁.toRingHom.toMonoidHom.comp (α₀.exactifiedChart f) =
      φ₂.toRingHom.toMonoidHom.comp (α₀.exactifiedChart f)) : φ₁ = φ₂ :=
  pushout_algHom_ext (alg1 := chartLeftAlg α₀) (alg2 := chartRightAlg f)
    (comm := chartSMulComm α₀) (fun c₀ ↦ DFunLike.congr_fun hC₀ c₀) fun z ↦
    DFunLike.congr_fun (MonoidAlgebra.algHom_ext (fun x ↦ DFunLike.congr_fun hchart x)
      (AlgHom.ext fun _ ↦ by simp) :
      (AlgHom.mk φ₁.toRingHom (map_intCast φ₁)).comp
        (pushoutInr (alg1 := chartLeftAlg α₀) (alg2 := chartRightAlg f)) =
      (AlgHom.mk φ₂.toRingHom (map_intCast φ₂)).comp
        (pushoutInr (alg1 := chartLeftAlg α₀) (alg2 := chartRightAlg f))) z

/-- Universal `A`-algebra pushout lift `α₀.exactifiedChartAlgebra f →ₐ[A] C`. -/
noncomputable def exactifiedChartLift (α₀ : P →* C₀) (f : P →* Q) (h₀ : C₀ →ₐ[A] C)
    (w : f.exactification →* C)
    (hw : w.comp f.toExactification = h₀.toRingHom.toMonoidHom.comp α₀) :
    α₀.exactifiedChartAlgebra f →ₐ[A] C :=
  let algC := (MonoidAlgebra.lift ℤ C P (w.comp f.toExactification)).toRingHom.toAlgebra
  let gAlg : @AlgHom (MonoidAlgebra ℤ P) (MonoidAlgebra ℤ f.exactification) C _ _ _
      (chartRightAlg f) algC :=
    @AlgHom.mk (MonoidAlgebra ℤ P) (MonoidAlgebra ℤ f.exactification) C _ _ _
      (chartRightAlg f) algC (MonoidAlgebra.lift ℤ C f.exactification w).toRingHom fun r ↦
      DFunLike.congr_fun (by ext p; simp :
        (MonoidAlgebra.lift ℤ C f.exactification w).comp (MonoidAlgebra.lift ℤ _ P _) =
          MonoidAlgebra.lift ℤ C P (w.comp f.toExactification)) r
  pushoutLiftAlgHom (alg1 := chartLeftAlg α₀) (alg2 := chartRightAlg f) (algC := algC)
    (comm := chartSMulComm α₀) h₀ gAlg fun r ↦
    DFunLike.congr_fun (by ext p; simpa using (DFunLike.congr_fun hw p).symm :
      (AlgHom.mk h₀.toRingHom (map_intCast h₀) : C₀ →ₐ[ℤ] C).comp
        (MonoidAlgebra.lift ℤ C₀ P α₀) = MonoidAlgebra.lift ℤ C P (w.comp f.toExactification)) r

/-- Evaluating `exactifiedChartLift` on `algebraMap C₀ _ c` recovers `h₀ c`. -/
@[simp, grind =] theorem exactifiedChartLift_algebraMap (α₀ : P →* C₀) (f : P →* Q)
    (h₀ : C₀ →ₐ[A] C) (w : f.exactification →* C)
    (hw : w.comp f.toExactification = h₀.toRingHom.toMonoidHom.comp α₀) (c : C₀) :
    α₀.exactifiedChartLift f h₀ w hw (algebraMap C₀ (α₀.exactifiedChartAlgebra f) c) = h₀ c :=
  pushoutLiftAlgHom_algebraMap (alg1 := chartLeftAlg α₀) (alg2 := chartRightAlg f)
    (algC := (MonoidAlgebra.lift ℤ C P (w.comp f.toExactification)).toRingHom.toAlgebra)
    (comm := chartSMulComm α₀) h₀ _ _ c

/-- Precomposing `exactifiedChartLift` with `IsScalarTower.toAlgHom A C₀ _` recovers `h₀`. -/
@[simp] theorem exactifiedChartLift_comp_toAlgHom (α₀ : P →* C₀) (f : P →* Q)
    (h₀ : C₀ →ₐ[A] C) (w : f.exactification →* C)
    (hw : w.comp f.toExactification = h₀.toRingHom.toMonoidHom.comp α₀) :
    (α₀.exactifiedChartLift f h₀ w hw).comp
      (IsScalarTower.toAlgHom A C₀ (α₀.exactifiedChartAlgebra f)) = h₀ :=
  AlgHom.ext (α₀.exactifiedChartLift_algebraMap f h₀ w hw)

/-- Evaluating `exactifiedChartLift` along `exactifiedChart` recovers `w x`. -/
@[simp, grind =] theorem exactifiedChartLift_exactifiedChart (α₀ : P →* C₀) (f : P →* Q)
    (h₀ : C₀ →ₐ[A] C) (w : f.exactification →* C)
    (hw : w.comp f.toExactification = h₀.toRingHom.toMonoidHom.comp α₀) (x : f.exactification) :
    α₀.exactifiedChartLift f h₀ w hw (α₀.exactifiedChart f x) = w x :=
  (pushoutLiftAlgHom_inr (alg1 := chartLeftAlg α₀) (alg2 := chartRightAlg f)
    (algC := (MonoidAlgebra.lift ℤ C P (w.comp f.toExactification)).toRingHom.toAlgebra)
    (comm := chartSMulComm α₀) h₀ _ _ (MonoidAlgebra.of ℤ f.exactification x)).trans
    (MonoidAlgebra.lift_of w x)

/-- Precomposing `exactifiedChartLift` with `exactifiedChart` recovers `w`. -/
theorem exactifiedChartLift_comp_exactifiedChart (α₀ : P →* C₀) (f : P →* Q)
    (h₀ : C₀ →ₐ[A] C) (w : f.exactification →* C)
    (hw : w.comp f.toExactification = h₀.toRingHom.toMonoidHom.comp α₀) :
    (α₀.exactifiedChartLift f h₀ w hw).toRingHom.toMonoidHom.comp (α₀.exactifiedChart f) = w :=
  MonoidHom.ext (α₀.exactifiedChartLift_exactifiedChart f h₀ w hw)
end BaseAlgebra

section AugmentationAndUniversal
variable [CommSemiring A] [Algebra A C₀] [CommRing B] [Algebra A B] [IsCancelMul Q]
/-- Canonical augmentation `q₀^ex : α₀.exactifiedChartAlgebra f →ₐ[A] B` extending `q₀` and
`β₀ ∘ f.exactify` when `Q` is integral. -/
noncomputable def exactifiedChartAugmentation (α₀ : P →* C₀) (f : P →* Q)
    (q₀ : C₀ →ₐ[A] B) (β₀ : Q →* B) (hq₀ : β₀.comp f = q₀.toRingHom.toMonoidHom.comp α₀) :
    α₀.exactifiedChartAlgebra f →ₐ[A] B :=
  α₀.exactifiedChartLift f q₀ (β₀.comp f.exactify)
    (by rw [MonoidHom.comp_assoc, f.exactify_comp_toExactification, hq₀])

/-- Evaluating `exactifiedChartAugmentation` on `algebraMap C₀ _ c` recovers `q₀ c`. -/
@[simp, grind =] theorem exactifiedChartAugmentation_algebraMap (α₀ : P →* C₀) (f : P →* Q)
    (q₀ : C₀ →ₐ[A] B) (β₀ : Q →* B) (hq₀ : β₀.comp f = q₀.toRingHom.toMonoidHom.comp α₀)
    (c : C₀) : α₀.exactifiedChartAugmentation f q₀ β₀ hq₀
      (algebraMap C₀ (α₀.exactifiedChartAlgebra f) c) = q₀ c :=
  α₀.exactifiedChartLift_algebraMap f q₀ (β₀.comp f.exactify) _ c

/-- Evaluating `exactifiedChartAugmentation` along `exactifiedChart` recovers
`β₀ (f.exactify x)`. -/
@[simp, grind =] theorem exactifiedChartAugmentation_exactifiedChart (α₀ : P →* C₀) (f : P →* Q)
    (q₀ : C₀ →ₐ[A] B) (β₀ : Q →* B) (hq₀ : β₀.comp f = q₀.toRingHom.toMonoidHom.comp α₀)
    (x : f.exactification) :
    α₀.exactifiedChartAugmentation f q₀ β₀ hq₀ (α₀.exactifiedChart f x) = β₀ (f.exactify x) :=
  α₀.exactifiedChartLift_exactifiedChart f q₀ (β₀.comp f.exactify) _ x

/-- When `q₀ : C₀ →ₐ[A] B` is surjective, `exactifiedChartAugmentation` is surjective. -/
theorem exactifiedChartAugmentation_surjective (α₀ : P →* C₀) (f : P →* Q)
    {q₀ : C₀ →ₐ[A] B} (hq₀_surj : Function.Surjective q₀) (β₀ : Q →* B)
    (hq₀ : β₀.comp f = q₀.toRingHom.toMonoidHom.comp α₀) :
    Function.Surjective (α₀.exactifiedChartAugmentation f q₀ β₀ hq₀) := fun b ↦
  let ⟨c₀, hc₀⟩ := hq₀_surj b
  ⟨algebraMap C₀ (α₀.exactifiedChartAlgebra f) c₀,
    (α₀.exactifiedChartAugmentation_algebraMap f q₀ β₀ hq₀ c₀).trans hc₀⟩

/-- **Universal property of Kato's charted exactification algebra**: compatible pairs
`(h₀ : C₀ →ₐ[A] C, w₀ : P →* M)` correspond bijectively to exactified pairs
`(h^ex : C₀^ex →ₐ[A] C, w̃ : P^ex →* M)` satisfying `q ∘ h^ex = q₀^ex`. -/
noncomputable def exactifiedChartUniversalEquiv [CommRing C] [Algebra A C]
    [CommMonoid M] [IsCancelMul M] (α₀ : P →* C₀) (f : P →* Q) (q₀ : C₀ →ₐ[A] B) (β₀ : Q →* B)
    (hq₀ : β₀.comp f = q₀.toRingHom.toMonoidHom.comp α₀) (q : C →ₐ[A] B) (α_C : M →* C)
    {u : M →* Q} (hu : u.IsExactHom) (hq : β₀.comp u = q.toRingHom.toMonoidHom.comp α_C) :
    { pair : (α₀.exactifiedChartAlgebra f →ₐ[A] C) × (f.exactification →* M) //
      q.comp pair.1 = α₀.exactifiedChartAugmentation f q₀ β₀ hq₀ ∧
        u.comp pair.2 = f.exactify ∧
        α_C.comp pair.2 = pair.1.toRingHom.toMonoidHom.comp (α₀.exactifiedChart f) } ≃
    { pair₀ : (C₀ →ₐ[A] C) × (P →* M) //
      q.comp pair₀.1 = q₀ ∧ u.comp pair₀.2 = f ∧
        α_C.comp pair₀.2 = pair₀.1.toRingHom.toMonoidHom.comp α₀ } where
  toFun pair := ⟨(pair.1.1.comp (IsScalarTower.toAlgHom A C₀ _), pair.1.2.comp f.toExactification),
    ⟨AlgHom.ext fun c ↦ (DFunLike.congr_fun pair.2.1 (algebraMap C₀ _ c)).trans
        (exactifiedChartAugmentation_algebraMap α₀ f q₀ β₀ hq₀ c),
     by rw [← MonoidHom.comp_assoc, pair.2.2.1, f.exactify_comp_toExactification],
     MonoidHom.ext fun p ↦ by simpa using DFunLike.congr_fun pair.2.2.2 (f.toExactification p)⟩⟩
  invFun pair₀ :=
    let wTilde := f.exactifyLift pair₀.1.2 hu pair₀.2.2.1
    have hw_compat : (α_C.comp wTilde).comp f.toExactification =
        pair₀.1.1.toRingHom.toMonoidHom.comp α₀ := by
      rw [MonoidHom.comp_assoc, f.exactifyLift_comp_toExactification, pair₀.2.2.2]
    let hEx := α₀.exactifiedChartLift f pair₀.1.1 (α_C.comp wTilde) hw_compat
    ⟨(hEx, wTilde), ⟨exactifiedChartAlgebra_algHom_ext
      (AlgHom.ext fun c ↦ by
        change q (hEx (algebraMap C₀ _ c)) =
          α₀.exactifiedChartAugmentation f q₀ β₀ hq₀ (algebraMap C₀ _ c)
        rw [exactifiedChartLift_algebraMap, exactifiedChartAugmentation_algebraMap]
        exact DFunLike.congr_fun pair₀.2.1 c)
      (MonoidHom.ext fun x ↦ by
        change q (hEx (α₀.exactifiedChart f x)) =
          α₀.exactifiedChartAugmentation f q₀ β₀ hq₀ (α₀.exactifiedChart f x)
        rw [exactifiedChartLift_exactifiedChart, exactifiedChartAugmentation_exactifiedChart]
        exact (DFunLike.congr_fun hq (wTilde x)).symm.trans (congrArg β₀
          (DFunLike.congr_fun (f.comp_exactifyLift pair₀.1.2 hu pair₀.2.2.1) x))),
      f.comp_exactifyLift pair₀.1.2 hu pair₀.2.2.1,
      (α₀.exactifiedChartLift_comp_exactifiedChart f pair₀.1.1 _ hw_compat).symm⟩⟩
  left_inv pair := by
    have hw : f.exactifyLift (pair.1.2.comp f.toExactification) hu
        (by rw [← MonoidHom.comp_assoc, pair.2.2.1, f.exactify_comp_toExactification]) =
        pair.1.2 := exactification_hom_ext
          (f.exactifyLift_comp_toExactification _ hu _)
    refine Subtype.ext (Prod.ext (exactifiedChartAlgebra_algHom_ext ?_ ?_) hw)
    · rw [exactifiedChartLift_comp_toAlgHom]
    · rw [exactifiedChartLift_comp_exactifiedChart, hw, pair.2.2.2]
  right_inv pair₀ := Subtype.ext (Prod.ext
    (α₀.exactifiedChartLift_comp_toAlgHom f pair₀.1.1 _
      (by rw [MonoidHom.comp_assoc, f.exactifyLift_comp_toExactification, pair₀.2.2.2]))
    (f.exactifyLift_comp_toExactification pair₀.1.2 hu pair₀.2.2.1))

/-- Ideal-mapping corollary of `exactifiedChartUniversalEquiv` into any ideal `K ≥ ker(q)`. -/
theorem map_ker_exactifiedChartAugmentation_le [CommRing C] [Algebra A C]
    {α₀ : P →* C₀} {f : P →* Q} {q₀ : C₀ →ₐ[A] B} {β₀ : Q →* B}
    (hq₀ : β₀.comp f = q₀.toRingHom.toMonoidHom.comp α₀)
    {q : C →ₐ[A] B} {K : Ideal C} (hK : RingHom.ker q.toRingHom ≤ K)
    {hEx : α₀.exactifiedChartAlgebra f →ₐ[A] C}
    (hh : q.comp hEx = α₀.exactifiedChartAugmentation f q₀ β₀ hq₀) :
    Ideal.map hEx.toRingHom
      (RingHom.ker (α₀.exactifiedChartAugmentation f q₀ β₀ hq₀).toRingHom) ≤ K :=
  le_trans (Ideal.map_le_iff_le_comap.mpr fun x hx ↦ by
    rw [Ideal.mem_comap, RingHom.mem_ker]; change (q.comp hEx) x = 0
    rw [hh]; exact RingHom.mem_ker.mp hx) hK
end AugmentationAndUniversal
end ChartedExactificationAPI
end MonoidHom

section DualNumberWitnesses
private lemma ker_fstHom_int_sq_eq_zero :
    (RingHom.ker (TrivSqZeroExt.fstHom ℤ ℤ ℤ).toRingHom) ^ 2 = 0 := by
  have hker : RingHom.ker (TrivSqZeroExt.fstHom ℤ ℤ ℤ).toRingHom =
      Ideal.span {(DualNumber.eps : DualNumber ℤ)} := by
    ext x
    rw [RingHom.mem_ker, Ideal.mem_span_singleton, ← DualNumber.fst_eq_zero_iff_eps_dvd]; rfl
  rw [hker, Ideal.span_singleton_pow, DualNumber.eps_pow_two]
  exact (Ideal.span_singleton_eq_bot.mpr rfl).trans Submodule.zero_eq_bot.symm

/-- Canonical square-zero divided-power structure on `ker(fstHom : DualNumber ℤ →+* ℤ)`. -/
noncomputable def DividedPowers.dualNumberIntKerDividedPowers :
    DividedPowers (RingHom.ker (TrivSqZeroExt.fstHom ℤ ℤ ℤ).toRingHom) := by
  classical exact DividedPowers.OfSquareZero.dividedPowers ker_fstHom_int_sq_eq_zero

/-- **Nontrivial positive witness for `PaperLib.DividedPowers.IsLogDPThickening`** over
`DualNumber ℤ →+* ℤ` with rank-`1` hollow logarithmic structures. -/
theorem DividedPowers.isLogDPThickening_dualNumber_hollow :
    PaperLib.DividedPowers.IsLogDPThickening (dividedPowersBot ℤ)
      DividedPowers.dualNumberIntKerDividedPowers (Units.coeHom ℤ)
      (HollowLogMonoid.hollowLogHom (DualNumber ℤ) 1) (HollowLogMonoid.hollowLogHom ℤ 1)
      (TrivSqZeroExt.fstHom ℤ ℤ ℤ).toRingHom
      (HollowLogMonoid.ofUnit.comp (Units.map (algebraMap ℤ (DualNumber ℤ)).toMonoidHom))
      (HollowLogMonoid.map (TrivSqZeroExt.fstHom ℤ ℤ ℤ).toRingHom) := by
  let q : DualNumber ℤ →+* ℤ := (TrivSqZeroExt.fstHom ℤ ℤ ℤ).toRingHom
  have hq_surj : Function.Surjective q := fun b ↦ ⟨TrivSqZeroExt.inl b, rfl⟩
  have hker_jac : RingHom.ker q ≤ Ideal.jacobson ⊥ :=
    PaperLib.RingHom.ker_le_jacobson_of_pow_eq_bot le_rfl (N := 2)
      (ker_fstHom_int_sq_eq_zero.trans Submodule.zero_eq_bot)
  have hα := HollowLogMonoid.isLogStructure_hollowLogHom (DualNumber ℤ) 1
  have hsymm : ∀ v : (DualNumber ℤ)ˣ,
      (hα.unitsEquiv.symm v : HollowLogMonoid (DualNumber ℤ) 1) = HollowLogMonoid.ofUnit v :=
    fun v ↦ hα.injOn_isUnit (by rw [hα.map_unitsEquiv_symm]; exact v.isUnit)
      (by rw [HollowLogMonoid.hollowLogHom_ofUnit]; exact v.isUnit)
      (by rw [hα.map_unitsEquiv_symm, HollowLogMonoid.hollowLogHom_ofUnit])
  refine
    { surjective := hq_surj, ker_le := le_rfl,
      dpow_mem_ker := fun _ hn _ hx ↦
        DividedPowers.dualNumberIntKerDividedPowers.dpow_mem (Nat.ne_of_gt hn) hx,
      ker_le_jacobson := hker_jac,
      isDPMorphism_algebraMap := ⟨by simp, fun {n} a ha ↦ by
        rw [Ideal.mem_bot.mp ha, map_zero]
        by_cases hn : n = 0
        · subst hn; rw [(dividedPowersBot ℤ).dpow_zero (Ideal.zero_mem _),
            DividedPowers.dualNumberIntKerDividedPowers.dpow_zero (Ideal.zero_mem _), map_one]
        · rw [(dividedPowersBot ℤ).dpow_eval_zero hn,
            DividedPowers.dualNumberIntKerDividedPowers.dpow_eval_zero hn, map_zero]⟩,
      isLogStructure_source := hα,
      isLogStructure_target := HollowLogMonoid.isLogStructure_hollowLogHom ℤ 1,
      comp_algebraMap := RingHom.ext fun _ ↦ rfl, log_comp_base := MonoidHom.ext fun u ↦ by simp,
      isStrict := (PaperLib.MonoidHom.isStrictLogMorphism_iff_surjective_and_eq_iff hα
        (HollowLogMonoid.isLogStructure_hollowLogHom ℤ 1) hq_surj hker_jac
        (HollowLogMonoid.hollowLogHom_comp_map q)).mpr ⟨fun y ↦ ?_, fun m₁ m₂ ↦ ?_⟩ }
  · obtain ⟨c, hc⟩ :=
      PaperLib.RingHom.unitsMap_surjective_of_ker_le_jacobson hq_surj hker_jac y.unit
    exact ⟨⟨y.exp, c⟩, HollowLogMonoid.ext rfl hc⟩
  · refine ⟨fun hm ↦ ?_, fun ⟨v, hv, hm₂⟩ ↦ ?_⟩
    · refine ⟨m₂.unit * m₁.unit⁻¹, ?_, ?_⟩
      · rw [← PaperLib.RingHom.mem_oneAddKerSubgroup_iff,
          ← PaperLib.RingHom.ker_unitsMap_eq_oneAddKerSubgroup q,
          MonoidHom.mem_ker, map_mul, map_inv,
          show Units.map q.toMonoidHom m₁.unit = Units.map q.toMonoidHom m₂.unit by
            simpa using congrArg HollowLogMonoid.unit hm, mul_inv_cancel]
      · rw [hsymm]
        exact HollowLogMonoid.ext
          (by rw [HollowLogMonoid.mul_exp, HollowLogMonoid.ofUnit_exp, zero_add];
              simpa using (congrArg HollowLogMonoid.exp hm).symm)
          (by rw [HollowLogMonoid.mul_unit, HollowLogMonoid.ofUnit_unit, mul_assoc, inv_mul_cancel,
              mul_one])
    · have hqv : Units.map q.toMonoidHom v = 1 :=
        MonoidHom.mem_ker.mp ((PaperLib.RingHom.ker_unitsMap_eq_oneAddKerSubgroup q).symm ▸
          PaperLib.RingHom.mem_oneAddKerSubgroup_iff.mpr hv)
      rw [hm₂, hsymm v, map_mul, HollowLogMonoid.map_ofUnit, hqv, HollowLogMonoid.ofUnit.map_one,
        one_mul]

/-- **Separation witness**: `(DualNumber ℤ)ˣ →* HollowLogMonoid ℤ 1` over the square-zero
thickening `DualNumber ℤ →+* ℤ` is an exact homomorphism of integral logarithmic monoids that is
**not** strict. -/
theorem MonoidHom.isExactHom_and_not_isStrictLogMorphism_dualNumber :
    (HollowLogMonoid.ofUnit.comp
        (Units.map (TrivSqZeroExt.fstHom ℤ ℤ ℤ).toRingHom.toMonoidHom) :
          (DualNumber ℤ)ˣ →* HollowLogMonoid ℤ 1).IsExactHom ∧
      ¬ PaperLib.MonoidHom.IsStrictLogMorphism (Units.coeHom (DualNumber ℤ))
          (HollowLogMonoid.hollowLogHom ℤ 1) (TrivSqZeroExt.fstHom ℤ ℤ ℤ).toRingHom
          (HollowLogMonoid.ofUnit.comp
            (Units.map (TrivSqZeroExt.fstHom ℤ ℤ ℤ).toRingHom.toMonoidHom)) := by
  refine ⟨MonoidHom.isExactHom_of_commGroup _, fun hstrict ↦ ?_⟩
  obtain ⟨v, hv⟩ := (hstrict.surjective (MonoidHom.isLogStructure_unitsCoeHom (DualNumber ℤ))
    (HollowLogMonoid.isLogStructure_hollowLogHom ℤ 1) (fun b ↦ ⟨TrivSqZeroExt.inl b, rfl⟩)
    (PaperLib.RingHom.ker_le_jacobson_of_pow_eq_bot le_rfl (N := 2)
      (ker_fstHom_int_sq_eq_zero.trans Submodule.zero_eq_bot)))
    (HollowLogMonoid.stdGen (0 : Fin 1))
  have hexp := congrArg (fun x : HollowLogMonoid ℤ 1 ↦ x.exp 0) hv
  simp only [MonoidHom.comp_apply, HollowLogMonoid.ofUnit_exp, Pi.zero_apply,
    HollowLogMonoid.stdGen_exp, Pi.single_eq_same] at hexp; omega

/-- **Negative witness for `PaperLib.DividedPowers.IsLogDPThickening`**: equipping the square-zero
thickening `DualNumber ℤ →+* ℤ` with the trivial logarithmic structure `(DualNumber ℤ)ˣ` on the
source and the rank-`1` hollow logarithmic structure on `ℤ` fails `IsLogDPThickening` because the
monoid morphism is not strict. -/
theorem DividedPowers.not_isLogDPThickening_dualNumber_nonStrict :
    ¬ PaperLib.DividedPowers.IsLogDPThickening (dividedPowersBot ℤ)
        DividedPowers.dualNumberIntKerDividedPowers (Units.coeHom ℤ)
        (Units.coeHom (DualNumber ℤ)) (HollowLogMonoid.hollowLogHom ℤ 1)
        (TrivSqZeroExt.fstHom ℤ ℤ ℤ).toRingHom
        (Units.map (algebraMap ℤ (DualNumber ℤ)).toMonoidHom)
        (HollowLogMonoid.ofUnit.comp
          (Units.map (TrivSqZeroExt.fstHom ℤ ℤ ℤ).toRingHom.toMonoidHom)) :=
  fun h ↦ MonoidHom.isExactHom_and_not_isStrictLogMorphism_dualNumber.2 h.isStrict
end DualNumberWitnesses
