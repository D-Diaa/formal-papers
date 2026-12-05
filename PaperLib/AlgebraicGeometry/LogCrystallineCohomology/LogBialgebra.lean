module

public import PaperLib.AlgebraicGeometry.LogCrystallineCohomology.DividedPowerEnvelope.Augmentation
public import PaperLib.AlgebraicGeometry.LogCrystallineCohomology.DividedPowerEnvelope.Envelope
public import PaperLib.AlgebraicGeometry.LogCrystallineCohomology.DividedPowerEnvelope.PolynomialModel
public import PaperLib.AlgebraicGeometry.LogCrystallineCohomology.ExactLogThickening.ChartedExactification
public import PaperLib.AlgebraicGeometry.LogCrystallineCohomology.ExactLogThickening.Exactification
public import PaperLib.AlgebraicGeometry.LogCrystallineCohomology.ExactLogThickening.Thickening
public import PaperLib.RingTheory.DividedPowerAlgebra.Prod
public import Mathlib.RingTheory.Bialgebra.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.FieldTheory.Finite.Basic

/-!
# Charted Logarithmic Divided-Power Envelopes and Logarithmic HPD Bialgebras

This module formalizes Kato's charted logarithmic divided-power envelope (`LogDPEnvelope`),
falling-factorial polynomial and endomorphism calculus (`descPochhammerEndo`,
`multiDescPochhammerEndo`), and the universal logarithmic HPD bialgebra (`logComul`,
`logBialgebra`) on `DividedPowerAlgebra B (Fin r → B)`.

## Main declarations

- `DividedPowers.exactifiedChartKer`, `DividedPowers.LogDPEnvelope` (`dpIdeal`, `dividedPowers`,
  `chart`, `augmentation`, `lift`, `universalEquiv`, `nontrivial_of_surjective`,
  `nontrivial_int_polynomial`).
- `Nat.logHPDConst`, `Nat.logHPDConst_coassoc`, `descPochhammer_succ_comp_X_add_one`,
  `descPochhammer_mul_descPochhammer_range`, `descPochhammer_mul_descPochhammer`,
  `descPochhammer_mul_descPochhammer_sum_range`, `descPochhammer_zmod_prime`.
- `Module.End.descPochhammerEndo`, `Module.End.multiDescPochhammerEndo`.
- `DividedPowerAlgebra.tensorAugIdeal`,
  `DividedPowerAlgebra.tensorDividedPowers`, `DividedPowerAlgebra.coordDpMonomial`,
  `DividedPowerAlgebra.dpMonomialBasis`, `DividedPowerAlgebra.logComulGen`,
  `DividedPowerAlgebra.logComul`, `DividedPowerAlgebra.logBialgebra`.
-/

public section

open scoped Nat Polynomial TensorProduct
open Polynomial

/-! ### 1. Kato's Charted Logarithmic Divided-Power Envelope -/

namespace DividedPowers
section LogDPEnvelope
variable {A B C₀ P Q : Type*} [CommRing A] {I : Ideal A} (hI : DividedPowers I)
  [CommRing B] [Algebra A B] [CommRing C₀] [Algebra A C₀] [CommMonoid P] [CommMonoid Q]
  [IsCancelMul Q]
/-- Kernel ideal `J^ex = ker(q₀^ex)` inside `α₀.exactifiedChartAlgebra f`. -/
@[expose] noncomputable def exactifiedChartKer (α₀ : P →* C₀) (f : P →* Q) (q₀ : C₀ →ₐ[A] B)
    (β₀ : Q →* B) (hq₀ : β₀.comp f = q₀.toRingHom.toMonoidHom.comp α₀) :
    Ideal (α₀.exactifiedChartAlgebra f) :=
  RingHom.ker (α₀.exactifiedChartAugmentation f q₀ β₀ hq₀).toRingHom

/-- Definitional equation for `DividedPowers.exactifiedChartKer` as the kernel of
`exactifiedChartAugmentation`. -/
theorem exactifiedChartKer_def (α₀ : P →* C₀) (f : P →* Q) (q₀ : C₀ →ₐ[A] B) (β₀ : Q →* B)
    (hq₀ : β₀.comp f = q₀.toRingHom.toMonoidHom.comp α₀) : exactifiedChartKer α₀ f q₀ β₀ hq₀ =
      RingHom.ker (α₀.exactifiedChartAugmentation f q₀ β₀ hq₀).toRingHom := rfl

/-- Membership in `exactifiedChartKer α₀ f q₀ β₀ hq₀` is vanishing under
`exactifiedChartAugmentation`. -/
@[simp, grind =] theorem mem_exactifiedChartKer_iff {α₀ : P →* C₀} {f : P →* Q} {q₀ : C₀ →ₐ[A] B}
    {β₀ : Q →* B} {hq₀ : β₀.comp f = q₀.toRingHom.toMonoidHom.comp α₀}
    {z : α₀.exactifiedChartAlgebra f} : z ∈ exactifiedChartKer α₀ f q₀ β₀ hq₀ ↔
      α₀.exactifiedChartAugmentation f q₀ β₀ hq₀ z = 0 := Iff.rfl

/-- **Kato's charted logarithmic divided-power envelope** `D^log_{C₀, γ_A}(q₀, f)`. -/
@[expose] noncomputable def LogDPEnvelope (α₀ : P →* C₀) (f : P →* Q) (q₀ : C₀ →ₐ[A] B)
    (β₀ : Q →* B) (hq₀ : β₀.comp f = q₀.toRingHom.toMonoidHom.comp α₀) : Type _ :=
  DPEnvelope hI (exactifiedChartKer α₀ f q₀ β₀ hq₀)
namespace LogDPEnvelope
variable (α₀ : P →* C₀) (f : P →* Q) (q₀ : C₀ →ₐ[A] B) (β₀ : Q →* B)
  (hq₀ : β₀.comp f = q₀.toRingHom.toMonoidHom.comp α₀)
/-- Commutative ring structure on `LogDPEnvelope hI α₀ f q₀ β₀ hq₀`. -/
noncomputable instance instCommRing : CommRing (LogDPEnvelope hI α₀ f q₀ β₀ hq₀) :=
  inferInstanceAs (CommRing (DPEnvelope hI (exactifiedChartKer α₀ f q₀ β₀ hq₀)))

/-- Scalar algebra structure on `LogDPEnvelope hI α₀ f q₀ β₀ hq₀` inherited from `DPEnvelope`. -/
noncomputable instance instAlgebra {R₀ : Type*} [CommSemiring R₀]
    [Algebra R₀ (DividedPowerAlgebra (α₀.exactifiedChartAlgebra f)
      (exactifiedChartKer α₀ f q₀ β₀ hq₀))] :
    Algebra R₀ (LogDPEnvelope hI α₀ f q₀ β₀ hq₀) :=
  inferInstanceAs (Algebra R₀ (DPEnvelope hI (exactifiedChartKer α₀ f q₀ β₀ hq₀)))

/-- Scalar tower compatibility on `LogDPEnvelope hI α₀ f q₀ β₀ hq₀`. -/
instance instIsScalarTower {R₀ S₀ : Type*} [CommSemiring R₀] [CommSemiring S₀] [SMul R₀ S₀]
    [Algebra R₀ (DividedPowerAlgebra (α₀.exactifiedChartAlgebra f)
      (exactifiedChartKer α₀ f q₀ β₀ hq₀))]
    [Algebra S₀ (DividedPowerAlgebra (α₀.exactifiedChartAlgebra f)
      (exactifiedChartKer α₀ f q₀ β₀ hq₀))]
    [IsScalarTower R₀ S₀ (DividedPowerAlgebra (α₀.exactifiedChartAlgebra f)
      (exactifiedChartKer α₀ f q₀ β₀ hq₀))] :
    IsScalarTower R₀ S₀ (LogDPEnvelope hI α₀ f q₀ β₀ hq₀) :=
  inferInstanceAs (IsScalarTower R₀ S₀ (DPEnvelope hI (exactifiedChartKer α₀ f q₀ β₀ hq₀)))

/-- Canonical divided-power ideal `J̄^ex` inside `LogDPEnvelope hI α₀ f q₀ β₀ hq₀`. -/
@[expose] noncomputable def dpIdeal : Ideal (LogDPEnvelope hI α₀ f q₀ β₀ hq₀) :=
  DPEnvelope.dpIdeal hI (exactifiedChartKer α₀ f q₀ β₀ hq₀)

/-- Definitional equation for `LogDPEnvelope.dpIdeal` as `DPEnvelope.dpIdeal` of
`exactifiedChartKer`. -/
theorem dpIdeal_def :
    dpIdeal hI α₀ f q₀ β₀ hq₀ = DPEnvelope.dpIdeal hI (exactifiedChartKer α₀ f q₀ β₀ hq₀) := rfl

/-- Canonical divided-power structure `δ̄` on `LogDPEnvelope.dpIdeal`. -/
@[expose] noncomputable def dividedPowers : DividedPowers (dpIdeal hI α₀ f q₀ β₀ hq₀) :=
  DPEnvelope.dividedPowers hI (exactifiedChartKer α₀ f q₀ β₀ hq₀)

/-- Definitional equation for `LogDPEnvelope.dividedPowers` as `DPEnvelope.dividedPowers` of
`exactifiedChartKer`. -/
theorem dividedPowers_def : dividedPowers hI α₀ f q₀ β₀ hq₀ =
    DPEnvelope.dividedPowers hI (exactifiedChartKer α₀ f q₀ β₀ hq₀) := rfl

/-- Canonical logarithmic monoid chart `α_log : f.exactification →* LogDPEnvelope ...`. -/
@[expose] noncomputable def chart : f.exactification →* LogDPEnvelope hI α₀ f q₀ β₀ hq₀ :=
  (algebraMap (α₀.exactifiedChartAlgebra f) (LogDPEnvelope hI α₀ f q₀ β₀ hq₀)).toMonoidHom.comp
    (α₀.exactifiedChart f)

/-- Definitional evaluation of `LogDPEnvelope.chart` via `algebraMap` and
`exactifiedChart`. -/
theorem chart_def (x : f.exactification) : chart hI α₀ f q₀ β₀ hq₀ x =
    algebraMap (α₀.exactifiedChartAlgebra f) (LogDPEnvelope hI α₀ f q₀ β₀ hq₀)
      (α₀.exactifiedChart f x) := rfl

/-- Compatibility of `LogDPEnvelope.chart` with `toExactification` and `α₀`. -/
@[simp, grind =] theorem chart_toExactification (p : P) :
    chart hI α₀ f q₀ β₀ hq₀ (f.toExactification p) =
      algebraMap C₀ (LogDPEnvelope hI α₀ f q₀ β₀ hq₀) (α₀ p) := by
  rw [chart_def, α₀.exactifiedChart_toExactification,
    ← IsScalarTower.algebraMap_apply C₀ (α₀.exactifiedChartAlgebra f)]

private lemma isDPMorphism_dividedPowersBot_of_le_ker {R S : Type*} [CommRing R] [CommRing S]
    {J : Ideal R} (hJ : DividedPowers J) {g : R →+* S} (hker : J ≤ RingHom.ker g) :
    hJ.IsDPMorphism (dividedPowersBot S) g := by
  classical
  rw [isDPMorphism_iff]; refine ⟨Ideal.map_le_iff_le_comap.mpr fun r hr ↦
    Ideal.mem_bot.mpr (hker hr), fun n hn r hr ↦ ?_⟩
  rw [show g r = 0 from hker hr, show g (hJ.dpow n r) = 0 from hker (hJ.dpow_mem hn hr),
    (dividedPowersBot S).dpow_eval_zero hn]

variable {hI q₀} in
private lemma isDPMorphism_algebraMap_B
    (hI_ker : I.map (algebraMap A C₀) ≤ RingHom.ker q₀.toRingHom) :
    hI.IsDPMorphism (dividedPowersBot B) (algebraMap A B) :=
  isDPMorphism_dividedPowersBot_of_le_ker hI fun a ha ↦ by
    have ha0 : q₀ (algebraMap A C₀ a) = 0 := hI_ker (Ideal.mem_map_of_mem _ ha)
    rwa [q₀.commutes] at ha0

/-- Canonical augmentation `LogDPEnvelope hI α₀ f q₀ β₀ hq₀ →ₐ[A] B` induced by `q₀^ex`. -/
noncomputable def augmentation
    (hI_ker : I.map (algebraMap A C₀) ≤ RingHom.ker q₀.toRingHom) :
    LogDPEnvelope hI α₀ f q₀ β₀ hq₀ →ₐ[A] B :=
  DPEnvelope.lift (dividedPowersBot B) (isDPMorphism_algebraMap_B hI_ker)
    (α₀.exactifiedChartAugmentation f q₀ β₀ hq₀)
    (Ideal.map_le_iff_le_comap.mpr fun _ hx ↦ Ideal.mem_bot.mpr hx)

/-- Evaluating `LogDPEnvelope.augmentation` on `algebraMap C₀ _ c₀` yields `q₀ c₀`. -/
@[simp, grind =] theorem augmentation_algebraMap_C₀
    (hI_ker : I.map (algebraMap A C₀) ≤ RingHom.ker q₀.toRingHom) (c₀ : C₀) :
    augmentation hI α₀ f q₀ β₀ hq₀ hI_ker
      (algebraMap C₀ (LogDPEnvelope hI α₀ f q₀ β₀ hq₀) c₀) = q₀ c₀ := by
  change DPEnvelope.lift (dividedPowersBot B) _ _ _
    (algebraMap (α₀.exactifiedChartAlgebra f) (DPEnvelope hI _) (algebraMap C₀ _ c₀)) = q₀ c₀
  rw [DPEnvelope.lift_algebraMap, α₀.exactifiedChartAugmentation_algebraMap]

/-- Evaluating `LogDPEnvelope.augmentation` on `chart ... x` yields `β₀ (f.exactify x)`. -/
@[simp, grind =] theorem augmentation_chart
    (hI_ker : I.map (algebraMap A C₀) ≤ RingHom.ker q₀.toRingHom) (x : f.exactification) :
    augmentation hI α₀ f q₀ β₀ hq₀ hI_ker (chart hI α₀ f q₀ β₀ hq₀ x) = β₀ (f.exactify x) := by
  change DPEnvelope.lift (dividedPowersBot B) _ _ _
    (algebraMap (α₀.exactifiedChartAlgebra f) (DPEnvelope hI _) (α₀.exactifiedChart f x)) = _
  rw [DPEnvelope.lift_algebraMap, α₀.exactifiedChartAugmentation_exactifiedChart]

/-- `LogDPEnvelope.augmentation` is a divided-power morphism into `(B, ⊥, dividedPowersBot B)`. -/
theorem isDPMorphism_augmentation (hI_ker : I.map (algebraMap A C₀) ≤ RingHom.ker q₀.toRingHom) :
    (dividedPowers hI α₀ f q₀ β₀ hq₀).IsDPMorphism (dividedPowersBot B)
      (augmentation hI α₀ f q₀ β₀ hq₀ hI_ker).toRingHom :=
  DPEnvelope.isDPMorphism_lift (dividedPowersBot B) _ _ _

/-- `LogDPEnvelope.augmentation` annihilates `LogDPEnvelope.dpIdeal`. -/
theorem dpIdeal_le_ker_augmentation (hI_ker : I.map (algebraMap A C₀) ≤ RingHom.ker q₀.toRingHom) :
    dpIdeal hI α₀ f q₀ β₀ hq₀ ≤ RingHom.ker (augmentation hI α₀ f q₀ β₀ hq₀ hI_ker).toRingHom :=
  Ideal.map_le_iff_le_comap.mp (isDPMorphism_augmentation hI α₀ f q₀ β₀ hq₀ hI_ker).ideal_comp
section AugmentationSurj
variable {hI α₀ f q₀ β₀ hq₀}
/-- When `q₀` is surjective, `LogDPEnvelope.augmentation` is surjective. -/
theorem augmentation_surjective (hI : DividedPowers I) (α₀ : P →* C₀) (f : P →* Q)
    {q₀ : C₀ →ₐ[A] B} (hq₀_surj : Function.Surjective q₀) (β₀ : Q →* B)
    (hq₀ : β₀.comp f = q₀.toRingHom.toMonoidHom.comp α₀)
    (hI_ker : I.map (algebraMap A C₀) ≤ RingHom.ker q₀.toRingHom) :
    Function.Surjective (augmentation hI α₀ f q₀ β₀ hq₀ hI_ker) := fun b ↦
  let ⟨c₀, hc₀⟩ := hq₀_surj b
  ⟨algebraMap C₀ _ c₀, (augmentation_algebraMap_C₀ hI α₀ f q₀ β₀ hq₀ hI_ker c₀).trans hc₀⟩

/-- When `B` is nontrivial and `q₀ : C₀ →ₐ[A] B` is surjective, `LogDPEnvelope` is nontrivial. -/
theorem nontrivial_of_surjective [Nontrivial B] (hI : DividedPowers I) (α₀ : P →* C₀) (f : P →* Q)
    {q₀ : C₀ →ₐ[A] B} (hq₀_surj : Function.Surjective q₀) (β₀ : Q →* B)
    (hq₀ : β₀.comp f = q₀.toRingHom.toMonoidHom.comp α₀)
    (hI_ker : I.map (algebraMap A C₀) ≤ RingHom.ker q₀.toRingHom) :
    Nontrivial (LogDPEnvelope hI α₀ f q₀ β₀ hq₀) :=
  (augmentation_surjective hI α₀ f hq₀_surj β₀ hq₀ hI_ker).nontrivial
end AugmentationSurj
section Universal
variable {hI α₀ f q₀ β₀ hq₀} {C M : Type*} [CommRing C] [Algebra A C] {K : Ideal C}
  [CommMonoid M] [IsCancelMul M]
private noncomputable def exactifyHom (α_C : M →* C) {u : M →* Q} (hu : u.IsExactHom)
    (h₀ : C₀ →ₐ[A] C) (w₀ : P →* M) (huw₀ : u.comp w₀ = f)
    (hαw₀ : α_C.comp w₀ = h₀.toRingHom.toMonoidHom.comp α₀) : α₀.exactifiedChartAlgebra f →ₐ[A] C :=
  α₀.exactifiedChartLift f h₀ (α_C.comp (f.exactifyLift w₀ hu huw₀))
    (by rw [MonoidHom.comp_assoc, f.exactifyLift_comp_toExactification, hαw₀])

private lemma map_ker_exactifyHom_le {q : C →ₐ[A] B} (hqK : RingHom.ker q.toRingHom ≤ K)
    (α_C : M →* C) {u : M →* Q} (hu : u.IsExactHom)
    (hq : β₀.comp u = q.toRingHom.toMonoidHom.comp α_C) (h₀ : C₀ →ₐ[A] C) (hh₀ : q.comp h₀ = q₀)
    (w₀ : P →* M) (huw₀ : u.comp w₀ = f) (hαw₀ : α_C.comp w₀ = h₀.toRingHom.toMonoidHom.comp α₀) :
    (exactifiedChartKer α₀ f q₀ β₀ hq₀).map (exactifyHom α_C hu h₀ w₀ huw₀ hαw₀).toRingHom ≤ K :=
  MonoidHom.map_ker_exactifiedChartAugmentation_le hq₀ hqK <|
    MonoidHom.exactifiedChartAlgebra_algHom_ext
      (AlgHom.ext fun c₀ ↦ (congrArg q (MonoidHom.exactifiedChartLift_algebraMap α₀ f h₀ _ _
        c₀)).trans ((DFunLike.congr_fun hh₀ c₀).trans
          (α₀.exactifiedChartAugmentation_algebraMap f q₀ β₀ hq₀ c₀).symm))
      (MonoidHom.ext fun x ↦ (congrArg q (MonoidHom.exactifiedChartLift_exactifiedChart α₀ f h₀ _ _
        x)).trans (((DFunLike.congr_fun hq (f.exactifyLift w₀ hu huw₀ x)).symm.trans
          (congrArg β₀ (DFunLike.congr_fun (f.comp_exactifyLift w₀ hu huw₀) x))).trans
            (α₀.exactifiedChartAugmentation_exactifiedChart f q₀ β₀ hq₀ x).symm))
section LiftAPI
variable (hI) (hq₀) (hK : DividedPowers K) (hAC : hI.IsDPMorphism hK (algebraMap A C))
  {q : C →ₐ[A] B} (hqK : RingHom.ker q.toRingHom ≤ K) (α_C : M →* C) {u : M →* Q}
  (hu : u.IsExactHom) (hq : β₀.comp u = q.toRingHom.toMonoidHom.comp α_C)
  (h₀ : C₀ →ₐ[A] C) (hh₀ : q.comp h₀ = q₀) (w₀ : P →* M) (huw₀ : u.comp w₀ = f)
  (hαw₀ : α_C.comp w₀ = h₀.toRingHom.toMonoidHom.comp α₀)
/-- Universal divided-power `A`-algebra lift `h̃ : LogDPEnvelope ... →ₐ[A] C` for `(h₀, w₀)`. -/
noncomputable def lift : LogDPEnvelope hI α₀ f q₀ β₀ hq₀ →ₐ[A] C :=
  DPEnvelope.lift hK hAC (exactifyHom α_C hu h₀ w₀ huw₀ hαw₀)
    (map_ker_exactifyHom_le hqK α_C hu hq h₀ hh₀ w₀ huw₀ hαw₀)

/-- `LogDPEnvelope.lift` is a divided-power morphism. -/
theorem isDPMorphism_lift : (dividedPowers hI α₀ f q₀ β₀ hq₀).IsDPMorphism hK
    (lift hI hq₀ hK hAC hqK α_C hu hq h₀ hh₀ w₀ huw₀ hαw₀).toRingHom :=
  DPEnvelope.isDPMorphism_lift hK hAC _ _

/-- Evaluating `LogDPEnvelope.lift` on `algebraMap C₀ _ c₀` yields `h₀ c₀`. -/
@[simp, grind =] theorem lift_algebraMap_C₀ (c₀ : C₀) :
    lift hI hq₀ hK hAC hqK α_C hu hq h₀ hh₀ w₀ huw₀ hαw₀
      (algebraMap C₀ (LogDPEnvelope hI α₀ f q₀ β₀ hq₀) c₀) = h₀ c₀ := by
  change DPEnvelope.lift hK hAC (exactifyHom α_C hu h₀ w₀ huw₀ hαw₀) _
    (algebraMap (α₀.exactifiedChartAlgebra f) (DPEnvelope hI _) (algebraMap C₀ _ c₀)) = h₀ c₀
  rw [DPEnvelope.lift_algebraMap, exactifyHom, MonoidHom.exactifiedChartLift_algebraMap]

/-- Evaluating `LogDPEnvelope.lift` on `chart ... x` yields
`α_C (f.exactifyLift w₀ hu huw₀ x)`. -/
@[simp, grind =] theorem lift_chart (x : f.exactification) :
    lift hI hq₀ hK hAC hqK α_C hu hq h₀ hh₀ w₀ huw₀ hαw₀ (chart hI α₀ f q₀ β₀ hq₀ x) =
      α_C (f.exactifyLift w₀ hu huw₀ x) := by
  change DPEnvelope.lift hK hAC (exactifyHom α_C hu h₀ w₀ huw₀ hαw₀) _
    (algebraMap (α₀.exactifiedChartAlgebra f) (DPEnvelope hI _) (α₀.exactifiedChart f x)) = _
  rw [DPEnvelope.lift_algebraMap, exactifyHom, MonoidHom.exactifiedChartLift_exactifiedChart,
    MonoidHom.comp_apply]

/-- Uniqueness of `(h̃, w̃)` in the universal property of `LogDPEnvelope`. -/
theorem lift_unique {h : LogDPEnvelope hI α₀ f q₀ β₀ hq₀ →ₐ[A] C}
    (hh_dp : (dividedPowers hI α₀ f q₀ β₀ hq₀).IsDPMorphism hK h.toRingHom)
    {w : f.exactification →* M} (hh_C₀ : h.comp (IsScalarTower.toAlgHom A C₀ _) = h₀)
    (hw_ext : w.comp f.toExactification = w₀)
    (hchart : α_C.comp w = h.toRingHom.toMonoidHom.comp (chart hI α₀ f q₀ β₀ hq₀)) :
    h = lift hI hq₀ hK hAC hqK α_C hu hq h₀ hh₀ w₀ huw₀ hαw₀ ∧ w = f.exactifyLift w₀ hu huw₀ := by
  have hw : w = f.exactifyLift w₀ hu huw₀ := MonoidHom.exactification_hom_ext
    (hw_ext.trans (f.exactifyLift_comp_toExactification _ hu _).symm)
  have hhEx : h.comp (IsScalarTower.toAlgHom A (α₀.exactifiedChartAlgebra f) _) =
      exactifyHom α_C hu h₀ w₀ huw₀ hαw₀ :=
    MonoidHom.exactifiedChartAlgebra_algHom_ext
      (AlgHom.ext fun c₀ ↦ (congrArg h (IsScalarTower.algebraMap_apply C₀
        (α₀.exactifiedChartAlgebra f) _ c₀).symm).trans ((DFunLike.congr_fun hh_C₀ c₀).trans
          (MonoidHom.exactifiedChartLift_algebraMap α₀ f h₀ _ _ c₀).symm))
      (MonoidHom.ext fun x ↦ (DFunLike.congr_fun hchart x).symm.trans
        ((congrArg α_C (DFunLike.congr_fun hw x)).trans
          (MonoidHom.exactifiedChartLift_exactifiedChart α₀ f h₀
            (α_C.comp (f.exactifyLift w₀ hu huw₀)) _ x).symm))
  exact ⟨DPEnvelope.lift_unique hK hAC _ _ hh_dp fun z ↦ DFunLike.congr_fun hhEx z, hw⟩
end LiftAPI
/-- **Universal property equivalence of Kato's charted logarithmic divided-power envelope**. -/
noncomputable def universalEquiv (hI : DividedPowers I) (α₀ : P →* C₀) (f : P →* Q)
    (q₀ : C₀ →ₐ[A] B) (β₀ : Q →* B) (hq₀ : β₀.comp f = q₀.toRingHom.toMonoidHom.comp α₀)
    (hK : DividedPowers K) (hAC : hI.IsDPMorphism hK (algebraMap A C)) (q : C →ₐ[A] B)
    (hqK : RingHom.ker q.toRingHom ≤ K) (α_C : M →* C) {u : M →* Q} (hu : u.IsExactHom)
    (hq : β₀.comp u = q.toRingHom.toMonoidHom.comp α_C) :
    { pair : { h : LogDPEnvelope hI α₀ f q₀ β₀ hq₀ →ₐ[A] C //
          (dividedPowers hI α₀ f q₀ β₀ hq₀).IsDPMorphism hK
            (h : LogDPEnvelope hI α₀ f q₀ β₀ hq₀ →+* C) } × (f.exactification →* M) //
      q.comp (pair.1.1.comp (IsScalarTower.toAlgHom A C₀ _)) = q₀ ∧ u.comp pair.2 = f.exactify ∧
        α_C.comp pair.2 = pair.1.1.toRingHom.toMonoidHom.comp (chart hI α₀ f q₀ β₀ hq₀) } ≃
    { pair₀ : (C₀ →ₐ[A] C) × (P →* M) // q.comp pair₀.1 = q₀ ∧ u.comp pair₀.2 = f ∧
        α_C.comp pair₀.2 = pair₀.1.toRingHom.toMonoidHom.comp α₀ } where
  toFun p := ⟨(p.1.1.1.comp (IsScalarTower.toAlgHom A C₀ _), p.1.2.comp f.toExactification),
    ⟨p.2.1, by rw [← MonoidHom.comp_assoc, p.2.2.1, f.exactify_comp_toExactification],
     MonoidHom.ext fun x ↦ (DFunLike.congr_fun p.2.2.2 (f.toExactification x)).trans
       (congrArg p.1.1.1 (chart_toExactification hI α₀ f q₀ β₀ hq₀ x))⟩⟩
  invFun p₀ := ⟨(⟨lift hI hq₀ hK hAC hqK α_C hu hq p₀.1.1 p₀.2.1 p₀.1.2 p₀.2.2.1 p₀.2.2.2,
      isDPMorphism_lift hI hq₀ hK hAC hqK α_C hu hq p₀.1.1 p₀.2.1 p₀.1.2 p₀.2.2.1 p₀.2.2.2⟩,
      f.exactifyLift p₀.1.2 hu p₀.2.2.1),
    ⟨AlgHom.ext fun c₀ ↦ (congrArg q (lift_algebraMap_C₀ hI hq₀ hK hAC hqK α_C hu hq p₀.1.1
       p₀.2.1 p₀.1.2 p₀.2.2.1 p₀.2.2.2 c₀)).trans (DFunLike.congr_fun p₀.2.1 c₀),
     f.comp_exactifyLift p₀.1.2 hu p₀.2.2.1,
     MonoidHom.ext fun x ↦ (lift_chart hI hq₀ hK hAC hqK α_C hu hq p₀.1.1 p₀.2.1 p₀.1.2
       p₀.2.2.1 p₀.2.2.2 x).symm⟩⟩
  left_inv p := by
    have huniq := lift_unique hI hq₀ hK hAC hqK α_C hu hq
      (p.1.1.1.comp (IsScalarTower.toAlgHom A C₀ _)) p.2.1 (p.1.2.comp f.toExactification)
      (by rw [← MonoidHom.comp_assoc, p.2.2.1, f.exactify_comp_toExactification])
      (MonoidHom.ext fun x ↦ (DFunLike.congr_fun p.2.2.2 (f.toExactification x)).trans
        (congrArg p.1.1.1 (chart_toExactification hI α₀ f q₀ β₀ hq₀ x))) p.1.1.2 rfl rfl p.2.2.2
    exact Subtype.ext (Prod.ext (Subtype.ext huniq.1.symm) huniq.2.symm)
  right_inv p₀ := Subtype.ext (Prod.ext
    (AlgHom.ext (lift_algebraMap_C₀ hI hq₀ hK hAC hqK α_C hu hq p₀.1.1 p₀.2.1 p₀.1.2 p₀.2.2.1
      p₀.2.2.2)) (f.exactifyLift_comp_toExactification p₀.1.2 hu p₀.2.2.1))
section UniversalSimp
variable {hK : DividedPowers K} {hAC : hI.IsDPMorphism hK (algebraMap A C)} {q : C →ₐ[A] B}
  {hqK : RingHom.ker q.toRingHom ≤ K} {α_C : M →* C} {u : M →* Q} {hu : u.IsExactHom}
  {hq : β₀.comp u = q.toRingHom.toMonoidHom.comp α_C}
/-- First component of `LogDPEnvelope.universalEquiv pair`, restricting the `A`-algebra map to
`C₀`. -/
@[simp, grind =] theorem universalEquiv_apply_fst_coe (pair) :
    (universalEquiv hI α₀ f q₀ β₀ hq₀ hK hAC q hqK α_C hu hq pair).1.1 =
      pair.1.1.1.comp (IsScalarTower.toAlgHom A C₀ _) := by rfl

/-- Second component of `LogDPEnvelope.universalEquiv pair`, restricting the monoid map to `P`. -/
@[simp, grind =] theorem universalEquiv_apply_snd (pair) :
    (universalEquiv hI α₀ f q₀ β₀ hq₀ hK hAC q hqK α_C hu hq pair).1.2 =
      pair.1.2.comp f.toExactification := by rfl

/-- Underlying `A`-algebra homomorphism in the first component of
`(LogDPEnvelope.universalEquiv ...).symm p₀`. -/
@[simp, grind =] theorem universalEquiv_symm_apply_fst_coe (p₀) :
    ((universalEquiv hI α₀ f q₀ β₀ hq₀ hK hAC q hqK α_C hu hq).symm p₀).1.1.1 =
      lift hI hq₀ hK hAC hqK α_C hu hq p₀.1.1 p₀.2.1 p₀.1.2 p₀.2.2.1 p₀.2.2.2 := by rfl

/-- Second component of `(LogDPEnvelope.universalEquiv ...).symm pair₀`, given by
`exactifyLift`. -/
@[simp, grind =] theorem universalEquiv_symm_apply_snd (pair₀) :
    ((universalEquiv hI α₀ f q₀ β₀ hq₀ hK hAC q hqK α_C hu hq).symm pair₀).1.2 =
      f.exactifyLift pair₀.1.2 hu pair₀.2.2.1 := by rfl
end UniversalSimp
omit [IsCancelMul M] in
/-- When `K = ker(q)`, `q` kills `h(dpIdeal)` and `q.comp h = LogDPEnvelope.augmentation`. -/
theorem comp_augmentation_of_ker_eq (hI_ker : I.map (algebraMap A C₀) ≤ RingHom.ker q₀.toRingHom)
    (hK : DividedPowers K) (q : C →ₐ[A] B) (α_C : M →* C) {u : M →* Q}
    (hq : β₀.comp u = q.toRingHom.toMonoidHom.comp α_C)
    {h : LogDPEnvelope hI α₀ f q₀ β₀ hq₀ →ₐ[A] C}
    (hh_dp : (dividedPowers hI α₀ f q₀ β₀ hq₀).IsDPMorphism hK h.toRingHom)
    (hK_eq : K = RingHom.ker q.toRingHom) {w : f.exactification →* M}
    (hhC₀ : q.comp (h.comp (IsScalarTower.toAlgHom A C₀ _)) = q₀) (huw : u.comp w = f.exactify)
    (hchart : α_C.comp w = h.toRingHom.toMonoidHom.comp (chart hI α₀ f q₀ β₀ hq₀)) :
    dpIdeal hI α₀ f q₀ β₀ hq₀ ≤ RingHom.ker (q.comp h).toRingHom ∧
      q.comp h = augmentation hI α₀ f q₀ β₀ hq₀ hI_ker := by
  have hker : dpIdeal hI α₀ f q₀ β₀ hq₀ ≤ RingHom.ker (q.comp h).toRingHom := fun z hz ↦ by
    have hzK : h z ∈ K := hh_dp.ideal_comp (Ideal.mem_map_of_mem h.toRingHom hz); rwa [hK_eq] at hzK
  have hdp_qh := isDPMorphism_dividedPowersBot_of_le_ker (dividedPowers hI α₀ f q₀ β₀ hq₀) hker
  have hhEx_aug : (q.comp h).comp (IsScalarTower.toAlgHom A (α₀.exactifiedChartAlgebra f) _) =
      α₀.exactifiedChartAugmentation f q₀ β₀ hq₀ :=
    MonoidHom.exactifiedChartAlgebra_algHom_ext
      (AlgHom.ext fun c₀ ↦ (congrArg (fun y ↦ q (h y)) (IsScalarTower.algebraMap_apply C₀
        (α₀.exactifiedChartAlgebra f) _ c₀).symm).trans ((DFunLike.congr_fun hhC₀ c₀).trans
          (α₀.exactifiedChartAugmentation_algebraMap f q₀ β₀ hq₀ c₀).symm))
      (MonoidHom.ext fun x ↦ (congrArg q (DFunLike.congr_fun hchart x).symm).trans
        (((DFunLike.congr_fun hq (w x)).symm.trans (congrArg β₀ (DFunLike.congr_fun huw x))).trans
          (α₀.exactifiedChartAugmentation_exactifiedChart f q₀ β₀ hq₀ x).symm))
  exact ⟨hker, DPEnvelope.lift_unique (dividedPowersBot B) (isDPMorphism_algebraMap_B hI_ker)
    (α₀.exactifiedChartAugmentation f q₀ β₀ hq₀) _ (f := q.comp h) hdp_qh
    fun z ↦ DFunLike.congr_fun hhEx_aug z⟩
end Universal
end LogDPEnvelope
end LogDPEnvelope
/-- `[Nontrivial]` witness for `LogDPEnvelope` on `ℤ[X] →ₐ[ℤ] ℤ` with non-exact `ℕ × ℕ →+ ℕ`. -/
theorem LogDPEnvelope.nontrivial_int_polynomial :
    let f : Multiplicative (ℕ × ℕ) →* Multiplicative ℕ :=
      (AddMonoidHom.fst ℕ ℕ + AddMonoidHom.snd ℕ ℕ).toMultiplicative
    let α₀ : Multiplicative (ℕ × ℕ) →* ℤ[X] :=
      { toFun := fun p ↦ X ^ (p.toAdd.1 + p.toAdd.2), map_one' := pow_zero X
        map_mul' := fun p₁ p₂ ↦ by
          change X ^ ((p₁.toAdd.1 + p₂.toAdd.1) + (p₁.toAdd.2 + p₂.toAdd.2)) = _
          rw [show (p₁.toAdd.1 + p₂.toAdd.1) + (p₁.toAdd.2 + p₂.toAdd.2) =
            (p₁.toAdd.1 + p₁.toAdd.2) + (p₂.toAdd.1 + p₂.toAdd.2) by omega, pow_add] }
    let q₀ : ℤ[X] →ₐ[ℤ] ℤ := Polynomial.aeval 1
    let β₀ : Multiplicative ℕ →* ℤ := { toFun := fun _ ↦ 1, map_one' := rfl, map_mul' := by simp }
    have hq₀ : β₀.comp f = q₀.toRingHom.toMonoidHom.comp α₀ :=
      MonoidHom.ext fun p ↦ by simp [α₀, q₀, β₀]
    ¬ f.IsExactHom ∧ Nontrivial (LogDPEnvelope (dividedPowersBot ℤ) α₀ f q₀ β₀ hq₀) := by
  intro f α₀ q₀ β₀ hq₀
  refine ⟨fun hex ↦ ?_, LogDPEnvelope.nontrivial_of_surjective (dividedPowersBot ℤ) α₀ f
    (fun b ↦ ⟨C b, aeval_C 1 b⟩) β₀ hq₀ (Ideal.map_bot.le.trans bot_le)⟩
  obtain ⟨m, hm⟩ := hex (x := Algebra.GrothendieckGroup.of (Multiplicative.ofAdd (2, 0)) /
      Algebra.GrothendieckGroup.of (Multiplicative.ofAdd (0, 1)))
    ⟨Multiplicative.ofAdd 1, by
      rw [_root_.map_div, f.grothendieckMap_of, f.grothendieckMap_of]
      have hf20 : f (Multiplicative.ofAdd (2, 0)) = Multiplicative.ofAdd (1 + 1) := rfl
      have hf01 : f (Multiplicative.ofAdd (0, 1)) = Multiplicative.ofAdd 1 := rfl
      rw [hf20, hf01, ofAdd_add, map_mul, mul_div_cancel_right]⟩
  have heq : Algebra.GrothendieckGroup.of (m * Multiplicative.ofAdd (0, 1)) =
      Algebra.GrothendieckGroup.of (Multiplicative.ofAdd (2, 0)) := by
    rw [map_mul, hm, div_mul_cancel]
  have hb : m.toAdd.2 + 1 = 0 := congrArg (fun x : Multiplicative (ℕ × ℕ) ↦ x.toAdd.2)
    (Algebra.GrothendieckGroup.of_injective heq)
  omega
end DividedPowers

/-! ### 2. Falling Factorials, Structure Constants, and Artin--Schreier Reduction -/

namespace Nat
/-- Logarithmic HPD structure constant `s_{a,b,n}` for `max a b ≤ n ≤ a + b` (`0` otherwise). -/
def logHPDConst (a b n : ℕ) : ℕ :=
  if max a b ≤ n ∧ n ≤ a + b then (a + b - n)! * a.choose (a + b - n) * b.choose (a + b - n) else 0

/-- Definitional piecewise formula for `Nat.logHPDConst a b n`. -/
theorem logHPDConst_def (a b n : ℕ) : logHPDConst a b n = if max a b ≤ n ∧ n ≤ a + b then
    (a + b - n)! * a.choose (a + b - n) * b.choose (a + b - n) else 0 := by rfl

/-- Symmetry `s_{b, a, n} = s_{a, b, n}` of `Nat.logHPDConst`. -/
theorem logHPDConst_comm (a b n : ℕ) : logHPDConst b a n = logHPDConst a b n := by
  simp only [logHPDConst_def, max_comm b a, add_comm b a]; split_ifs <;> [ring; rfl]

/-- Vanishing of `Nat.logHPDConst a b n` for `n < max a b`. -/
theorem logHPDConst_eq_zero_of_lt_max {a b n : ℕ} (h : n < max a b) : logHPDConst a b n = 0 := by
  simp [logHPDConst_def, Nat.not_le_of_gt h]

/-- Vanishing of `Nat.logHPDConst a b n` for `a + b < n`. -/
theorem logHPDConst_eq_zero_of_add_lt {a b n : ℕ} (h : a + b < n) : logHPDConst a b n = 0 := by
  simp [logHPDConst_def, Nat.not_le_of_gt h]

/-- Evaluation `Nat.logHPDConst 0 b n = if n = b then 1 else 0`. -/
@[simp, grind =] theorem logHPDConst_zero_left (b n : ℕ) :
    logHPDConst 0 b n = if n = b then 1 else 0 := by
  rw [logHPDConst_def, zero_add, Nat.zero_max]
  split_ifs with h1 h2 <;> [(subst h2; simp); omega; omega; rfl]

/-- Evaluation `Nat.logHPDConst a 0 n = if n = a then 1 else 0`. -/
@[simp, grind =] theorem logHPDConst_zero_right (a n : ℕ) :
    logHPDConst a 0 n = if n = a then 1 else 0 := by rw [logHPDConst_comm, logHPDConst_zero_left]

/-- Evaluation `Nat.logHPDConst a b 0 = if a = 0 ∧ b = 0 then 1 else 0`. -/
@[simp, grind =] theorem logHPDConst_zero_eq (a b : ℕ) :
    logHPDConst a b 0 = if a = 0 ∧ b = 0 then 1 else 0 := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [eq_comm (a := 0)]
  · simp [logHPDConst_eq_zero_of_lt_max (lt_of_lt_of_le (Nat.pos_of_ne_zero ha) (le_max_left a b)),
      ha]

/-- Evaluation of `Nat.logHPDConst 1 k n` at weight `1`. -/
theorem logHPDConst_one_left (k n : ℕ) : logHPDConst 1 k n = if k = 0 then (if n = 1 then 1 else 0)
    else if n = k then k else if n = k + 1 then 1 else 0 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [ite_eq_right_iff.mpr fun h ↦ (hk h).elim, logHPDConst_def,
      max_eq_right (Nat.one_le_iff_ne_zero.mpr hk), add_comm 1 k]
    rcases lt_trichotomy n k with hlt | rfl | hgt
    · simp [show ¬(k ≤ n ∧ n ≤ k + 1) by omega, ne_of_lt hlt, show n ≠ k + 1 by omega]
    · simp [Nat.le_succ n]
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with rfl | hgt2
      · simp [Nat.le_succ k]
      · simp [show ¬(k ≤ n ∧ n ≤ k + 1) by omega, show n ≠ k by omega, show n ≠ k + 1 by omega]
end Nat
/-- Shift identity `(T + 1)_{k + 1} = (T)_{k + 1} + (k + 1) • (T)_k` over any ring `R`. -/
theorem descPochhammer_succ_comp_X_add_one {R : Type*} [Ring R] (k : ℕ) :
    (descPochhammer R (k + 1)).comp (X + 1) =
      descPochhammer R (k + 1) + (k + 1) • descPochhammer R k := by
  suffices h : (descPochhammer ℤ (k + 1)).comp (X + 1) =
      descPochhammer ℤ (k + 1) + (k + 1) • descPochhammer ℤ k by
    simpa only [Polynomial.map_comp, Polynomial.map_add, Polynomial.map_X, Polynomial.map_one,
      nsmul_eq_mul, Polynomial.map_mul, Polynomial.map_natCast, descPochhammer_map] using
      congrArg (Polynomial.map (Int.castRingHom R)) h
  have hcomp : (descPochhammer ℤ (k + 1)).comp (X + 1) = (X + 1) * descPochhammer ℤ k := by
    rw [descPochhammer_succ_left, mul_comp, X_comp, comp_assoc, sub_comp, X_comp, one_comp,
      add_sub_cancel_right, comp_X]
  rw [hcomp, descPochhammer_succ_right, nsmul_eq_mul]; push_cast; ring

/-- Universal falling-factorial product expansion indexed by `k ∈ Finset.range (min a b + 1)`. -/
theorem descPochhammer_mul_descPochhammer_range {R : Type*} [Ring R] (a b : ℕ) :
    descPochhammer R a * descPochhammer R b = ∑ k ∈ Finset.range (min a b + 1),
      (k ! * a.choose k * b.choose k) • descPochhammer R (a + b - k) := by
  suffices h : ∀ a₀ b₀ : ℕ, descPochhammer ℤ a₀ * descPochhammer ℤ b₀ = ∑ k ∈ Finset.range (a₀ + 1),
      (k ! * a₀.choose k * b₀.choose k) • descPochhammer ℤ (a₀ + b₀ - k) by
    have hZ := (h a b).trans (Finset.sum_subset
      (Finset.range_mono (Nat.succ_le_succ (min_le_left a b))) fun k hk hnot ↦ by
        have hbk : b < k := by rw [Finset.mem_range] at hk hnot; omega
        rw [Nat.choose_eq_zero_of_lt hbk, mul_zero, zero_smul]).symm
    simpa only [Polynomial.map_mul, Polynomial.map_sum, nsmul_eq_mul, Polynomial.map_natCast,
      descPochhammer_map] using congrArg (Polynomial.map (Int.castRingHom R)) hZ
  intro a₀ b₀; induction a₀ with
  | zero => simp
  | succ a ih =>
    rw [show descPochhammer ℤ (a + 1) * descPochhammer ℤ b₀ = (descPochhammer ℤ a *
      descPochhammer ℤ b₀) * (X - (a : ℤ[X])) by rw [descPochhammer_succ_right]; ring, ih,
      Finset.sum_mul]
    have hterm : ∀ k ∈ Finset.range (a + 1),
        ((k ! * a.choose k * b₀.choose k) • descPochhammer ℤ (a + b₀ - k)) * (X - (a : ℤ[X])) =
        (k ! * a.choose k * b₀.choose k) • descPochhammer ℤ (a + 1 + b₀ - k) +
        ((k + 1)! * a.choose k * b₀.choose (k + 1)) • descPochhammer ℤ (a + b₀ - k) := fun k hk ↦ by
      have hka : k ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      by_cases hkb : k ≤ b₀
      · have hch : (k ! * a.choose k * b₀.choose k) * (b₀ - k) =
            (k + 1)! * a.choose k * b₀.choose (k + 1) := by
          rw [Nat.factorial_succ, mul_assoc (k ! * a.choose k), ← Nat.choose_succ_right_eq b₀ k]
          ring
        rw [smul_mul_assoc, show (X - (a : ℤ[X])) = (X - ((a + b₀ - k : ℕ) : ℤ[X])) +
          ((b₀ - k : ℕ) : ℤ[X]) by push_cast [le_trans hka (Nat.le_add_right a b₀), hkb]; ring,
          mul_add, ← descPochhammer_succ_right, show (a + b₀ - k) + 1 = a + 1 + b₀ - k by omega,
          smul_add]; congr 1; rw [mul_comm (descPochhammer ℤ _), ← nsmul_eq_mul, smul_smul, hch]
      · have hbk : b₀ < k := Nat.lt_of_not_ge hkb
        simp [Nat.choose_eq_zero_of_lt hbk, Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_lt hbk)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]; have h1 := Finset.sum_range_succ
      (fun k ↦ (k ! * a.choose k * b₀.choose k) • descPochhammer ℤ (a + 1 + b₀ - k)) (a + 1)
    rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self a), mul_zero, zero_mul, zero_smul,
      add_zero] at h1
    rw [← h1, Finset.sum_range_succ' _ (a + 1), Finset.sum_range_succ'
      (fun k ↦ (k ! * (a + 1).choose k * b₀.choose k) • descPochhammer ℤ (a + 1 + b₀ - k)) (a + 1)]
    simp only [Nat.factorial_zero, Nat.choose_zero_right, mul_one, Nat.sub_zero]
    rw [add_right_comm, ← Finset.sum_add_distrib]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show a + 1 + b₀ - (k + 1) = a + b₀ - k by omega, ← add_smul, Nat.choose_succ_succ]
    congr 1; ring

/-- Universal falling-factorial product expansion in terms of `Nat.logHPDConst`. -/
theorem descPochhammer_mul_descPochhammer {R : Type*} [Ring R] (a b : ℕ) :
    descPochhammer R a * descPochhammer R b =
      ∑ n ∈ Finset.Icc (max a b) (a + b), Nat.logHPDConst a b n • descPochhammer R n := by
  rw [descPochhammer_mul_descPochhammer_range]
  refine Finset.sum_bij (fun k _ ↦ a + b - k) ?_ ?_ ?_ ?_
  · intro k hk; have hkm := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have := le_trans hkm (min_le_left a b); have := le_trans hkm (min_le_right a b)
    exact Finset.mem_Icc.mpr ⟨max_le (by omega) (by omega), Nat.sub_le _ _⟩
  · intro k₁ hk₁ k₂ hk₂ heq
    have := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₁))
      (le_trans (min_le_left a b) (Nat.le_add_right a b))
    have := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₂))
      (le_trans (min_le_left a b) (Nat.le_add_right a b)); omega
  · intro n hn; obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hn
    have := le_trans (le_max_left a b) hlo; have := le_trans (le_max_right a b) hlo
    exact ⟨a + b - n, Finset.mem_range.mpr (Nat.lt_succ_of_le (le_min (by omega) (by omega))),
      by omega⟩
  · intro k hk; have hkm := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have := le_trans hkm (min_le_left a b); have := le_trans hkm (min_le_right a b)
    have hcond : max a b ≤ a + b - k ∧ a + b - k ≤ a + b :=
      ⟨max_le (by omega) (by omega), Nat.sub_le _ _⟩
    simp only [Nat.logHPDConst_def, ite_eq_left_iff.mpr fun h ↦ (h hcond).elim,
      show a + b - (a + b - k) = k by omega]

/-- Full-range form of `descPochhammer_mul_descPochhammer` over `Finset.range (N + 1)`. -/
theorem descPochhammer_mul_descPochhammer_sum_range {R : Type*} [Ring R] (a b : ℕ) {N : ℕ}
    (hN : a + b ≤ N) : descPochhammer R a * descPochhammer R b =
      ∑ n ∈ Finset.range (N + 1), Nat.logHPDConst a b n • descPochhammer R n := by
  rw [descPochhammer_mul_descPochhammer]
  refine Finset.sum_subset (fun n hn ↦ Finset.mem_range.mpr (by
    have := (Finset.mem_Icc.mp hn).2; omega)) fun n _ hnot ↦ ?_
  rw [Nat.logHPDConst_def, ite_eq_right_iff.mpr fun hcond ↦ (hnot (Finset.mem_Icc.mpr hcond)).elim,
    zero_smul]

private lemma eq_of_sum_nsmul_descPochhammer_eq : ∀ (M : ℕ) {u v : ℕ → ℕ},
    ∑ k ∈ Finset.range M, u k • descPochhammer ℤ k =
      ∑ k ∈ Finset.range M, v k • descPochhammer ℤ k → ∀ k < M, u k = v k
  | 0, _, _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | M + 1, u, v, h, k, hk => by
    have hcoeff (f : ℕ → ℕ) :
        (∑ j ∈ Finset.range (M + 1), f j • descPochhammer ℤ j).coeff M = (f M : ℤ) := by
      rw [Finset.sum_range_succ, coeff_add, ← lcoeff_apply (R := ℤ) M, map_sum,
        Finset.sum_eq_zero fun x hx ↦ by
          rw [lcoeff_apply, AddMonoidAlgebra.coeff_smul_apply, coeff_eq_zero_of_natDegree_lt
            (by rw [descPochhammer_natDegree]; exact Finset.mem_range.mp hx), smul_zero],
        zero_add, AddMonoidAlgebra.coeff_smul_apply]
      have hm := monic_descPochhammer ℤ M
      rw [Monic.def, leadingCoeff, descPochhammer_natDegree] at hm; rw [hm, nsmul_eq_mul, mul_one]
    have hM : u M = v M := Int.ofNat.inj
      ((hcoeff u).symm.trans ((congrArg (fun p ↦ p.coeff M) h).trans (hcoeff v)))
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · rw [Finset.sum_range_succ, Finset.sum_range_succ, hM] at h
      exact eq_of_sum_nsmul_descPochhammer_eq M (add_right_cancel h) k hlt
    · exact hM

/-- Coassociativity convolution identity for `Nat.logHPDConst`. -/
theorem Nat.logHPDConst_coassoc (a b c n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), Nat.logHPDConst a b m * Nat.logHPDConst m c n =
      ∑ m ∈ Finset.range (n + 1), Nat.logHPDConst a m n * Nat.logHPDConst b c m := by
  let N := a + b + c + n; have hexp (x y z : ℕ) (hxyz : x + y + z ≤ N) :
      (descPochhammer ℤ x * descPochhammer ℤ y) * descPochhammer ℤ z = ∑ k ∈ Finset.range (N + 1),
        (∑ m ∈ Finset.range (N + 1), Nat.logHPDConst x y m * Nat.logHPDConst m z k) •
          descPochhammer ℤ k := by
    rw [descPochhammer_mul_descPochhammer_sum_range x y (N := N) (by omega), Finset.sum_mul]
    have hstep : ∀ m ∈ Finset.range (N + 1),
        (Nat.logHPDConst x y m • descPochhammer ℤ m) * descPochhammer ℤ z =
          ∑ k ∈ Finset.range (N + 1),
            (Nat.logHPDConst x y m * Nat.logHPDConst m z k) • descPochhammer ℤ k := fun m _ ↦ by
      by_cases hm : m ≤ x + y
      · rw [smul_mul_assoc, descPochhammer_mul_descPochhammer_sum_range m z (N := N) (by omega),
          Finset.smul_sum]; exact Finset.sum_congr rfl fun k _ ↦ smul_smul _ _ _
      · rw [Nat.logHPDConst_eq_zero_of_add_lt (Nat.lt_of_not_ge hm)]; simp
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ (Finset.sum_smul).symm
  have h2 : descPochhammer ℤ a * (descPochhammer ℤ b * descPochhammer ℤ c) =
      ∑ k ∈ Finset.range (N + 1),
        (∑ m ∈ Finset.range (N + 1), Nat.logHPDConst a m k * Nat.logHPDConst b c m) •
          descPochhammer ℤ k := by
    rw [mul_comm (descPochhammer ℤ a), hexp b c a (by omega)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1; refine Finset.sum_congr rfl fun m _ ↦ by rw [Nat.logHPDConst_comm m a, mul_comm]
  have heq := eq_of_sum_nsmul_descPochhammer_eq (N + 1)
    ((hexp a b c (by omega)).symm.trans ((mul_assoc _ _ _).trans h2)) n (by omega)
  have htrimL : ∑ m ∈ Finset.range (n + 1), Nat.logHPDConst a b m * Nat.logHPDConst m c n =
      ∑ m ∈ Finset.range (N + 1), Nat.logHPDConst a b m * Nat.logHPDConst m c n :=
    Finset.sum_subset (Finset.range_mono (by omega)) fun m _ hnot ↦ by
      rw [Nat.logHPDConst_eq_zero_of_lt_max
        (lt_of_lt_of_le (by rw [Finset.mem_range] at hnot; omega) (le_max_left m c)), mul_zero]
  have htrimR : ∑ m ∈ Finset.range (n + 1), Nat.logHPDConst a m n * Nat.logHPDConst b c m =
      ∑ m ∈ Finset.range (N + 1), Nat.logHPDConst a m n * Nat.logHPDConst b c m :=
    Finset.sum_subset (Finset.range_mono (by omega)) fun m _ hnot ↦ by
      rw [Nat.logHPDConst_eq_zero_of_lt_max
        (lt_of_lt_of_le (by rw [Finset.mem_range] at hnot; omega) (le_max_right a m)), zero_mul]
  exact htrimL.trans (heq.trans htrimR.symm)

/-- **Artin--Schreier reduction of falling factorials**: `descPochhammer (ZMod p) p = X ^ p - X`. -/
theorem descPochhammer_zmod_prime (p : ℕ) [hp : Fact p.Prime] :
    descPochhammer (ZMod p) p = X ^ p - X := by
  have hmon2 : (X ^ p - X : (ZMod p)[X]).Monic :=
    monic_X_pow_sub (by rw [degree_X]; exact Nat.cast_lt.mpr hp.out.one_lt)
  have hroots := FiniteField.roots_X_pow_card_sub_X (ZMod p); rw [ZMod.card] at hroots
  have hcard : Multiset.card (X ^ p - X : (ZMod p)[X]).roots =
      (X ^ p - X : (ZMod p)[X]).natDegree := by
    rw [hroots, natDegree_X_pow_sub_X hp.out.one_lt, Finset.card_val, Finset.card_univ, ZMod.card]
  rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon2 hcard, hroots]
  change descPochhammer (ZMod p) p = ∏ x : ZMod p, (X - C x)
  have h1 : ∀ n : ℕ, descPochhammer (ZMod p) n = ∏ j ∈ Finset.range n, (X - C (j : ZMod p)) := by
    intro n; induction n with
    | zero => simp
    | succ n ih => simp [descPochhammer_succ_right, ih, Finset.prod_range_succ]
  rw [h1 p]; refine Finset.prod_bij (fun j _ ↦ (j : ZMod p)) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    (fun _ _ ↦ rfl)
  · intro i hi j hj hij; have hval := congrArg ZMod.val hij
    rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp hi),
      ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)] at hval
  · exact fun x _ ↦ ⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩
namespace Module.End
section FallingFactorial
variable {R E : Type*} [CommRing R] [AddCommGroup E] [Module R E]
/-- Falling-factorial endomorphism `(F)_n = aeval F (descPochhammer ℤ n)` in `Module.End R E`. -/
noncomputable def descPochhammerEndo (F : Module.End R E) (n : ℕ) : Module.End R E :=
  aeval F (descPochhammer ℤ n)

/-- Definitional evaluation formula for `descPochhammerEndo F n`. -/
theorem descPochhammerEndo_def (F : Module.End R E) (n : ℕ) :
    descPochhammerEndo F n = aeval F (descPochhammer ℤ n) := by rfl

/-- The zeroth falling-factorial endomorphism `(F)_0` is `1`. -/
@[simp, grind =] theorem descPochhammerEndo_zero (F : Module.End R E) :
    descPochhammerEndo F 0 = 1 := by simp [descPochhammerEndo_def]

/-- The first falling-factorial endomorphism `(F)_1` is `F`. -/
@[simp, grind =] theorem descPochhammerEndo_one (F : Module.End R E) :
    descPochhammerEndo F 1 = F := by simp [descPochhammerEndo_def]

/-- Right step identity `(F)_{n + 1} = (F)_n * (F - n)` in `Module.End R E`. -/
theorem descPochhammerEndo_succ_right (F : Module.End R E) (n : ℕ) :
    descPochhammerEndo F (n + 1) = descPochhammerEndo F n * (F - (n : Module.End R E)) := by
  simp [descPochhammerEndo_def, descPochhammer_succ_right]

/-- Commuted step identity `(F)_{n + 1} = (F - n) * (F)_n` in `Module.End R E`. -/
theorem descPochhammerEndo_succ_left_comm (F : Module.End R E) (n : ℕ) :
    descPochhammerEndo F (n + 1) = (F - (n : Module.End R E)) * descPochhammerEndo F n := by
  have hc : descPochhammer ℤ n * (X - (n : ℤ[X])) = (X - (n : ℤ[X])) * descPochhammer ℤ n :=
    mul_comm _ _
  have hmap : descPochhammerEndo F n * (F - (n : Module.End R E)) =
      (F - (n : Module.End R E)) * descPochhammerEndo F n := by
    simpa [descPochhammerEndo_def] using congrArg (aeval F) hc
  exact (descPochhammerEndo_succ_right F n).trans hmap

/-- Explicit product representation `(F)_n = ∏_{j=0}^{n-1} (F - j)`. -/
theorem descPochhammerEndo_eq_list_prod (F : Module.End R E) (n : ℕ) : descPochhammerEndo F n =
    (List.map (fun j : ℕ ↦ F - (j : Module.End R E)) (List.range n)).prod := by
  induction n with
  | zero => simp
  | succ n ih => rw [descPochhammerEndo_succ_right, ih, List.range_succ, List.map_append,
      List.map_singleton, List.prod_append, List.prod_singleton]

/-- If `(F)_N y = 0` and `N ≤ n`, then `(F)_n y = 0`. -/
theorem descPochhammerEndo_apply_eq_zero_of_le {F : Module.End R E} {y : E} {N n : ℕ}
    (hy : descPochhammerEndo F N y = 0) (hNn : N ≤ n) : descPochhammerEndo F n y = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hNn; induction d with
  | zero => simpa using hy
  | succ d ih => rw [Nat.add_succ, descPochhammerEndo_succ_left_comm, mul_apply_eq_comp,
      ih (Nat.le_add_right N d), map_zero]

/-- Shift identity `(F + 1)_{k + 1} = (F)_{k + 1} + (k + 1) • (F)_k` in `Module.End R E`. -/
theorem descPochhammerEndo_add_one_succ (F : Module.End R E) (k : ℕ) :
    descPochhammerEndo (F + 1) (k + 1) =
      descPochhammerEndo F (k + 1) + (k + 1) • descPochhammerEndo F k := by
  have hcomp : aeval F ((descPochhammer ℤ (k + 1)).comp (X + 1)) =
      aeval (F + 1) (descPochhammer ℤ (k + 1)) := by rw [aeval_comp, map_add, aeval_X, map_one]
  simpa [descPochhammerEndo_def, hcomp] using
    congrArg (aeval F) (descPochhammer_succ_comp_X_add_one (R := ℤ) k)

/-- Product expansion `(F)_a * (F)_b = ∑ n ∈ range (N + 1), logHPDConst a b n • (F)_n`. -/
theorem descPochhammerEndo_mul (F : Module.End R E) (a b : ℕ) {N : ℕ} (hN : a + b ≤ N) :
    descPochhammerEndo F a * descPochhammerEndo F b =
      ∑ n ∈ Finset.range (N + 1), Nat.logHPDConst a b n • descPochhammerEndo F n := by
  simpa [descPochhammerEndo_def, map_sum] using
    congrArg (aeval F) (descPochhammer_mul_descPochhammer_sum_range (R := ℤ) a b hN)

private lemma aeval_int_intertwine {E' : Type*} [AddCommGroup E'] [Module R E']
    {F : Module.End R E} {G : Module.End R E'} {L : E →ₗ[R] E'}
    (h : L.comp F = G.comp L) (p : ℤ[X]) : L.comp (aeval F p) = (aeval G p).comp L := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ => rw [map_add, LinearMap.comp_add, hp₁, hp₂, map_add, LinearMap.add_comp]
  | monomial n c =>
    have hpow : ∀ k : ℕ, L.comp (F ^ k) = (G ^ k).comp L := fun k ↦ by induction k with
      | zero => rfl
      | succ k ih =>
        change L.comp (F ^ k * F) = (G ^ k * G).comp L
        rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← LinearMap.comp_assoc, ih,
          LinearMap.comp_assoc, h, ← LinearMap.comp_assoc]
    rw [aeval_monomial, aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, smul_one_mul, smul_one_mul, LinearMap.comp_smul,
      hpow n, LinearMap.smul_comp]

/-- Linear maps intertwining `F` and `G` intertwine their falling-factorial operators. -/
theorem descPochhammerEndo_comp_eq {E' : Type*} [AddCommGroup E'] [Module R E']
    {F : Module.End R E} {G : Module.End R E'} {L : E →ₗ[R] E'} (h : L.comp F = G.comp L) (n : ℕ) :
    L.comp (descPochhammerEndo F n) = (descPochhammerEndo G n).comp L := aeval_int_intertwine h _

/-- Commuting endomorphisms `F` and `G` have commuting falling-factorial powers. -/
theorem commute_descPochhammerEndo {F G : Module.End R E} (hFG : Commute F G) (m n : ℕ) :
    Commute (descPochhammerEndo F m) (descPochhammerEndo G n) :=
  aeval_int_intertwine (aeval_int_intertwine hFG.symm.eq _).symm _

/-- Multi-index falling-factorial operator `(∇)_ν = ∏_{i=0}^{r-1} (∇_i)_{ν_i}` on `E`. -/
noncomputable def multiDescPochhammerEndo {r : ℕ} (ops : Fin r → Module.End R E) (ν : Fin r → ℕ) :
    Module.End R E := ((List.finRange r).map fun i ↦ descPochhammerEndo (ops i) (ν i)).prod

/-- Definitional ordered-product formula for `multiDescPochhammerEndo ops ν`. -/
theorem multiDescPochhammerEndo_def {r : ℕ} (ops : Fin r → Module.End R E) (ν : Fin r → ℕ) :
    multiDescPochhammerEndo ops ν =
      ((List.finRange r).map fun i ↦ descPochhammerEndo (ops i) (ν i)).prod := by rfl

/-- The multi-index falling-factorial operator at multi-index `0` is `1`. -/
@[simp, grind =] theorem multiDescPochhammerEndo_zero {r : ℕ} (ops : Fin r → Module.End R E) :
    multiDescPochhammerEndo ops 0 = 1 := by
  rw [multiDescPochhammerEndo_def]
  change (List.map (fun i : Fin r ↦ descPochhammerEndo (ops i) 0) (List.finRange r)).prod = 1
  rw [show List.map (fun i : Fin r ↦ descPochhammerEndo (ops i) 0) (List.finRange r) =
      List.replicate r 1 by simp [List.map_const'], List.prod_replicate, one_pow]

/-- Evaluating `multiDescPochhammerEndo ops` on `Pi.single i k` yields
`descPochhammerEndo (ops i) k`. -/
@[simp, grind =] theorem multiDescPochhammerEndo_single {r : ℕ} (ops : Fin r → Module.End R E)
    (i : Fin r) (k : ℕ) :
    multiDescPochhammerEndo ops (Pi.single i k) = descPochhammerEndo (ops i) k := by
  have haux : ∀ (l : List (Fin r)), l.Nodup →
      (l.map fun j ↦ descPochhammerEndo (ops j) ((Pi.single i k : Fin r → ℕ) j)).prod =
        if i ∈ l then descPochhammerEndo (ops i) k else 1 := fun l hl ↦ by
    induction l with
    | nil => simp
    | cons a t ih =>
      obtain ⟨hat, hnd⟩ := List.nodup_cons.mp hl
      simp only [List.map_cons, List.prod_cons, ih hnd, List.mem_cons]
      rcases eq_or_ne i a with rfl | hne <;> simp [*, Ne.symm]
  rw [multiDescPochhammerEndo_def, haux (List.finRange r) (List.nodup_finRange r),
    ite_eq_left_iff.mpr fun h ↦ (h (List.mem_finRange i)).elim]

/-- Linear maps intertwining each `ops i` with `ops' i` intertwine `multiDescPochhammerEndo`. -/
theorem multiDescPochhammerEndo_comp_eq {E' : Type*} [AddCommGroup E'] [Module R E'] {r : ℕ}
    {ops : Fin r → Module.End R E} {ops' : Fin r → Module.End R E'} {L : E →ₗ[R] E'}
    (h : ∀ i, L.comp (ops i) = (ops' i).comp L) (ν : Fin r → ℕ) :
    L.comp (multiDescPochhammerEndo ops ν) = (multiDescPochhammerEndo ops' ν).comp L := by
  suffices ∀ l : List (Fin r), L.comp ((l.map fun i ↦ descPochhammerEndo (ops i) (ν i)).prod) =
      ((l.map fun i ↦ descPochhammerEndo (ops' i) (ν i)).prod).comp L from this (List.finRange r)
  intro l; induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons]
    change L.comp ((descPochhammerEndo (ops a) (ν a)).comp _) =
      ((descPochhammerEndo (ops' a) (ν a)).comp _).comp L
    rw [← LinearMap.comp_assoc, descPochhammerEndo_comp_eq (h a) (ν a),
      LinearMap.comp_assoc, ih, ← LinearMap.comp_assoc]

private lemma list_prod_mul_of_commute {M : Type*} [Monoid M] {ι : Type*} (l : List ι)
    (f g : ι → M) (hcomm : ∀ i ∈ l, ∀ j ∈ l, Commute (f i) (g j)) :
    (l.map f).prod * (l.map g).prod = (l.map fun i ↦ f i * g i).prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons]
    have hgt : Commute (t.map f).prod (g a) := Commute.list_prod_left _ _ fun x hx ↦ by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      exact hcomm i (List.mem_cons_of_mem _ hi) a List.mem_cons_self
    rw [mul_assoc, ← mul_assoc (t.map f).prod, hgt.eq, mul_assoc,
      ih (fun i hi j hj ↦ hcomm i (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj)),
      ← mul_assoc]

private lemma prod_finRange_sum_eq {M : Type*} [Semiring M] :
    ∀ (r : ℕ) (S : Fin r → Finset ℕ) (T : Fin r → ℕ → M),
      ((List.finRange r).map fun i ↦ ∑ n ∈ S i, T i n).prod =
        ∑ ν ∈ Fintype.piFinset S, ((List.finRange r).map fun i ↦ T i (ν i)).prod
  | 0, _, _ => by simp
  | r + 1, S, T => by
    rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]
    change (∑ n ∈ S 0, T 0 n) * ((List.finRange r).map fun i ↦ ∑ n ∈ S i.succ, T i.succ n).prod = _
    rw [prod_finRange_sum_eq r (fun i ↦ S i.succ) (fun i ↦ T i.succ),
      Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_bij (fun p _ ↦ Fin.cons p.1 p.2) ?_ ?_ ?_ ?_
    · rintro ⟨a, g⟩ hp; obtain ⟨ha, hg⟩ := Finset.mem_product.mp hp
      rw [Fintype.mem_piFinset] at hg ⊢
      exact fun j ↦ Fin.cases (by simpa using ha) (fun i ↦ by simpa using hg i) j
    · rintro ⟨a₁, g₁⟩ _ ⟨a₂, g₂⟩ _ heq
      exact Prod.ext (by simpa using congrFun heq 0)
        (funext fun i ↦ by simpa using congrFun heq i.succ)
    · intro ν hν; rw [Fintype.mem_piFinset] at hν
      exact ⟨(ν 0, Fin.tail ν),
        Finset.mem_product.mpr ⟨hν 0, Fintype.mem_piFinset.mpr fun i ↦ hν i.succ⟩,
        Fin.cons_self_tail ν⟩
    · rintro ⟨a, g⟩ _; rw [List.map_cons, List.prod_cons, Fin.cons_zero, List.map_map]; rfl

private lemma list_prod_nsmul {M : Type*} [Semiring M] {ι : Type*} (l : List ι)
    (c : ι → ℕ) (f : ι → M) : (l.map fun i ↦ c i • f i).prod = (l.map c).prod • (l.map f).prod := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.prod_cons, ih]; rw [smul_mul_smul_comm]

/-- Product expansion of multi-index falling-factorial operators for commuting endomorphisms. -/
theorem multiDescPochhammerEndo_mul {r : ℕ} {ops : Fin r → Module.End R E}
    (hcomm : ∀ i j, Commute (ops i) (ops j)) (μ ν : Fin r → ℕ) :
    multiDescPochhammerEndo ops μ * multiDescPochhammerEndo ops ν =
      ∑ lam ∈ Fintype.piFinset (fun i : Fin r ↦ Finset.range (μ i + ν i + 1)),
        (∏ i : Fin r, Nat.logHPDConst (μ i) (ν i) (lam i)) • multiDescPochhammerEndo ops lam := by
  have h1 : ((List.finRange r).map fun i ↦
        descPochhammerEndo (ops i) (μ i) * descPochhammerEndo (ops i) (ν i)).prod =
      ((List.finRange r).map fun i ↦ ∑ n ∈ Finset.range (μ i + ν i + 1),
        Nat.logHPDConst (μ i) (ν i) n • descPochhammerEndo (ops i) n).prod :=
    congrArg List.prod (List.map_congr_left fun i _ ↦
      descPochhammerEndo_mul (ops i) (μ i) (ν i) le_rfl)
  rw [multiDescPochhammerEndo_def, multiDescPochhammerEndo_def, list_prod_mul_of_commute _ _ _
    (fun i _ j _ ↦ commute_descPochhammerEndo (hcomm i j) (μ i) (ν j)), h1, prod_finRange_sum_eq]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_; rw [list_prod_nsmul, Fin.prod_univ_def]; rfl

/-- If `(ops i₀)_{ν i₀} y = 0` and `ops` pairwise commute, then `(ops)_ν y = 0`. -/
theorem multiDescPochhammerEndo_apply_eq_zero_of_coord {r : ℕ} {ops : Fin r → Module.End R E}
    (hcomm : ∀ i j, Commute (ops i) (ops j)) {ν : Fin r → ℕ} {y : E} {i₀ : Fin r}
    (hy : descPochhammerEndo (ops i₀) (ν i₀) y = 0) : multiDescPochhammerEndo ops ν y = 0 := by
  suffices ∀ l : List (Fin r), i₀ ∈ l →
      ((l.map fun i ↦ descPochhammerEndo (ops i) (ν i)).prod) y = 0 from
    this (List.finRange r) (List.mem_finRange i₀)
  intro l himem; induction l with
  | nil => cases himem
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons]; rcases List.mem_cons.mp himem with rfl | hit
    · have hct : Commute (descPochhammerEndo (ops i₀) (ν i₀))
          ((t.map fun i ↦ descPochhammerEndo (ops i) (ν i)).prod) :=
        Commute.list_prod_right _ _ fun x hx ↦ by
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
          exact commute_descPochhammerEndo (hcomm i₀ j) _ _
      rw [hct.eq, mul_apply_eq_comp, hy, map_zero]
    · rw [mul_apply_eq_comp, ih hit, map_zero]
end FallingFactorial
end Module.End

/-! ### 3. Monomial Basis of `Γ_B(B^r)` and Logarithmic HPD Comultiplication -/

namespace DividedPowerAlgebra
section TensorProductDP
variable (R M₁ M₂ : Type*) [CommRing R] [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup M₂] [Module R M₂]
/-- Tensor-product augmentation ideal `Γ_R(M₁)₊ ⊗ Γ_R(M₂) + Γ_R(M₁) ⊗ Γ_R(M₂)₊`. -/
@[expose] noncomputable def tensorAugIdeal :
    Ideal (DividedPowerAlgebra R M₁ ⊗[R] DividedPowerAlgebra R M₂) :=
  (augmentationIdeal R M₁).map Algebra.TensorProduct.includeLeftRingHom ⊔
    (augmentationIdeal R M₂).map Algebra.TensorProduct.includeRight.toRingHom

/-- Definitional join formula for `DividedPowerAlgebra.tensorAugIdeal R M₁ M₂`. -/
theorem tensorAugIdeal_def : tensorAugIdeal R M₁ M₂ =
    (augmentationIdeal R M₁).map Algebra.TensorProduct.includeLeftRingHom ⊔
      (augmentationIdeal R M₂).map Algebra.TensorProduct.includeRight.toRingHom := rfl

/-- `prodEquiv R M₁ M₂` maps `augmentationIdeal R (M₁ × M₂)` onto `tensorAugIdeal R M₁ M₂`. -/
theorem map_prodEquiv_augmentationIdeal :
    (augmentationIdeal R (M₁ × M₂)).map (prodEquiv R M₁ M₂).toRingEquiv =
      tensorAugIdeal R M₁ M₂ := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rw [augmentationIdeal_eq_span, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨n, m, hn, rfl⟩, rfl⟩; change prodEquiv R M₁ M₂ (dp R n m) ∈ tensorAugIdeal R M₁ M₂
    rw [prodEquiv_dp]; refine Ideal.sum_mem _ fun kl hkl ↦ ?_
    have hsum := Finset.mem_antidiagonal.mp hkl; rcases eq_or_ne kl.1 0 with h1 | h1
    · rw [show dp R kl.1 m.1 ⊗ₜ[R] dp R kl.2 m.2 =
          (dp R kl.1 m.1 ⊗ₜ[R] 1) * Algebra.TensorProduct.includeRight (dp R kl.2 m.2) by simp]
      exact Ideal.mul_mem_left _ _
        (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ (dp_mem_augmentationIdeal (by omega) _)))
    · rw [show dp R kl.1 m.1 ⊗ₜ[R] dp R kl.2 m.2 = (1 ⊗ₜ[R] dp R kl.2 m.2) *
          Algebra.TensorProduct.includeLeftRingHom (dp R kl.1 m.1) by simp]
      exact Ideal.mul_mem_left _ _
        (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (dp_mem_augmentationIdeal h1 _)))
  · rw [augmentationIdeal_eq_span, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨n, m₁, hn, rfl⟩, rfl⟩; change (dp R n m₁ ⊗ₜ[R] (1 : DividedPowerAlgebra R M₂)) ∈ _
    have hinl : (prodEquiv R M₁ M₂).toRingEquiv (dp R n (m₁, 0)) = dp R n m₁ ⊗ₜ[R] 1 :=
      prodEquiv_dp_inl n m₁
    rw [← hinl]; exact Ideal.mem_map_of_mem _ (dp_mem_augmentationIdeal hn _)
  · rw [augmentationIdeal_eq_span, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨n, m₂, hn, rfl⟩, rfl⟩; change ((1 : DividedPowerAlgebra R M₁) ⊗ₜ[R] dp R n m₂) ∈ _
    have hinr : (prodEquiv R M₁ M₂).toRingEquiv (dp R n (0, m₂)) = 1 ⊗ₜ[R] dp R n m₂ :=
      prodEquiv_dp_inr n m₂
    rw [← hinr]; exact Ideal.mem_map_of_mem _ (dp_mem_augmentationIdeal hn _)

/-- Canonical divided-power structure on `tensorAugIdeal R M₁ M₂`. -/
noncomputable def tensorDividedPowers :
    DividedPowers (A := DividedPowerAlgebra R M₁ ⊗[R] DividedPowerAlgebra R M₂)
      (tensorAugIdeal R M₁ M₂) :=
  DividedPowers.ofRingEquiv (A := DividedPowerAlgebra R (M₁ × M₂))
    (B := DividedPowerAlgebra R M₁ ⊗[R] DividedPowerAlgebra R M₂)
    (e := (prodEquiv R M₁ M₂).toRingEquiv) (map_prodEquiv_augmentationIdeal R M₁ M₂)
    (augmentationDividedPowers R (M₁ × M₂))

/-- Divided powers on left tensor generators `dp R 1 m₁ ⊗ₜ[R] 1`. -/
@[simp, grind =] theorem dpow_tensorDividedPowers_dp_one_tmul_one (n : ℕ) (m₁ : M₁) :
    (tensorDividedPowers R M₁ M₂).dpow n (dp R 1 m₁ ⊗ₜ[R] 1) = dp R n m₁ ⊗ₜ[R] 1 := by
  have h1 : (prodEquiv R M₁ M₂).toRingEquiv (dp R 1 (m₁, 0)) = dp R 1 m₁ ⊗ₜ[R] 1 :=
    prodEquiv_dp_inl 1 m₁
  have hn : (prodEquiv R M₁ M₂).toRingEquiv (dp R n (m₁, 0)) = dp R n m₁ ⊗ₜ[R] 1 :=
    prodEquiv_dp_inl n m₁
  rw [← h1, ← hn, tensorDividedPowers,
    DividedPowers.ofRingEquiv_dpow_apply (A := DividedPowerAlgebra R (M₁ × M₂))
      (B := DividedPowerAlgebra R M₁ ⊗[R] DividedPowerAlgebra R M₂),
    augmentationDividedPowers_dp_one]

/-- Divided powers on right tensor generators `1 ⊗ₜ[R] dp R 1 m₂`. -/
@[simp, grind =] theorem dpow_tensorDividedPowers_one_tmul_dp_one (n : ℕ) (m₂ : M₂) :
    (tensorDividedPowers R M₁ M₂).dpow n (1 ⊗ₜ[R] dp R 1 m₂) = 1 ⊗ₜ[R] dp R n m₂ := by
  have h1 : (prodEquiv R M₁ M₂).toRingEquiv (dp R 1 (0, m₂)) = 1 ⊗ₜ[R] dp R 1 m₂ :=
    prodEquiv_dp_inr 1 m₂
  have hn : (prodEquiv R M₁ M₂).toRingEquiv (dp R n (0, m₂)) = 1 ⊗ₜ[R] dp R n m₂ :=
    prodEquiv_dp_inr n m₂
  rw [← h1, ← hn, tensorDividedPowers,
    DividedPowers.ofRingEquiv_dpow_apply (A := DividedPowerAlgebra R (M₁ × M₂))
      (B := DividedPowerAlgebra R M₁ ⊗[R] DividedPowerAlgebra R M₂),
    augmentationDividedPowers_dp_one]
end TensorProductDP
private lemma dpow_add_add_mul {C : Type*} [CommRing C] {J : Ideal C} (hJ : DividedPowers J)
    {u v : C} (hu : u ∈ J) (hv : v ∈ J) (n : ℕ) :
    hJ.dpow n (u + v + u * v) = ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
      Nat.logHPDConst a b n • (hJ.dpow a u * hJ.dpow b v) := by
  have hprod : ∀ k : ℕ, hJ.dpow k (u * v) = k ! • (hJ.dpow k u * hJ.dpow k v) := fun k ↦ by
    rw [hJ.dpow_mul hv, ← hJ.factorial_mul_dpow_eq_pow hu, mul_assoc, nsmul_eq_mul]
  rw [hJ.dpow_add (J.add_mem hu hv) (J.mul_mem_left u hv),
    show ∑ kl ∈ Finset.antidiagonal n, hJ.dpow kl.1 (u + v) * hJ.dpow kl.2 (u * v) =
      ∑ kl ∈ Finset.antidiagonal n, ∑ αβ ∈ Finset.antidiagonal kl.1,
        (kl.2 ! * (αβ.1 + kl.2).choose kl.2 * (αβ.2 + kl.2).choose kl.2) •
          (hJ.dpow (αβ.1 + kl.2) u * hJ.dpow (αβ.2 + kl.2) v) from
      Finset.sum_congr rfl fun kl _ ↦ by
        rw [hJ.dpow_add hu hv, hprod kl.2, Finset.sum_mul]
        refine Finset.sum_congr rfl fun αβ _ ↦ ?_
        rw [mul_smul_comm, mul_mul_mul_comm, hJ.mul_dpow hu, hJ.mul_dpow hv,
          Nat.choose_symm_add, Nat.choose_symm_add]; simp only [nsmul_eq_mul, Nat.cast_mul]; ring,
    Finset.sum_sigma', ← Finset.sum_product',
    (Finset.sum_subset (Finset.filter_subset (fun ab : ℕ × ℕ ↦ n ≤ ab.1 + ab.2) _)
      fun ab hab hnot ↦ by simp [Nat.logHPDConst_def, show ¬n ≤ ab.1 + ab.2 from
        fun hle ↦ hnot (Finset.mem_filter.mpr ⟨hab, hle⟩)]).symm]
  refine Finset.sum_bij (fun s _ ↦ (s.2.1 + s.1.2, s.2.2 + s.1.2)) ?_ ?_ ?_ ?_
  · intro s hs; obtain ⟨hkl, hαβ⟩ := Finset.mem_sigma.mp hs
    have := Finset.mem_antidiagonal.mp hkl; have := Finset.mem_antidiagonal.mp hαβ
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
      Finset.mem_range.mpr (by omega)⟩, by omega⟩
  · rintro ⟨⟨m₁, k₁⟩, ⟨α₁, β₁⟩⟩ hs₁ ⟨⟨m₂, k₂⟩, ⟨α₂, β₂⟩⟩ hs₂ heq
    obtain ⟨hkl₁, hαβ₁⟩ := Finset.mem_sigma.mp hs₁; obtain ⟨hkl₂, hαβ₂⟩ := Finset.mem_sigma.mp hs₂
    have hm₁ := Finset.mem_antidiagonal.mp hkl₁; have ha₁ := Finset.mem_antidiagonal.mp hαβ₁
    have hm₂ := Finset.mem_antidiagonal.mp hkl₂; have ha₂ := Finset.mem_antidiagonal.mp hαβ₂
    have heq1 := congrArg Prod.fst heq; have heq2 := congrArg Prod.snd heq
    dsimp only at hm₁ ha₁ hm₂ ha₂ heq1 heq2
    have hk : k₁ = k₂ := (by omega); have hα : α₁ = α₂ := (by omega)
    have hβ : β₁ = β₂ := (by omega); have hm : m₁ = m₂ := (by omega); subst hk hα hβ hm; rfl
  · rintro ⟨a, b⟩ hab; obtain ⟨hpr, hle⟩ := Finset.mem_filter.mp hab
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hpr
    have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb
    refine ⟨⟨(2 * n - (a + b), a + b - n), (n - b, n - a)⟩, Finset.mem_sigma.mpr
      ⟨Finset.mem_antidiagonal.mpr (by dsimp only; omega),
        Finset.mem_antidiagonal.mpr (by dsimp only; omega)⟩, ?_⟩
    dsimp only; ext <;> dsimp only <;> omega
  · intro s hs; obtain ⟨hkl, hαβ⟩ := Finset.mem_sigma.mp hs
    have := Finset.mem_antidiagonal.mp hkl; have := Finset.mem_antidiagonal.mp hαβ
    have hcond : max (s.2.1 + s.1.2) (s.2.2 + s.1.2) ≤ n ∧
        n ≤ (s.2.1 + s.1.2) + (s.2.2 + s.1.2) := ⟨max_le (by omega) (by omega), by omega⟩
    simp only [Nat.logHPDConst_def, ite_eq_left_iff.mpr fun h ↦ (h hcond).elim,
      show (s.2.1 + s.1.2) + (s.2.2 + s.1.2) - n = s.1.2 by omega]
section BasisAndLogBialgebra
variable (B : Type*) [CommRing B]
/-- Divided-power monomial `e^[ν] = ∏_{i=0}^{r-1} dp B (ν i) (Pi.single i 1)` in `Γ_B(B^r)`. -/
@[expose] noncomputable def coordDpMonomial (r : ℕ) (ν : Fin r → ℕ) :
    DividedPowerAlgebra B (Fin r → B) := ∏ i : Fin r, dp B (ν i) (Pi.single i 1)

/-- Definitional product formula for `coordDpMonomial B r ν`. -/
theorem coordDpMonomial_def (r : ℕ) (ν : Fin r → ℕ) :
    coordDpMonomial B r ν = ∏ i : Fin r, dp B (ν i) (Pi.single i 1) := rfl

/-- The divided-power monomial at multi-index `0` is `1`. -/
@[simp, grind =] theorem coordDpMonomial_zero (r : ℕ) : coordDpMonomial B r 0 = 1 := by
  simp [coordDpMonomial_def, dp_zero]

/-- A single-coordinate divided-power monomial equals `dp B n (Pi.single i 1)`. -/
@[simp, grind =] theorem coordDpMonomial_single (r : ℕ) (i : Fin r) (n : ℕ) :
    coordDpMonomial B r (Pi.single i n) = dp B n (Pi.single i 1) := by
  rw [coordDpMonomial_def, Finset.prod_eq_single i] <;>
    [simp; (intro j _ hne; simp [Pi.single_eq_of_ne hne, dp_zero]); simp]

/-- Augmentation of `coordDpMonomial B r ν` is `1` at `ν = 0` and `0` otherwise. -/
@[simp, grind =] theorem augmentation_dpMonomial (r : ℕ) (ν : Fin r → ℕ) :
    augmentation B (Fin r → B) (coordDpMonomial B r ν) = if ν = 0 then 1 else 0 := by
  rw [coordDpMonomial_def, map_prod]; simp_rw [augmentation_dp]; split_ifs with h0
  · subst h0; simp
  · have ⟨i, hi⟩ : ∃ i, ν i ≠ 0 := by by_contra! hall; exact h0 (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

private noncomputable def finZeroEquiv : DividedPowerAlgebra B (Fin 0 → B) ≃ₐ[B] B :=
  AlgEquiv.ofAlgHom (augmentation B (Fin 0 → B)) (Algebra.ofId B _)
    (AlgHom.ext (augmentation B (Fin 0 → B)).commutes) (algHom_ext fun n m ↦ by
      have hm : m = 0 := Subsingleton.elim m 0; subst hm; rcases eq_or_ne n 0 with rfl | hn <;>
        [simp [dp_zero]; rw [dp_null_of_ne_zero hn, map_zero, map_zero]])

/-- Free `B`-module basis `{e^[ν]}_{ν : Fin r → ℕ}` of `DividedPowerAlgebra B (Fin r → B)`. -/
noncomputable def dpMonomialBasis : (r : ℕ) →
    Module.Basis (Fin r → ℕ) B (DividedPowerAlgebra B (Fin r → B))
  | 0 => (Module.Basis.singleton (Fin 0 → ℕ) B).map (finZeroEquiv B).symm.toLinearEquiv
  | r + 1 => let splitLin : (Fin (r + 1) → B) ≃ₗ[B] B × (Fin r → B) :=
      (Fin.consLinearEquiv B (fun _ : Fin (r + 1) ↦ B)).symm
    (((rankOneBasis B).tensorProduct (dpMonomialBasis r)).reindex (Fin.consEquiv fun _ ↦ ℕ)).map
        ((mapEquiv splitLin).trans (prodEquiv B B (Fin r → B))).symm.toLinearEquiv

/-- Evaluating `dpMonomialBasis B r` at `ν` yields `coordDpMonomial B r ν`. -/
@[simp, grind =] theorem dpMonomialBasis_apply (r : ℕ) (ν : Fin r → ℕ) :
    dpMonomialBasis B r ν = coordDpMonomial B r ν := by
  induction r with
  | zero => simp [dpMonomialBasis, coordDpMonomial_def, finZeroEquiv]
  | succ r ih =>
    rw [dpMonomialBasis]
    simp only [Module.Basis.map_apply, AlgEquiv.toLinearEquiv_apply, AlgEquiv.symm_trans_apply,
      Module.Basis.reindex_apply, Fin.consEquiv_symm_apply, Module.Basis.tensorProduct_apply',
      rankOneBasis_apply, ih, prodEquiv_symm_tmul]
    change (map B (Fin.consLinearEquiv B (fun _ : Fin (r + 1) ↦ B)).toLinearMap)
        (map B (LinearMap.inl B B (Fin r → B)) (dp B (ν 0) 1) *
          map B (LinearMap.inr B B (Fin r → B)) (coordDpMonomial B r (Fin.tail ν))) =
      coordDpMonomial B (r + 1) ν
    rw [coordDpMonomial_def, coordDpMonomial_def, Fin.prod_univ_succ, map_mul, map_apply_dp,
      map_apply_dp, map_prod, map_prod]; congr 1
    · congr 1; ext j; exact Fin.cases (by simp) (fun _ ↦ by simp) j
    · refine Finset.prod_congr rfl fun i _ ↦ ?_; rw [map_apply_dp, map_apply_dp]; congr 1
      ext j; exact Fin.cases (by simp) (fun _ ↦ by simp [Pi.single_apply, Fin.succ_inj]) j

/-- Basis coordinates of `coordDpMonomial B r ν` in `dpMonomialBasis B r`. -/
@[simp, grind =] theorem dpMonomialBasis_repr_dpMonomial (r : ℕ) (ν : Fin r → ℕ) :
    (dpMonomialBasis B r).repr (coordDpMonomial B r ν) = Finsupp.single ν 1 := by
  rw [← dpMonomialBasis_apply, Module.Basis.repr_self]

/-- Product of `dp B 1 (Pi.single i 1)` with `coordDpMonomial B r μ`. -/
theorem dp_one_single_mul_dpMonomial (r : ℕ) (i : Fin r) (μ : Fin r → ℕ) :
    dp B 1 (Pi.single i 1) * coordDpMonomial B r μ =
      (μ i + 1) • coordDpMonomial B r (μ + Pi.single i 1) := by
  rw [coordDpMonomial_def, coordDpMonomial_def,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← mul_assoc, dp_mul, Nat.choose_one_right, add_comm 1 (μ i), smul_mul_assoc]
  congr 1; conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [Pi.add_apply, Pi.single_eq_same]; congr 1; exact Finset.prod_congr rfl fun j hj ↦ by
    rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj), add_zero]

/-- Two `B`-algebra homomorphisms out of `Γ_B(B^r)` agreeing on `dp B n (Pi.single i 1)` agree. -/
theorem algHom_ext_dp_single {A : Type*} [CommSemiring A] [Algebra B A] {r : ℕ}
    {f g : DividedPowerAlgebra B (Fin r → B) →ₐ[B] A}
    (h : ∀ (n : ℕ) (i : Fin r), f (dp B n (Pi.single i 1)) = g (dp B n (Pi.single i 1))) :
    f = g := by
  apply AlgHom.toLinearMap_injective; refine (dpMonomialBasis B r).ext fun ν ↦ ?_
  change f (dpMonomialBasis B r ν) = g (dpMonomialBasis B r ν)
  rw [dpMonomialBasis_apply, coordDpMonomial_def, map_prod, map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ h (ν i) i

/-- Coordinate logarithmic generator `η_{i, 1} + η_{i, 2} + η_{i, 1} η_{i, 2}`. -/
noncomputable def logComulGen (r : ℕ) (i : Fin r) :
    DividedPowerAlgebra B (Fin r → B) ⊗[B] DividedPowerAlgebra B (Fin r → B) :=
  (dp B 1 (Pi.single i 1) ⊗ₜ[B] 1) + (1 ⊗ₜ[B] dp B 1 (Pi.single i 1)) +
    (dp B 1 (Pi.single i 1) ⊗ₜ[B] 1) * (1 ⊗ₜ[B] dp B 1 (Pi.single i 1))

/-- Definitional expansion of `logComulGen B r i`. -/
theorem logComulGen_def (r : ℕ) (i : Fin r) : logComulGen B r i =
    (dp B 1 (Pi.single i 1) ⊗ₜ[B] 1) + (1 ⊗ₜ[B] dp B 1 (Pi.single i 1)) +
      (dp B 1 (Pi.single i 1) ⊗ₜ[B] 1) * (1 ⊗ₜ[B] dp B 1 (Pi.single i 1)) := by rfl

/-- `logComulGen B r i` lies in the tensor-product augmentation ideal. -/
theorem logComulGen_mem_tensorAugIdeal (r : ℕ) (i : Fin r) :
    logComulGen B r i ∈ tensorAugIdeal B (Fin r → B) (Fin r → B) := by
  let J := tensorAugIdeal B (Fin r → B) (Fin r → B)
  have h1 : (dp B 1 (Pi.single i 1) ⊗ₜ[B] (1 : DividedPowerAlgebra B (Fin r → B))) ∈ J :=
    Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (dp_mem_augmentationIdeal one_ne_zero _))
  have h2 : ((1 : DividedPowerAlgebra B (Fin r → B)) ⊗ₜ[B] dp B 1 (Pi.single i 1)) ∈ J :=
    Ideal.mem_sup_right (Ideal.mem_map_of_mem _ (dp_mem_augmentationIdeal one_ne_zero _))
  exact J.add_mem (J.add_mem h1 h2) (J.mul_mem_left _ h2)

private noncomputable def logComulLinear (r : ℕ) : (Fin r → B) →ₗ[B]
    DividedPowerAlgebra B (Fin r → B) ⊗[B] DividedPowerAlgebra B (Fin r → B) where
  toFun v := ∑ i : Fin r, v i • logComulGen B r i
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum, mul_smul]

/-- **Logarithmic HPD comultiplication** `Δ_log : Γ_B(B^r) →ₐ[B] Γ_B(B^r) ⊗[B] Γ_B(B^r)`. -/
noncomputable def logComul (r : ℕ) : DividedPowerAlgebra B (Fin r → B) →ₐ[B]
    DividedPowerAlgebra B (Fin r → B) ⊗[B] DividedPowerAlgebra B (Fin r → B) :=
  lift (A := DividedPowerAlgebra B (Fin r → B) ⊗[B] DividedPowerAlgebra B (Fin r → B))
    (tensorDividedPowers B (Fin r → B) (Fin r → B)) (logComulLinear B r) (fun v ↦ by
      change ∑ i : Fin r, v i • logComulGen B r i ∈ tensorAugIdeal B (Fin r → B) (Fin r → B)
      exact Ideal.sum_mem _ fun i _ ↦
        Submodule.smul_of_tower_mem _ (v i) (logComulGen_mem_tensorAugIdeal B r i))

/-- `logComul B r` is a divided-power morphism into `tensorDividedPowers B (Fin r → B) _`. -/
theorem isDPMorphism_logComul (r : ℕ) : (augmentationDividedPowers B (Fin r → B)).IsDPMorphism
      (tensorDividedPowers B (Fin r → B) (Fin r → B)) (logComul B r).toRingHom :=
  isDPMorphism_lift (C := DividedPowerAlgebra B (Fin r → B) ⊗[B] DividedPowerAlgebra B (Fin r → B))
    (tensorDividedPowers B (Fin r → B) (Fin r → B)) (logComulLinear B r) _

/-- Divided-power generator formula `Δ_log(dp B n (Pi.single i 1)) = (logComulGen B r i)^[n]`. -/
theorem logComul_dp_single_eq_dpow (r : ℕ) (n : ℕ) (i : Fin r) :
    logComul B r (dp B n (Pi.single i 1)) =
      (tensorDividedPowers B (Fin r → B) (Fin r → B)).dpow n (logComulGen B r i) := by
  rw [logComul, lift_apply_dp, show logComulLinear B r (Pi.single i 1) = logComulGen B r i by
    simp [logComulLinear, Pi.single_apply]]

/-- Explicit expansion of `logComul B r` on coordinate divided powers via `Nat.logHPDConst`. -/
@[simp, grind =] theorem logComul_dp_single (r : ℕ) (n : ℕ) (i : Fin r) :
    logComul B r (dp B n (Pi.single i 1)) = ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
      Nat.logHPDConst a b n • (dp B a (Pi.single i 1) ⊗ₜ[B] dp B b (Pi.single i 1)) := by
  have h1 : (dp B 1 (Pi.single i 1) ⊗ₜ[B] (1 : DividedPowerAlgebra B (Fin r → B))) ∈
      tensorAugIdeal B (Fin r → B) (Fin r → B) :=
    Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (dp_mem_augmentationIdeal one_ne_zero _))
  have h2 : ((1 : DividedPowerAlgebra B (Fin r → B)) ⊗ₜ[B] dp B 1 (Pi.single i 1)) ∈
      tensorAugIdeal B (Fin r → B) (Fin r → B) :=
    Ideal.mem_sup_right (Ideal.mem_map_of_mem _ (dp_mem_augmentationIdeal one_ne_zero _))
  rw [logComul_dp_single_eq_dpow, logComulGen_def,
    dpow_add_add_mul (C := DividedPowerAlgebra B (Fin r → B) ⊗[B] DividedPowerAlgebra B (Fin r → B))
      (tensorDividedPowers B (Fin r → B) (Fin r → B)) h1 h2 n]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [dpow_tensorDividedPowers_dp_one_tmul_one, dpow_tensorDividedPowers_one_tmul_dp_one,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- Expansion of `logComul B r` on monomial basis elements `coordDpMonomial B r lam`. -/
theorem logComul_dpMonomial (r : ℕ) (lam : Fin r → ℕ) :
    logComul B r (coordDpMonomial B r lam) =
    ∑ μ ∈ Fintype.piFinset (fun i : Fin r ↦ Finset.range (lam i + 1)),
      ∑ ν ∈ Fintype.piFinset (fun i : Fin r ↦ Finset.range (lam i + 1)),
        (∏ i : Fin r, Nat.logHPDConst (μ i) (ν i) (lam i)) •
          (coordDpMonomial B r μ ⊗ₜ[B] coordDpMonomial B r ν) := by
  let e : Fin r → (Fin r → B) := fun i ↦ Pi.single i 1; rw [coordDpMonomial_def, map_prod]
  simp_rw [show ∀ i : Fin r, (Pi.single i 1 : Fin r → B) = e i from fun _ ↦ rfl,
    show ∀ i : Fin r, logComul B r (dp B (lam i) (e i)) =
      ∑ ab ∈ Finset.range (lam i + 1) ×ˢ Finset.range (lam i + 1),
        Nat.logHPDConst ab.1 ab.2 (lam i) • (dp B ab.1 (e i) ⊗ₜ[B] dp B ab.2 (e i)) from fun i ↦ by
      rw [logComul_dp_single, ← Finset.sum_product']]
  rw [Finset.prod_univ_sum (R := DividedPowerAlgebra B (Fin r → B) ⊗[B]
    DividedPowerAlgebra B (Fin r → B)), ← Finset.sum_product']
  refine Finset.sum_bij (fun f _ ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2)) ?_ ?_ ?_ ?_
  · intro f hf; rw [Fintype.mem_piFinset] at hf
    exact Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ (Finset.mem_product.mp (hf i)).1,
      Fintype.mem_piFinset.mpr fun i ↦ (Finset.mem_product.mp (hf i)).2⟩
  · intro f₁ _ f₂ _ heq; ext i
    · exact congrFun (congrArg Prod.fst heq) i
    · exact congrFun (congrArg Prod.snd heq) i
  · rintro ⟨μ, ν⟩ hp; obtain ⟨hμ, hν⟩ := Finset.mem_product.mp hp
    rw [Fintype.mem_piFinset] at hμ hν
    exact ⟨fun i ↦ (μ i, ν i), Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_product.mpr ⟨hμ i, hν i⟩,
      rfl⟩
  · intro f _; dsimp only
    let T := DividedPowerAlgebra B (Fin r → B) ⊗[B] DividedPowerAlgebra B (Fin r → B)
    have hsmul : ∀ i : Fin r,
        Nat.logHPDConst (f i).1 (f i).2 (lam i) • (dp B (f i).1 (e i) ⊗ₜ[B] dp B (f i).2 (e i)) =
          (Nat.logHPDConst (f i).1 (f i).2 (lam i) : T) *
            (dp B (f i).1 (e i) ⊗ₜ[B] dp B (f i).2 (e i)) := fun _ ↦ nsmul_eq_mul _ _
    have hpt : (∏ i : Fin r, (dp B (f i).1 (e i) ⊗ₜ[B] dp B (f i).2 (e i))) =
        (∏ i : Fin r, dp B (f i).1 (e i)) ⊗ₜ[B] (∏ i : Fin r, dp B (f i).2 (e i)) := by
      rw [Finset.prod_congr rfl fun i _ ↦ (show (dp B (f i).1 (e i) ⊗ₜ[B] dp B (f i).2 (e i)) =
          Algebra.TensorProduct.includeLeftRingHom (dp B (f i).1 (e i)) *
            Algebra.TensorProduct.includeRight (dp B (f i).2 (e i)) by simp),
        Finset.prod_mul_distrib, ← map_prod Algebra.TensorProduct.includeLeftRingHom,
        ← map_prod Algebra.TensorProduct.includeRight,
        Algebra.TensorProduct.includeLeftRingHom_apply, Algebra.TensorProduct.includeRight_apply,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    simp_rw [hsmul]
    rw [Finset.prod_mul_distrib, ← Nat.cast_prod (R := T), ← nsmul_eq_mul, hpt]; rfl

/-- Left counit law `(augmentation ⊗ id) ∘ Δ_log = lid⁻¹` for `logComul B r`. -/
theorem logComul_counit_left (r : ℕ) :
    (Algebra.TensorProduct.map (augmentation B (Fin r → B)) (.id B _)).comp (logComul B r) =
      (Algebra.TensorProduct.lid B (DividedPowerAlgebra B (Fin r → B))).symm.toAlgHom := by
  refine algHom_ext_dp_single B (A := B ⊗[B] DividedPowerAlgebra B (Fin r → B)) fun n i ↦ ?_
  simp only [AlgHom.comp_apply, logComul_dp_single, map_sum, map_nsmul,
    Algebra.TensorProduct.map_tmul, augmentation_dp, AlgHom.id_apply,
    AlgEquiv.toAlgHom_apply, Algebra.TensorProduct.lid_symm_apply]
  rw [Finset.sum_eq_single 0] <;>
    [(simp only [↓reduceIte, Nat.logHPDConst_zero_left]; rw [Finset.sum_eq_single n] <;>
      [simp; (intro b _ hbn; simp [Ne.symm hbn]); simp]);
     (intro a _ ha0; simp [ha0]); simp]

/-- Right counit law `(id ⊗ augmentation) ∘ Δ_log = rid⁻¹` for `logComul B r`. -/
theorem logComul_counit_right (r : ℕ) :
    (Algebra.TensorProduct.map (.id B _) (augmentation B (Fin r → B))).comp (logComul B r) =
      (Algebra.TensorProduct.rid B B (DividedPowerAlgebra B (Fin r → B))).symm.toAlgHom := by
  refine algHom_ext_dp_single B (A := DividedPowerAlgebra B (Fin r → B) ⊗[B] B) fun n i ↦ ?_
  simp only [AlgHom.comp_apply, logComul_dp_single, map_sum, map_nsmul,
    Algebra.TensorProduct.map_tmul, augmentation_dp, AlgHom.id_apply,
    AlgEquiv.toAlgHom_apply, Algebra.TensorProduct.rid_symm_apply]
  rw [Finset.sum_eq_single n] <;>
    [(rw [Finset.sum_eq_single 0] <;> [simp; (intro b _ hb0; simp [hb0]); simp]);
     (intro a _ han; rw [Finset.sum_eq_single 0] <;>
      [simp [Ne.symm han]; (intro b _ hb0; simp [hb0]); simp]); simp]

/-- Cocommutativity `comm ∘ Δ_log = Δ_log` of `logComul B r`. -/
theorem logComul_cocomm (r : ℕ) : (Algebra.TensorProduct.comm B (DividedPowerAlgebra B (Fin r → B))
      (DividedPowerAlgebra B (Fin r → B))).toAlgHom.comp (logComul B r) = logComul B r := by
  refine algHom_ext_dp_single B
    (A := DividedPowerAlgebra B (Fin r → B) ⊗[B] DividedPowerAlgebra B (Fin r → B)) fun n i ↦ ?_
  simp only [AlgHom.comp_apply, logComul_dp_single, map_sum, map_nsmul, AlgEquiv.toAlgHom_apply,
    Algebra.TensorProduct.comm_tmul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by rw [Nat.logHPDConst_comm]

/-- Coassociativity `assoc ∘ (Δ_log ⊗ id) ∘ Δ_log = (id ⊗ Δ_log) ∘ Δ_log` of `logComul B r`. -/
theorem logComul_coassoc (r : ℕ) :
    (Algebra.TensorProduct.assoc B B B (DividedPowerAlgebra B (Fin r → B))
        (DividedPowerAlgebra B (Fin r → B)) (DividedPowerAlgebra B (Fin r → B))).toAlgHom.comp
      ((Algebra.TensorProduct.map (logComul B r) (.id B _)).comp (logComul B r)) =
    (Algebra.TensorProduct.map (.id B _) (logComul B r)).comp (logComul B r) := by
  apply AlgHom.toLinearMap_injective; refine (dpMonomialBasis B r).ext fun ν ↦ ?_
  change ((Algebra.TensorProduct.assoc B B B (DividedPowerAlgebra B (Fin r → B))
      (DividedPowerAlgebra B (Fin r → B)) (DividedPowerAlgebra B (Fin r → B))).toAlgHom.comp
      ((Algebra.TensorProduct.map (logComul B r) (.id B _)).comp (logComul B r)))
        (dpMonomialBasis B r ν) =
    ((Algebra.TensorProduct.map (.id B _) (logComul B r)).comp (logComul B r))
      (dpMonomialBasis B r ν)
  rw [dpMonomialBasis_apply, coordDpMonomial_def, Fin.prod_univ_def, map_list_prod, map_list_prod,
    List.map_map, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun i _ ↦ ?_)
  simp only [Function.comp_apply]; generalize ν i = n; let e : Fin r → B := Pi.single i 1
  change (Algebra.TensorProduct.assoc B B B (DividedPowerAlgebra B (Fin r → B))
      (DividedPowerAlgebra B (Fin r → B)) (DividedPowerAlgebra B (Fin r → B)))
      (Algebra.TensorProduct.map (logComul B r) (.id B _) (logComul B r (dp B n e))) =
    Algebra.TensorProduct.map (.id B _) (logComul B r) (logComul B r (dp B n e))
  have hext : ∀ {m : ℕ}, m ≤ n → ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1),
      Nat.logHPDConst a b m • (dp B a e ⊗ₜ[B] dp B b e) = ∑ a ∈ Finset.range (n + 1),
      ∑ b ∈ Finset.range (n + 1), Nat.logHPDConst a b m • (dp B a e ⊗ₜ[B] dp B b e) :=
    fun {m} hm ↦ (Finset.sum_subset (Finset.range_mono (by omega)) fun a _ ha ↦
      Finset.sum_eq_zero fun b _ ↦ by
        have ham : m < a := by rw [Finset.mem_range] at ha; omega
        simp [Nat.logHPDConst_eq_zero_of_lt_max (lt_of_lt_of_le ham (le_max_left a b))]).trans
      (Finset.sum_congr rfl fun a _ ↦
        Finset.sum_subset (Finset.range_mono (by omega)) fun b _ hb ↦ by
        have hbm : m < b := by rw [Finset.mem_range] at hb; omega
        simp [Nat.logHPDConst_eq_zero_of_lt_max (lt_of_lt_of_le hbm (le_max_right a b))])
  have hs : ∀ k, logComul B r (dp B k e) = ∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1),
      Nat.logHPDConst a b k • (dp B a e ⊗ₜ[B] dp B b e) := fun k ↦ logComul_dp_single B r k i
  simp only [hs, map_sum, map_nsmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  trans ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n + 1),
    (∑ m ∈ Finset.range (n + 1), Nat.logHPDConst a b m * Nat.logHPDConst m c n) •
      (dp B a e ⊗ₜ[B] (dp B b e ⊗ₜ[B] dp B c e))
  · rw [Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun c _ ↦ (by
        rw [hext (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]
        simp only [TensorProduct.sum_tmul, TensorProduct.smul_tmul', map_sum,
          Algebra.TensorProduct.assoc_tmul, Finset.smul_sum, smul_smul,
          mul_comm (Nat.logHPDConst m c n)] :
        Nat.logHPDConst m c n • (Algebra.TensorProduct.assoc B B B
          (DividedPowerAlgebra B (Fin r → B)) (DividedPowerAlgebra B (Fin r → B))
          (DividedPowerAlgebra B (Fin r → B))) (_ ⊗ₜ[B] dp B c e) =
          ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
            (Nat.logHPDConst a b m * Nat.logHPDConst m c n) •
              (dp B a e ⊗ₜ[B] (dp B b e ⊗ₜ[B] dp B c e))), Finset.sum_comm]
    conv_lhs => arg 2; ext c; rw [Finset.sum_comm]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    conv_lhs => arg 2; ext c; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ (Finset.sum_smul).symm
  · symm; rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun m hm ↦ (by
        rw [hext (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]
        simp only [TensorProduct.tmul_sum, TensorProduct.tmul_smul, Finset.smul_sum, smul_smul] :
        Nat.logHPDConst a m n • (dp B a e ⊗ₜ[B] _) =
          ∑ b ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n + 1),
            (Nat.logHPDConst a m n * Nat.logHPDConst b c m) •
              (dp B a e ⊗ₜ[B] (dp B b e ⊗ₜ[B] dp B c e)))]
    refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [← Finset.sum_smul, Nat.logHPDConst_coassoc]

/-- Coassociative, counital `B`-bialgebra package on `DividedPowerAlgebra B (Fin r → B)`. -/
@[instance_reducible]
noncomputable def logBialgebra (r : ℕ) : Bialgebra B (DividedPowerAlgebra B (Fin r → B)) :=
  Bialgebra.ofAlgHom (logComul B r) (augmentation B (Fin r → B))
    (logComul_coassoc B r) (logComul_counit_left B r) (logComul_counit_right B r)
end BasisAndLogBialgebra
end DividedPowerAlgebra
end
