module

public import PaperLib.Geometry.Building.UnitaryTree
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.ContinuousMap.CompactlySupported

import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Count

/-!
# Split-Place Twisted Base-Change Matching

For a group `G` with an involutive automorphism `θ : G ≃* G`, constructs the orbit equivalence
`H_θ(g) \ (G × G) ≃ (H(N_θ(g)) \ G) × G` and proves unconditionally under standard Lean axioms
that twisted orbital integrals of `φ₁ ⊗ φ₂` match ordinary orbital integrals of `φ₁ * φ₂^θ` at
`N_θ(g)`, specializing to `GL_n(F)` with the anti-diagonal split unitary involution and compactly
supported continuous test functions.
-/

public section

open Matrix MeasureTheory
open scoped Pointwise

namespace UnitaryEndoscopy

/-! ## Part A: Split-Place Twisted Base-Change Matching -/

section SplitBaseChange

variable {G : Type*} [Group G]

/-- The **swap-twisted automorphism** `(x₁, x₂) ↦ (θ x₂, θ x₁)` on `G × G`. -/
@[expose]
def swapTwistedInvolution (θ : G ≃* G) : G × G ≃* G × G where
  toFun p := (θ p.2, θ p.1)
  invFun p := (θ.symm p.2, θ.symm p.1)
  left_inv p := by simp
  right_inv p := by simp
  map_mul' p q := by simp

@[simp] theorem swapTwistedInvolution_apply (θ : G ≃* G) (x₁ x₂ : G) :
    swapTwistedInvolution θ (x₁, x₂) = (θ x₂, θ x₁) := rfl

theorem swapTwistedInvolution_involutive {θ : G ≃* G} (hθ : Function.Involutive θ) :
    Function.Involutive (swapTwistedInvolution θ) := fun ⟨x₁, x₂⟩ ↦ by simp [hθ x₁, hθ x₂]

/-- The **split norm map** `N_θ(g₁, g₂) = g₁ * θ(g₂)` from `G × G` to `G`. -/
def splitNorm (θ : G ≃* G) (g : G × G) : G := g.1 * θ g.2

theorem splitNorm_def (θ : G ≃* G) : splitNorm θ = fun g : G × G ↦ g.1 * θ g.2 := by rfl

@[simp] theorem splitNorm_apply (θ : G ≃* G) (g₁ g₂ : G) :
    splitNorm θ (g₁, g₂) = g₁ * θ g₂ := by rfl

/-- The **swap-twisted conjugation** `x⁻¹ * g * swapTwistedInvolution θ x` on `G × G`. -/
def swapTwistedConj (θ : G ≃* G) (x g : G × G) : G × G := x⁻¹ * g * swapTwistedInvolution θ x

theorem swapTwistedConj_def (θ : G ≃* G) :
    swapTwistedConj θ = fun x g : G × G ↦ x⁻¹ * g * swapTwistedInvolution θ x := by rfl

@[simp] theorem swapTwistedConj_apply (θ : G ≃* G) (x₁ x₂ g₁ g₂ : G) :
    swapTwistedConj θ (x₁, x₂) (g₁, g₂) = (x₁⁻¹ * g₁ * θ x₂, x₂⁻¹ * g₂ * θ x₁) := by rfl

@[simp] theorem swapTwistedConj_one (θ : G ≃* G) (g : G × G) : swapTwistedConj θ 1 g = g := by
  simp [swapTwistedConj]

theorem swapTwistedConj_mul (θ : G ≃* G) (x y g : G × G) :
    swapTwistedConj θ (x * y) g = swapTwistedConj θ y (swapTwistedConj θ x g) := by
  simp [swapTwistedConj, mul_assoc]

/-- The split norm intertwines swap-twisted conjugation with ordinary conjugation on `G`. -/
theorem splitNorm_swapTwistedConj {θ : G ≃* G} (hθ : Function.Involutive θ) (x g : G × G) :
    splitNorm θ (swapTwistedConj θ x g) = x.1⁻¹ * splitNorm θ g * x.1 := by
  rcases x with ⟨x₁, x₂⟩; rcases g with ⟨g₁, g₂⟩
  simp only [swapTwistedConj_apply, splitNorm_apply, map_mul, map_inv, hθ x₁, mul_assoc]
  rw [← mul_assoc (θ x₂), mul_inv_cancel, one_mul]

/-- The **split twisted centralizer** `{x ∈ G × G | swapTwistedConj θ x g = g}`. -/
def splitTwistedCentralizer (θ : G ≃* G) (g : G × G) : Subgroup (G × G) where
  carrier := {x | swapTwistedConj θ x g = g}
  one_mem' := swapTwistedConj_one θ g
  mul_mem' {x y} hx hy := by
    change swapTwistedConj θ (x * y) g = g
    rw [swapTwistedConj_mul, hx, hy]
  inv_mem' {x} hx := by
    change swapTwistedConj θ x⁻¹ g = g
    have h := swapTwistedConj_mul θ x x⁻¹ g
    rw [mul_inv_cancel, swapTwistedConj_one, hx] at h; exact h.symm

@[simp] theorem mem_splitTwistedCentralizer_iff {θ : G ≃* G} {g x : G × G} :
    x ∈ splitTwistedCentralizer θ g ↔ swapTwistedConj θ x g = g := by rfl

/-- The **ordinary centralizer subgroup** `{x ∈ G | x⁻¹ * γ * x = γ}`. -/
def ordinaryCentralizer (γ : G) : Subgroup G where
  carrier := {x | x⁻¹ * γ * x = γ}
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    change (x * y)⁻¹ * γ * (x * y) = γ
    have hx' : x⁻¹ * γ * x = γ := hx; have hy' : y⁻¹ * γ * y = γ := hy
    calc (x * y)⁻¹ * γ * (x * y) = y⁻¹ * (x⁻¹ * γ * x) * y := by group
      _ = γ := by rw [hx', hy']
  inv_mem' {x} hx := by
    change x⁻¹⁻¹ * γ * x⁻¹ = γ
    calc x⁻¹⁻¹ * γ * x⁻¹ = x * (x⁻¹ * γ * x) * x⁻¹ := by rw [inv_inv, hx]
      _ = γ := by simp [mul_assoc]

@[simp] theorem mem_ordinaryCentralizer_iff {γ x : G} :
    x ∈ ordinaryCentralizer γ ↔ x⁻¹ * γ * x = γ := by rfl

/-- Explicit isomorphism `ordinaryCentralizer (splitNorm θ g) ≃* splitTwistedCentralizer θ g`. -/
def splitTwistedCentralizerEquiv {θ : G ≃* G} (hθ : Function.Involutive θ) (g : G × G) :
    ordinaryCentralizer (splitNorm θ g) ≃* splitTwistedCentralizer θ g where
  toFun x₁ := ⟨(x₁.1, θ (g.1⁻¹ * x₁.1 * g.1)), by
    have hx₁ : x₁.1⁻¹ * (g.1 * θ g.2) * x₁.1 = g.1 * θ g.2 := by
      simpa [mem_ordinaryCentralizer_iff, splitNorm] using x₁.2
    rw [mem_splitTwistedCentralizer_iff, swapTwistedConj]
    refine Prod.ext ?_ ?_
    · change x₁.1⁻¹ * g.1 * θ (θ (g.1⁻¹ * x₁.1 * g.1)) = g.1; rw [hθ]; group
    · change (θ (g.1⁻¹ * x₁.1 * g.1))⁻¹ * g.2 * θ x₁.1 = g.2
      apply θ.injective; rw [map_mul, map_mul, map_inv, hθ, hθ]
      calc (g.1⁻¹ * x₁.1 * g.1)⁻¹ * θ g.2 * x₁.1
          = g.1⁻¹ * (x₁.1⁻¹ * (g.1 * θ g.2) * x₁.1) := by group
        _ = θ g.2 := by rw [hx₁]; group⟩
  invFun x := ⟨x.1.1, by
    have hx : swapTwistedConj θ x.1 g = g := x.2
    rw [mem_ordinaryCentralizer_iff, ← splitNorm_swapTwistedConj hθ x.1 g, hx]⟩
  left_inv _ := Subtype.ext rfl
  right_inv x := by
    apply Subtype.ext; refine Prod.ext rfl ?_
    change θ (g.1⁻¹ * x.1.1 * g.1) = x.1.2
    have h1 : x.1.1⁻¹ * g.1 * θ x.1.2 = g.1 := congrArg Prod.fst x.2
    have h2 : θ x.1.2 = g.1⁻¹ * x.1.1 * g.1 := by
      calc θ x.1.2 = g.1⁻¹ * x.1.1 * (x.1.1⁻¹ * g.1 * θ x.1.2) := by group
        _ = g.1⁻¹ * x.1.1 * g.1 := by rw [h1]
    rw [← h2, hθ]
  map_mul' x₁ y₁ := by
    apply Subtype.ext; refine Prod.ext rfl ?_
    change θ (g.1⁻¹ * (x₁.1 * y₁.1) * g.1) =
      θ (g.1⁻¹ * x₁.1 * g.1) * θ (g.1⁻¹ * y₁.1 * g.1)
    rw [← map_mul]; congr 1; group

@[simp] theorem splitTwistedCentralizerEquiv_apply {θ : G ≃* G} (hθ : Function.Involutive θ)
    (g : G × G) (x₁ : ordinaryCentralizer (splitNorm θ g)) :
    (splitTwistedCentralizerEquiv hθ g x₁ : G × G) = (x₁.1, θ (g.1⁻¹ * x₁.1 * g.1)) := by rfl

/-- Evaluation of `x ↦ swapTwistedConj θ x g` on `splitTwistedCentralizer θ g \ (G × G)`. -/
def splitTwistedOrbitEval (θ : G ≃* G) (g : G × G) :
    Quotient (QuotientGroup.rightRel (splitTwistedCentralizer θ g)) → G × G :=
  Quotient.lift (fun x ↦ swapTwistedConj θ x g) fun a b hab ↦ by
    have hmem : b * a⁻¹ ∈ splitTwistedCentralizer θ g := by
      simpa [QuotientGroup.rightRel_apply] using hab
    rw [show b = (b * a⁻¹) * a by group, swapTwistedConj_mul,
      mem_splitTwistedCentralizer_iff.mp hmem]

@[simp] theorem splitTwistedOrbitEval_mk (θ : G ≃* G) (g x : G × G) :
    splitTwistedOrbitEval θ g
      (Quotient.mk (QuotientGroup.rightRel (splitTwistedCentralizer θ g)) x) =
      swapTwistedConj θ x g := by rfl

/-- Evaluation of `x ↦ x⁻¹ * γ * x` on `ordinaryCentralizer γ \ G`. -/
def ordinaryOrbitEval (γ : G) :
    Quotient (QuotientGroup.rightRel (ordinaryCentralizer γ)) → G :=
  Quotient.lift (fun x ↦ x⁻¹ * γ * x) fun a b hab ↦ by
    have hmem : b * a⁻¹ ∈ ordinaryCentralizer γ := by
      simpa [QuotientGroup.rightRel_apply] using hab
    have hba : (b * a⁻¹)⁻¹ * γ * (b * a⁻¹) = γ := hmem
    calc a⁻¹ * γ * a = a⁻¹ * ((b * a⁻¹)⁻¹ * γ * (b * a⁻¹)) * a := by rw [hba]
      _ = b⁻¹ * γ * b := by group

@[simp] theorem ordinaryOrbitEval_mk (γ x : G) :
    ordinaryOrbitEval γ (Quotient.mk (QuotientGroup.rightRel (ordinaryCentralizer γ)) x) =
      x⁻¹ * γ * x := by rfl

/-- Explicit quotient equivalence
`splitTwistedCentralizer θ g \ (G × G) ≃ (ordinaryCentralizer (splitNorm θ g) \ G) × G`. -/
def splitTwistedOrbitEquiv {θ : G ≃* G} (hθ : Function.Involutive θ) (g : G × G) :
    Quotient (QuotientGroup.rightRel (splitTwistedCentralizer θ g)) ≃
      Quotient (QuotientGroup.rightRel (ordinaryCentralizer (splitNorm θ g))) × G where
  toFun := Quotient.lift
    (fun x : G × G ↦
      (Quotient.mk (QuotientGroup.rightRel (ordinaryCentralizer (splitNorm θ g))) x.1,
        x.1⁻¹ * g.1 * θ x.2))
    fun a b hab ↦ by
      have hmem : b * a⁻¹ ∈ splitTwistedCentralizer θ g := by
        simpa [QuotientGroup.rightRel_apply] using hab
      refine Prod.ext ?_ ?_
      · apply Quotient.sound; refine QuotientGroup.rightRel_apply.mpr ?_
        have h := ((splitTwistedCentralizerEquiv hθ g).symm ⟨b * a⁻¹, hmem⟩).2
        exact h
      · have h1 : (b * a⁻¹).1⁻¹ * g.1 * θ (b * a⁻¹).2 = g.1 := congrArg Prod.fst hmem
        rw [show b.1 = (b * a⁻¹).1 * a.1 by simp [mul_assoc],
          show b.2 = (b * a⁻¹).2 * a.2 by simp [mul_assoc], _root_.mul_inv_rev, map_mul]
        calc a.1⁻¹ * g.1 * θ a.2
            = a.1⁻¹ * ((b * a⁻¹).1⁻¹ * g.1 * θ (b * a⁻¹).2) * θ a.2 := by rw [h1]
          _ = a.1⁻¹ * (b * a⁻¹).1⁻¹ * g.1 * (θ (b * a⁻¹).2 * θ a.2) := by group
  invFun p := Quotient.liftOn p.1
    (fun x₁ ↦ Quotient.mk (QuotientGroup.rightRel (splitTwistedCentralizer θ g))
      (x₁, θ (g.1⁻¹ * x₁ * p.2)))
    fun a b hab ↦ by
      have hmem : b * a⁻¹ ∈ ordinaryCentralizer (splitNorm θ g) := by
        simpa [QuotientGroup.rightRel_apply] using hab
      apply Quotient.sound; refine QuotientGroup.rightRel_apply.mpr ?_
      have hlift := (splitTwistedCentralizerEquiv hθ g ⟨b * a⁻¹, hmem⟩).2
      have heq : (b, θ (g.1⁻¹ * b * p.2)) * (a, θ (g.1⁻¹ * a * p.2))⁻¹ =
          (b * a⁻¹, θ (g.1⁻¹ * (b * a⁻¹) * g.1)) := by
        refine Prod.ext rfl ?_
        change θ (g.1⁻¹ * b * p.2) * (θ (g.1⁻¹ * a * p.2))⁻¹ = θ (g.1⁻¹ * (b * a⁻¹) * g.1)
        rw [← map_inv, ← map_mul]; congr 1; group
      rwa [heq]
  left_inv q := Quotient.inductionOn q fun ⟨x₁, x₂⟩ ↦ by
    change Quotient.mk (QuotientGroup.rightRel (splitTwistedCentralizer θ g))
      (x₁, θ (g.1⁻¹ * x₁ * (x₁⁻¹ * g.1 * θ x₂))) =
      Quotient.mk (QuotientGroup.rightRel (splitTwistedCentralizer θ g)) (x₁, x₂)
    congr 1; refine Prod.ext rfl ?_
    rw [show g.1⁻¹ * x₁ * (x₁⁻¹ * g.1 * θ x₂) = θ x₂ by group, hθ]
  right_inv p := by
    rcases p with ⟨q₁, y⟩
    refine Quotient.inductionOn q₁ fun x₁ ↦ Prod.ext rfl ?_
    change x₁⁻¹ * g.1 * θ (θ (g.1⁻¹ * x₁ * y)) = y; rw [hθ]; group

@[simp] theorem splitTwistedOrbitEquiv_mk {θ : G ≃* G} (hθ : Function.Involutive θ) (g x : G × G) :
    splitTwistedOrbitEquiv hθ g
      (Quotient.mk (QuotientGroup.rightRel (splitTwistedCentralizer θ g)) x) =
      (Quotient.mk (QuotientGroup.rightRel (ordinaryCentralizer (splitNorm θ g))) x.1,
        x.1⁻¹ * g.1 * θ x.2) := by rfl

/-- Exact orbit evaluation formula under `splitTwistedOrbitEquiv`. -/
theorem swapTwistedConj_of_splitTwistedOrbitEquiv {θ : G ≃* G} (hθ : Function.Involutive θ)
    (g : G × G) (x₁ x₂ : G) :
    let y := x₁⁻¹ * g.1 * θ x₂
    swapTwistedConj θ (x₁, x₂) g = (y, θ (y⁻¹ * (x₁⁻¹ * splitNorm θ g * x₁))) := by
  intro y; refine Prod.ext rfl ?_
  change x₂⁻¹ * g.2 * θ x₁ = θ (y⁻¹ * (x₁⁻¹ * (g.1 * θ g.2) * x₁))
  apply θ.injective; rw [hθ, map_mul, map_mul, map_inv, hθ x₁]; dsimp only [y]; group

/-- Quotient-level orbit evaluation formula along `splitTwistedOrbitEquiv`. -/
theorem splitTwistedOrbitEval_eq_of_splitTwistedOrbitEquiv {θ : G ≃* G}
    (hθ : Function.Involutive θ) (g : G × G)
    (q : Quotient (QuotientGroup.rightRel (splitTwistedCentralizer θ g))) :
    let p := splitTwistedOrbitEquiv hθ g q
    splitTwistedOrbitEval θ g q = (p.2, θ (p.2⁻¹ * ordinaryOrbitEval (splitNorm θ g) p.1)) :=
  Quotient.inductionOn q fun ⟨x₁, x₂⟩ ↦ by
    simpa using swapTwistedConj_of_splitTwistedOrbitEquiv hθ g x₁ x₂

/-- Pullback of a test function along `θ : G ≃* G`. -/
def twistedTestFun (θ : G ≃* G) (φ : G → ℂ) : G → ℂ := fun z ↦ φ (θ z)

@[simp] theorem twistedTestFun_apply (θ : G ≃* G) (φ : G → ℂ) (z : G) :
    twistedTestFun θ φ z = φ (θ z) := by rfl

/-- Left group convolution `(φ₁ * φ₂)(w) = ∫ y, φ₁(y) * φ₂(y⁻¹ * w) ∂μG`. -/
noncomputable def leftGroupConv [MeasurableSpace G] (μG : Measure G) (φ₁ φ₂ : G → ℂ) (w : G) :
    ℂ := ∫ y, φ₁ y * φ₂ (y⁻¹ * w) ∂μG

@[simp] theorem leftGroupConv_apply [MeasurableSpace G] (μG : Measure G) (φ₁ φ₂ : G → ℂ) (w : G) :
    leftGroupConv μG φ₁ φ₂ w = ∫ y, φ₁ y * φ₂ (y⁻¹ * w) ∂μG := by rfl

/-- Split twisted orbital integral on `splitTwistedCentralizer θ g \ (G × G)`. -/
noncomputable def splitTwistedOrbitalIntegral (θ : G ≃* G) (g : G × G) (Φ : G × G → ℂ)
    [MeasurableSpace (Quotient (QuotientGroup.rightRel (splitTwistedCentralizer θ g)))]
    (μQ_tw : Measure (Quotient (QuotientGroup.rightRel (splitTwistedCentralizer θ g)))) : ℂ :=
  ∫ q, Φ (splitTwistedOrbitEval θ g q) ∂μQ_tw

theorem splitTwistedOrbitalIntegral_def (θ : G ≃* G) (g : G × G) (Φ : G × G → ℂ)
    [MeasurableSpace (Quotient (QuotientGroup.rightRel (splitTwistedCentralizer θ g)))]
    (μQ_tw : Measure (Quotient (QuotientGroup.rightRel (splitTwistedCentralizer θ g)))) :
    splitTwistedOrbitalIntegral θ g Φ μQ_tw = ∫ q, Φ (splitTwistedOrbitEval θ g q) ∂μQ_tw := by rfl

/-- Ordinary orbital integral on `ordinaryCentralizer γ \ G`. -/
noncomputable def ordinaryOrbitalIntegral (γ : G) (f : G → ℂ)
    [MeasurableSpace (Quotient (QuotientGroup.rightRel (ordinaryCentralizer γ)))]
    (μQ : Measure (Quotient (QuotientGroup.rightRel (ordinaryCentralizer γ)))) : ℂ :=
  ∫ q, f (ordinaryOrbitEval γ q) ∂μQ

theorem ordinaryOrbitalIntegral_def (γ : G) (f : G → ℂ)
    [MeasurableSpace (Quotient (QuotientGroup.rightRel (ordinaryCentralizer γ)))]
    (μQ : Measure (Quotient (QuotientGroup.rightRel (ordinaryCentralizer γ)))) :
    ordinaryOrbitalIntegral γ f μQ = ∫ q, f (ordinaryOrbitEval γ q) ∂μQ := by rfl

/-- **Split-place twisted base-change matching**: whenever `splitTwistedOrbitEquiv hθ g` is
measure-preserving from `μQ_tw` to `μQ.prod μG` and the product integrand is integrable,
`TO_g(φ₁ ⊗ φ₂) = O_{N_θ(g)}(φ₁ * φ₂^θ)`. -/
theorem split_twisted_baseChange_matching [MeasurableSpace G]
    {θ : G ≃* G} (hθ : Function.Involutive θ) (g : G × G)
    [MeasurableSpace (Quotient (QuotientGroup.rightRel (splitTwistedCentralizer θ g)))]
    [MeasurableSpace (Quotient (QuotientGroup.rightRel (ordinaryCentralizer (splitNorm θ g))))]
    (μQ_tw : Measure (Quotient (QuotientGroup.rightRel (splitTwistedCentralizer θ g))))
    (μQ : Measure (Quotient (QuotientGroup.rightRel (ordinaryCentralizer (splitNorm θ g)))))
    (μG : Measure G) [SFinite μQ] [SFinite μG]
    (hmp : MeasurePreserving (splitTwistedOrbitEquiv hθ g) μQ_tw (μQ.prod μG))
    (φ₁ φ₂ : G → ℂ)
    (hint : Integrable
      (fun p : Quotient (QuotientGroup.rightRel (ordinaryCentralizer (splitNorm θ g))) × G ↦
        φ₁ p.2 * twistedTestFun θ φ₂ (p.2⁻¹ * ordinaryOrbitEval (splitNorm θ g) p.1))
      (μQ.prod μG)) :
    splitTwistedOrbitalIntegral θ g (fun p ↦ φ₁ p.1 * φ₂ p.2) μQ_tw =
      ordinaryOrbitalIntegral (splitNorm θ g) (leftGroupConv μG φ₁ (twistedTestFun θ φ₂)) μQ := by
  let F : Quotient (QuotientGroup.rightRel (ordinaryCentralizer (splitNorm θ g))) × G → ℂ :=
    fun p ↦ φ₁ p.2 * twistedTestFun θ φ₂ (p.2⁻¹ * ordinaryOrbitEval (splitNorm θ g) p.1)
  have hpoint : (fun q ↦ φ₁ (splitTwistedOrbitEval θ g q).1 * φ₂ (splitTwistedOrbitEval θ g q).2) =
      fun q ↦ F (splitTwistedOrbitEquiv hθ g q) :=
    funext fun q ↦ by rw [splitTwistedOrbitEval_eq_of_splitTwistedOrbitEquiv hθ g q]; rfl
  rw [splitTwistedOrbitalIntegral_def, hpoint]
  have hmap : ∫ p, F p ∂(μQ.prod μG) = ∫ q, F (splitTwistedOrbitEquiv hθ g q) ∂μQ_tw := by
    rw [← hmp.map_eq]
    exact MeasureTheory.integral_map hmp.measurable.aemeasurable
      (hmp.map_eq ▸ hint.aestronglyMeasurable)
  rw [← hmap, MeasureTheory.integral_prod F hint, ordinaryOrbitalIntegral_def]; rfl

end SplitBaseChange

section GLSplitInvolution

/-- The **anti-diagonal permutation matrix** `J_{i,j} = 1` if `i + j + 1 = n`, else `0`. -/
def antiDiagMatrix (F : Type*) [CommRing F] (n : ℕ) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j ↦ if i.1 + j.1 + 1 = n then 1 else 0

@[simp] theorem antiDiagMatrix_apply (F : Type*) [CommRing F] (n : ℕ) (i j : Fin n) :
    antiDiagMatrix F n i j = if i.1 + j.1 + 1 = n then 1 else 0 := by rfl

theorem antiDiagMatrix_mul_self (F : Type*) [CommRing F] (n : ℕ) :
    antiDiagMatrix F n * antiDiagMatrix F n = 1 := by
  ext i j; simp only [Matrix.mul_apply, antiDiagMatrix_apply, Matrix.one_apply]
  let k₀ : Fin n := ⟨n - 1 - i.1, by omega⟩
  rw [Finset.sum_eq_single k₀]
  · have hik : i.1 + k₀.1 + 1 = n := by dsimp [k₀]; omega
    by_cases hij : i = j
    · subst hij; simp [hik, show k₀.1 + i.1 + 1 = n by omega]
    · simp [hik, hij, show ¬ (k₀.1 + j.1 + 1 = n) from fun h ↦ hij (Fin.ext (by omega))]
  · intro k _ hk; simp [show ¬ (i.1 + k.1 + 1 = n) from fun h ↦ hk (Fin.ext (by dsimp [k₀]; omega))]
  · exact fun hk₀ ↦ (hk₀ (Finset.mem_univ k₀)).elim

/-- The anti-diagonal matrix as an element of `GL (Fin n) F`. -/
def antiDiagGL (F : Type*) [CommRing F] (n : ℕ) : GL (Fin n) F :=
  ⟨antiDiagMatrix F n, antiDiagMatrix F n, antiDiagMatrix_mul_self F n, antiDiagMatrix_mul_self F n⟩

@[simp] theorem antiDiagGL_inv (F : Type*) [CommRing F] (n : ℕ) :
    (antiDiagGL F n)⁻¹ = antiDiagGL F n := by rfl

@[simp] theorem antiDiagGL_mul_self (F : Type*) [CommRing F] (n : ℕ) :
    antiDiagGL F n * antiDiagGL F n = 1 := by
  ext i j; exact congrFun (congrFun (antiDiagMatrix_mul_self F n) i) j

private theorem sigmaTransposeGL_id_antiDiagGL (F : Type*) [CommRing F] (n : ℕ) :
    BruhatTits.sigmaTransposeGL (RingHom.id F) (antiDiagGL F n) = antiDiagGL F n := by
  ext i j; simp [antiDiagGL, antiDiagMatrix_apply, add_comm i.1 j.1]

/-- The **split unitary anti-diagonal involution** `g ↦ J * (g⁻¹)ᵀ * J⁻¹` on `GL (Fin n) F`. -/
def glSplitUnitaryInvolution (F : Type*) [CommRing F] (n : ℕ) :
    GL (Fin n) F ≃* GL (Fin n) F where
  toFun g := antiDiagGL F n * (BruhatTits.sigmaTransposeGL (RingHom.id F) g)⁻¹ * antiDiagGL F n
  invFun g := antiDiagGL F n * (BruhatTits.sigmaTransposeGL (RingHom.id F) g)⁻¹ * antiDiagGL F n
  left_inv g := by
    dsimp only
    rw [BruhatTits.sigmaTransposeGL_mul, BruhatTits.sigmaTransposeGL_mul,
      BruhatTits.sigmaTransposeGL_inv, sigmaTransposeGL_id_antiDiagGL,
      BruhatTits.sigmaTransposeGL_sigmaTransposeGL (fun _ ↦ rfl),
      _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, antiDiagGL_inv]
    simp only [mul_assoc, antiDiagGL_mul_self, mul_one]
    rw [← mul_assoc, antiDiagGL_mul_self, one_mul]
  right_inv g := by
    dsimp only
    rw [BruhatTits.sigmaTransposeGL_mul, BruhatTits.sigmaTransposeGL_mul,
      BruhatTits.sigmaTransposeGL_inv, sigmaTransposeGL_id_antiDiagGL,
      BruhatTits.sigmaTransposeGL_sigmaTransposeGL (fun _ ↦ rfl),
      _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, antiDiagGL_inv]
    simp only [mul_assoc, antiDiagGL_mul_self, mul_one]
    rw [← mul_assoc, antiDiagGL_mul_self, one_mul]
  map_mul' g h := by
    rw [BruhatTits.sigmaTransposeGL_mul, _root_.mul_inv_rev]
    calc antiDiagGL F n * ((BruhatTits.sigmaTransposeGL (RingHom.id F) g)⁻¹ *
        (BruhatTits.sigmaTransposeGL (RingHom.id F) h)⁻¹) * antiDiagGL F n
        = antiDiagGL F n * (BruhatTits.sigmaTransposeGL (RingHom.id F) g)⁻¹ *
          (antiDiagGL F n * antiDiagGL F n) *
          (BruhatTits.sigmaTransposeGL (RingHom.id F) h)⁻¹ * antiDiagGL F n := by
          rw [antiDiagGL_mul_self, mul_one]; simp only [mul_assoc]
      _ = _ := by simp only [mul_assoc]

theorem glSplitUnitaryInvolution_involutive (F : Type*) [CommRing F] (n : ℕ) :
    Function.Involutive (glSplitUnitaryInvolution F n) :=
  (glSplitUnitaryInvolution F n).left_inv

/-- Specialization of split twisted base-change matching to `GL (Fin n) F` with the split unitary
involution and compactly supported continuous (in particular, Bruhat–Schwartz) test functions. -/
theorem gl_split_twisted_baseChange_matching (F : Type*) [CommRing F] (n : ℕ)
    [TopologicalSpace (GL (Fin n) F)] [MeasurableSpace (GL (Fin n) F)]
    (g : GL (Fin n) F × GL (Fin n) F)
    [MeasurableSpace (Quotient (QuotientGroup.rightRel
      (splitTwistedCentralizer (glSplitUnitaryInvolution F n) g)))]
    [MeasurableSpace (Quotient (QuotientGroup.rightRel
      (ordinaryCentralizer (splitNorm (glSplitUnitaryInvolution F n) g))))]
    (μQ_tw : Measure (Quotient (QuotientGroup.rightRel
      (splitTwistedCentralizer (glSplitUnitaryInvolution F n) g))))
    (μQ : Measure (Quotient (QuotientGroup.rightRel
      (ordinaryCentralizer (splitNorm (glSplitUnitaryInvolution F n) g)))))
    (μG : Measure (GL (Fin n) F)) [SFinite μQ] [SFinite μG]
    (hmp : MeasurePreserving (splitTwistedOrbitEquiv (glSplitUnitaryInvolution_involutive F n) g)
      μQ_tw (μQ.prod μG))
    (φ₁ φ₂ : CompactlySupportedContinuousMap (GL (Fin n) F) ℂ)
    (hint : Integrable
      (fun p : Quotient (QuotientGroup.rightRel
          (ordinaryCentralizer (splitNorm (glSplitUnitaryInvolution F n) g))) × GL (Fin n) F ↦
        φ₁ p.2 * twistedTestFun (glSplitUnitaryInvolution F n) (fun x ↦ φ₂ x)
          (p.2⁻¹ * ordinaryOrbitEval (splitNorm (glSplitUnitaryInvolution F n) g) p.1))
      (μQ.prod μG)) :
    splitTwistedOrbitalIntegral (glSplitUnitaryInvolution F n) g (fun p ↦ φ₁ p.1 * φ₂ p.2) μQ_tw =
      ordinaryOrbitalIntegral (splitNorm (glSplitUnitaryInvolution F n) g)
        (leftGroupConv μG (fun x ↦ φ₁ x)
          (twistedTestFun (glSplitUnitaryInvolution F n) (fun x ↦ φ₂ x))) μQ :=
  split_twisted_baseChange_matching (glSplitUnitaryInvolution_involutive F n) g
    μQ_tw μQ μG hmp (fun x ↦ φ₁ x) (fun x ↦ φ₂ x) hint

private def perm3Swap : Equiv.Perm (Fin 3) := Equiv.swap 0 1

private def perm3Involution : Equiv.Perm (Fin 3) ≃* Equiv.Perm (Fin 3) := MulAut.conj perm3Swap

private theorem perm3Involution_involutive : Function.Involutive perm3Involution := fun x ↦ by
  change perm3Swap * (perm3Swap * x * perm3Swap⁻¹) * perm3Swap⁻¹ = x
  have hs : perm3Swap * perm3Swap = 1 := by decide
  have hsi : perm3Swap⁻¹ = perm3Swap := by decide
  calc perm3Swap * (perm3Swap * x * perm3Swap⁻¹) * perm3Swap⁻¹
      = (perm3Swap * perm3Swap) * x * (perm3Swap * perm3Swap) := by rw [hsi]; group
    _ = x := by rw [hs, one_mul, mul_one]

/-- Concrete finite-group non-vacuity witness for `split_twisted_baseChange_matching` on
`Equiv.Perm (Fin 3)` with conjugation by `(0 1)`, non-identity `g = ((0 2), 1)` (giving a
3-element conjugacy orbit `H((0 2)) \ S_3`), counting measures, and nontrivial integral value
`3`. -/
theorem split_twisted_baseChange_matching_perm3_witness :
    ∃ (θ : Equiv.Perm (Fin 3) ≃* Equiv.Perm (Fin 3)) (hθ : Function.Involutive θ)
      (g : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) (φ₁ φ₂ : Equiv.Perm (Fin 3) → ℂ),
      let _ : MeasurableSpace (Equiv.Perm (Fin 3)) := ⊤
      let _ : MeasurableSpace (Quotient (QuotientGroup.rightRel (splitTwistedCentralizer θ g))) := ⊤
      let _ : MeasurableSpace
        (Quotient (QuotientGroup.rightRel (ordinaryCentralizer (splitNorm θ g)))) := ⊤
      splitNorm θ g ≠ 1 ∧
        Nat.card (Quotient (QuotientGroup.rightRel (ordinaryCentralizer (splitNorm θ g)))) = 3 ∧
        MeasurePreserving (splitTwistedOrbitEquiv hθ g) Measure.count
            (Measure.count.prod Measure.count) ∧
        splitTwistedOrbitalIntegral θ g (fun p ↦ φ₁ p.1 * φ₂ p.2) Measure.count =
          ordinaryOrbitalIntegral (splitNorm θ g)
            (leftGroupConv Measure.count φ₁ (twistedTestFun θ φ₂)) Measure.count ∧
        splitTwistedOrbitalIntegral θ g (fun p ↦ φ₁ p.1 * φ₂ p.2) Measure.count = 3 := by
  classical
  let s02 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  let g : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) := (s02, 1)
  let φ₁ : Equiv.Perm (Fin 3) → ℂ := Set.indicator {perm3Swap} (fun _ ↦ 1)
  let φ₂ : Equiv.Perm (Fin 3) → ℂ := fun _ ↦ 1
  refine ⟨perm3Involution, perm3Involution_involutive, g, φ₁, φ₂, ?_⟩
  dsimp only
  let _ : MeasurableSpace (Equiv.Perm (Fin 3)) := ⊤
  let _ : MeasurableSpace
    (Quotient (QuotientGroup.rightRel (splitTwistedCentralizer perm3Involution g))) := ⊤
  let _ : MeasurableSpace
    (Quotient (QuotientGroup.rightRel (ordinaryCentralizer (splitNorm perm3Involution g)))) := ⊤
  have _ : DiscreteMeasurableSpace (Equiv.Perm (Fin 3)) := ⟨fun _ ↦ trivial⟩
  have _ : DiscreteMeasurableSpace
    (Quotient (QuotientGroup.rightRel (splitTwistedCentralizer perm3Involution g))) :=
    ⟨fun _ ↦ trivial⟩
  have _ : DiscreteMeasurableSpace
    (Quotient (QuotientGroup.rightRel (ordinaryCentralizer (splitNorm perm3Involution g)))) :=
    ⟨fun _ ↦ trivial⟩
  let e := splitTwistedOrbitEquiv perm3Involution_involutive g
  have hnorm : splitNorm perm3Involution g = s02 := by simp [g]
  have hne1 : splitNorm perm3Involution g ≠ 1 := by
    rw [hnorm]; decide
  have hcent_card : Fintype.card (ordinaryCentralizer (splitNorm perm3Involution g)) = 2 := by
    rw [hnorm, Fintype.card_subtype]
    have hfilt : (Finset.univ.filter fun x : Equiv.Perm (Fin 3) ↦
        x ∈ ordinaryCentralizer s02) = {1, s02} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_ordinaryCentralizer_iff,
        Finset.mem_insert, Finset.mem_singleton]
      revert x; decide
    rw [hfilt]
    decide
  have hquot_card : Fintype.card
      (Quotient (QuotientGroup.rightRel (ordinaryCentralizer (splitNorm perm3Involution g)))) =
      3 := by
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup
      (ordinaryCentralizer (splitNorm perm3Involution g))
    have hright : Fintype.card
        (Quotient (QuotientGroup.rightRel (ordinaryCentralizer (splitNorm perm3Involution g)))) =
        Fintype.card (Equiv.Perm (Fin 3) ⧸ ordinaryCentralizer (splitNorm perm3Involution g)) := by
      let eqv : Quotient (QuotientGroup.rightRel
            (ordinaryCentralizer (splitNorm perm3Involution g))) ≃
          (Equiv.Perm (Fin 3) ⧸ ordinaryCentralizer (splitNorm perm3Involution g)) :=
        { toFun := Quotient.lift (fun x ↦ QuotientGroup.mk x⁻¹) (fun a b h ↦ by
            rw [QuotientGroup.eq, inv_inv]
            have hr : b * a⁻¹ ∈ ordinaryCentralizer (splitNorm perm3Involution g) :=
              QuotientGroup.rightRel_apply.mp h
            simpa [mul_assoc] using (ordinaryCentralizer (splitNorm perm3Involution g)).inv_mem hr)
          invFun := Quotient.lift (fun x ↦ Quotient.mk _ x⁻¹) (fun a b h ↦ by
            apply Quotient.sound
            exact QuotientGroup.rightRel_apply.mpr (by
              rw [inv_inv]
              have hl : a⁻¹ * b ∈ ordinaryCentralizer (splitNorm perm3Involution g) :=
                QuotientGroup.leftRel_apply.mp h
              simpa [mul_assoc] using
                (ordinaryCentralizer (splitNorm perm3Involution g)).inv_mem hl))
          left_inv := fun q ↦ Quotient.inductionOn q fun x ↦ by simp
          right_inv := fun q ↦ Quotient.inductionOn q fun x ↦ by simp }
      exact Fintype.card_congr eqv
    have hS3 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
      rw [Nat.card_eq_fintype_card]; decide
    have hcent_nat : Nat.card (ordinaryCentralizer (splitNorm perm3Involution g)) = 2 := by
      rw [Nat.card_eq_fintype_card, hcent_card]
    rw [hright, ← Nat.card_eq_fintype_card]
    rw [hS3, hcent_nat] at hlag
    omega
  have hmp : MeasurePreserving e Measure.count (Measure.count.prod Measure.count) := by
    refine ⟨measurable_of_countable e, ?_⟩
    have hprod : (Measure.count : Measure (Quotient (QuotientGroup.rightRel
        (ordinaryCentralizer (splitNorm perm3Involution g))))).prod
        (Measure.count : Measure (Equiv.Perm (Fin 3))) = Measure.count :=
      Measure.ext_of_singleton fun ⟨a, b⟩ ↦ by
        rw [Measure.count_singleton, ← Set.singleton_prod_singleton, Measure.prod_prod,
          Measure.count_singleton, Measure.count_singleton, mul_one]
    rw [hprod]
    refine Measure.ext_of_singleton fun y ↦ ?_
    have hpre : e ⁻¹' {y} = {e.symm y} := by ext x; simp [Equiv.eq_symm_apply]
    rw [Measure.map_apply (measurable_of_countable e) (measurableSet_singleton y),
      hpre, Measure.count_singleton, Measure.count_singleton]
  have hmatch := split_twisted_baseChange_matching perm3Involution_involutive g
    Measure.count Measure.count Measure.count hmp φ₁ φ₂ Integrable.of_finite
  refine ⟨hne1, by rw [Nat.card_eq_fintype_card, hquot_card], hmp, hmatch, ?_⟩
  rw [hmatch, ordinaryOrbitalIntegral_def, MeasureTheory.integral_count]
  have hconv : ∀ w : Equiv.Perm (Fin 3),
      leftGroupConv Measure.count φ₁ (twistedTestFun perm3Involution φ₂) w = 1 := fun w ↦ by
    rw [leftGroupConv_apply, MeasureTheory.integral_count, Finset.sum_eq_single perm3Swap]
    · simp [φ₁, φ₂]
    · intro y _ hy; simp [φ₁, hy]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  simp only [hconv, Finset.sum_const, Finset.card_univ, hquot_card, nsmul_eq_mul, mul_one,
    Nat.cast_ofNat]

end GLSplitInvolution

end UnitaryEndoscopy
