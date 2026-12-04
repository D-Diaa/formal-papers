module

public import PaperLib.Geometry.Building.UnitaryTree
public import PaperLib.RepresentationTheory.KottwitzModuli.KottwitzSet
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Instances.Matrix

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Stable and Twisted Orbital Integrals for Unitary Base Change

This module develops $\theta$-twisted conjugation, $\theta$-twisted centralizers,
$\theta$-twisted orbital integrals, the unitary base-change involution $\theta_H$ on
$\mathrm{GL}_n(E)$ for an involutive $F$-automorphism $\sigma : E \simeq_F E$, the base-change
norm map $N_\theta(\delta) = \delta \theta(\delta)$, and the Lie-algebraic Weyl discriminant
comparison between $D_{G, \theta}(\delta)$ and $D_{U(\sigma, H)}(N_{\theta_H}(\delta))$.

All declarations are proved unconditionally under standard Lean axioms.
-/

public section

namespace PaperLib.UnitaryEndoscopy

open Matrix MeasureTheory
open scoped Matrix

/-! ### Part 1: $\theta$-Twisted Conjugation, Centralizers, and Twisted Orbital Integrals -/

section TwistedConjugation

variable {G : Type*} [Group G]

/-- Right $\theta$-twisted conjugation action $g \cdot_\theta \delta = g^{-1} \delta \theta(g)$
for a group automorphism $\theta$ of $G$. -/
@[expose] def twistedConj (θ : MulAut G) (g δ : G) : G := g⁻¹ * δ * θ g

theorem twistedConj_def (θ : MulAut G) (g δ : G) : twistedConj θ g δ = g⁻¹ * δ * θ g := rfl
@[simp] theorem twistedConj_one (θ : MulAut G) (δ : G) : twistedConj θ 1 δ = δ := by
  simp [twistedConj]
@[simp] theorem twistedConj_mul (θ : MulAut G) (h g δ : G) :
    twistedConj θ (h * g) δ = twistedConj θ g (twistedConj θ h δ) := by
  simp [twistedConj, mul_assoc]
@[simp] theorem twistedConj_inv_twistedConj (θ : MulAut G) (g δ : G) :
    twistedConj θ g⁻¹ (twistedConj θ g δ) = δ := by
  rw [← twistedConj_mul, mul_inv_cancel, twistedConj_one]
@[simp] theorem twistedConj_twistedConj_inv (θ : MulAut G) (g δ : G) :
    twistedConj θ g (twistedConj θ g⁻¹ δ) = δ := by
  rw [← twistedConj_mul, inv_mul_cancel, twistedConj_one]
theorem twistedConj_eq_sigmaConj (θ : MulAut G) (g δ : G) :
    twistedConj θ g δ = TauCeti.sigmaConj G θ.toMonoidHom g⁻¹ δ := by
  simp [twistedConj, TauCeti.sigmaConj_def]
@[simp] theorem twistedConj_id (g δ : G) : twistedConj (1 : MulAut G) g δ = g⁻¹ * δ * g := rfl

/-- The $\theta$-twisted centralizer subgroup
$G_\delta^\theta = \{h \in G \mid h^{-1} \delta \theta(h) = \delta\}$. -/
@[expose] def twistedCentralizer (θ : MulAut G) (δ : G) : Subgroup G where
  carrier := {h : G | twistedConj θ h δ = δ}
  one_mem' := twistedConj_one θ δ
  mul_mem' {a b} ha hb := by change twistedConj θ (a * b) δ = δ; rw [twistedConj_mul, ha, hb]
  inv_mem' {a} ha := by
    change twistedConj θ a⁻¹ δ = δ
    calc twistedConj θ a⁻¹ δ = twistedConj θ a⁻¹ (twistedConj θ a δ) := by rw [ha]
      _ = δ := twistedConj_inv_twistedConj θ a δ

theorem twistedCentralizer_def (θ : MulAut G) (δ : G) :
    (twistedCentralizer θ δ : Set G) = {h : G | h⁻¹ * δ * θ h = δ} := rfl
@[simp] theorem mem_twistedCentralizer_iff (θ : MulAut G) (δ h : G) :
    h ∈ twistedCentralizer θ δ ↔ h⁻¹ * δ * θ h = δ := Iff.rfl

theorem mem_twistedCentralizer_iff_mul_eq (θ : MulAut G) (δ h : G) :
    h ∈ twistedCentralizer θ δ ↔ δ * θ h = h * δ := by
  rw [mem_twistedCentralizer_iff]
  exact ⟨fun hh ↦ by calc δ * θ h = h * (h⁻¹ * δ * θ h) := by simp [mul_assoc]
                          _ = h * δ := by rw [hh],
         fun hh ↦ by calc h⁻¹ * δ * θ h = h⁻¹ * (δ * θ h) := by rw [mul_assoc]
                          _ = h⁻¹ * (h * δ) := by rw [hh]
                          _ = δ := by simp⟩

theorem twistedCentralizer_eq_sigmaCentralizer (θ : MulAut G) (δ : G) :
    twistedCentralizer θ δ = TauCeti.sigmaCentralizer G θ.toMonoidHom δ := by
  ext h; rw [mem_twistedCentralizer_iff_mul_eq, TauCeti.mem_sigmaCentralizer_iff_mul_eq]
  exact eq_comm

theorem mem_twistedCentralizer_iff_mem_sigmaCentralizer (θ : MulAut G) (δ h : G) :
    h ∈ twistedCentralizer θ δ ↔ h ∈ TauCeti.sigmaCentralizer G θ.toMonoidHom δ := by
  rw [twistedCentralizer_eq_sigmaCentralizer]

theorem mem_twistedCentralizer_iff_inv_mem_sigmaCentralizer (θ : MulAut G) (δ h : G) :
    h ∈ twistedCentralizer θ δ ↔ h⁻¹ ∈ TauCeti.sigmaCentralizer G θ.toMonoidHom δ := by
  rw [twistedCentralizer_eq_sigmaCentralizer, Subgroup.inv_mem_iff]

theorem twistedCentralizer_id (δ : G) :
    twistedCentralizer (1 : MulAut G) δ = Subgroup.centralizer {δ} := by
  ext h; rw [mem_twistedCentralizer_iff_mul_eq, Subgroup.mem_centralizer_singleton_iff]
  simp [Commute, SemiconjBy, eq_comm]

/-- Evaluation map from the right-coset space $G_\delta^\theta \backslash G$ to the
$\theta$-twisted conjugacy class of $\delta$ in $G$. -/
def twistedOrbEval (θ : MulAut G) (δ : G) :
    Quotient (QuotientGroup.rightRel (twistedCentralizer θ δ)) → G :=
  Quotient.lift (fun g ↦ twistedConj θ g δ) fun g₁ g₂ hrel ↦ by
    have hact : twistedConj θ (g₂ * g₁⁻¹) δ = δ := (QuotientGroup.rightRel_apply).mp hrel
    calc twistedConj θ g₁ δ = twistedConj θ g₁ (twistedConj θ (g₂ * g₁⁻¹) δ) := by rw [hact]
      _ = twistedConj θ (g₂ * g₁⁻¹ * g₁) δ := (twistedConj_mul θ (g₂ * g₁⁻¹) g₁ δ).symm
      _ = twistedConj θ g₂ δ := by simp

@[simp] theorem twistedOrbEval_mk (θ : MulAut G) (δ g : G) :
    twistedOrbEval θ δ (Quotient.mk (QuotientGroup.rightRel (twistedCentralizer θ δ)) g) =
      g⁻¹ * δ * θ g := by rfl

theorem twistedOrbEval_id_mk (δ g : G) :
    twistedOrbEval (1 : MulAut G) δ
        (Quotient.mk (QuotientGroup.rightRel (twistedCentralizer (1 : MulAut G) δ)) g) =
      g⁻¹ * δ * g := by rfl

theorem twistedOrbEval_injective (θ : MulAut G) (δ : G) :
    Function.Injective (twistedOrbEval θ δ) := by
  intro q₁ q₂ hq
  refine Quotient.inductionOn₂ q₁ q₂ (fun g₁ g₂ heq ↦ Quotient.sound ?_) hq
  change QuotientGroup.rightRel (twistedCentralizer θ δ) g₁ g₂
  rw [QuotientGroup.rightRel_apply, mem_twistedCentralizer_iff]
  have h1 : g₁⁻¹ * δ * θ g₁ = g₂⁻¹ * δ * θ g₂ := heq
  calc (g₂ * g₁⁻¹)⁻¹ * δ * θ (g₂ * g₁⁻¹)
        = g₁ * (g₂⁻¹ * δ * θ g₂) * (θ g₁)⁻¹ := by simp [mul_assoc]
    _ = g₁ * (g₁⁻¹ * δ * θ g₁) * (θ g₁)⁻¹ := by rw [← h1]
    _ = δ := by simp [mul_assoc]

theorem continuous_twistedOrbEval [TopologicalSpace G] [IsTopologicalGroup G]
    (θ : MulAut G) (hθ : Continuous θ) (δ : G) : Continuous (twistedOrbEval θ δ) :=
  continuous_quot_lift _ ((continuous_inv.mul continuous_const).mul hθ)

/-- Canonical bijection between right-coset orbit spaces induced by $\theta$-twisted
conjugation $\delta \mapsto h^{-1}\delta\theta(h)$, sending $[g] \mapsto [h^{-1} g]$. -/
def twistedConjQuotEquiv (θ : MulAut G) (h δ : G) :
    Quotient (QuotientGroup.rightRel (twistedCentralizer θ δ)) ≃
      Quotient (QuotientGroup.rightRel (twistedCentralizer θ (twistedConj θ h δ))) where
  toFun := Quotient.map' (fun g ↦ h⁻¹ * g) fun g₁ g₂ hrel ↦ by
    have hact : twistedConj θ (g₂ * g₁⁻¹) δ = δ := (QuotientGroup.rightRel_apply).mp hrel
    change QuotientGroup.rightRel _ _ _
    rw [QuotientGroup.rightRel_apply, mem_twistedCentralizer_iff,
      show (h⁻¹ * g₂) * (h⁻¹ * g₁)⁻¹ = h⁻¹ * (g₂ * g₁⁻¹) * h by simp [mul_assoc]]
    change twistedConj θ (h⁻¹ * (g₂ * g₁⁻¹) * h) (twistedConj θ h δ) = twistedConj θ h δ
    rw [twistedConj_mul, twistedConj_mul, twistedConj_inv_twistedConj, hact]
  invFun := Quotient.map' (fun g ↦ h * g) fun g₁ g₂ hrel ↦ by
    have hact : twistedConj θ (g₂ * g₁⁻¹) (twistedConj θ h δ) = twistedConj θ h δ :=
      (QuotientGroup.rightRel_apply).mp hrel
    change QuotientGroup.rightRel _ _ _
    rw [QuotientGroup.rightRel_apply, mem_twistedCentralizer_iff,
      show (h * g₂) * (h * g₁)⁻¹ = h * (g₂ * g₁⁻¹) * h⁻¹ by simp [mul_assoc]]
    change twistedConj θ (h * (g₂ * g₁⁻¹) * h⁻¹) δ = δ
    rw [twistedConj_mul, twistedConj_mul, hact, twistedConj_inv_twistedConj]
  left_inv q := Quotient.inductionOn q fun g ↦ by
    change Quotient.mk _ (h * (h⁻¹ * g)) = Quotient.mk _ g; simp
  right_inv q := Quotient.inductionOn q fun g ↦ by
    change Quotient.mk _ (h⁻¹ * (h * g)) = Quotient.mk _ g; simp

@[simp] theorem twistedConjQuotEquiv_mk (θ : MulAut G) (h δ g : G) :
    twistedConjQuotEquiv θ h δ
        (Quotient.mk (QuotientGroup.rightRel (twistedCentralizer θ δ)) g) =
      Quotient.mk (QuotientGroup.rightRel (twistedCentralizer θ (twistedConj θ h δ)))
        (h⁻¹ * g) := by rfl

@[simp] theorem twistedConjQuotEquiv_symm_mk (θ : MulAut G) (h δ g : G) :
    (twistedConjQuotEquiv θ h δ).symm
        (Quotient.mk (QuotientGroup.rightRel (twistedCentralizer θ (twistedConj θ h δ))) g) =
      Quotient.mk (QuotientGroup.rightRel (twistedCentralizer θ δ)) (h * g) := by rfl

@[simp] theorem twistedOrbEval_twistedConjQuotEquiv (θ : MulAut G) (h δ : G)
    (q : Quotient (QuotientGroup.rightRel (twistedCentralizer θ δ))) :
    twistedOrbEval θ (twistedConj θ h δ) (twistedConjQuotEquiv θ h δ q) =
      twistedOrbEval θ δ q :=
  Quotient.inductionOn q fun g ↦ by
    simp only [twistedConjQuotEquiv_mk, twistedOrbEval_mk]
    change twistedConj θ (h⁻¹ * g) (twistedConj θ h δ) = twistedConj θ g δ
    rw [← twistedConj_mul, mul_inv_cancel_left]

/-- Topological homeomorphism refining `twistedConjQuotEquiv` for a topological group $G$. -/
def twistedConjQuotHomeomorph [TopologicalSpace G] [IsTopologicalGroup G]
    (θ : MulAut G) (h δ : G) :
    Quotient (QuotientGroup.rightRel (twistedCentralizer θ δ)) ≃ₜ
      Quotient (QuotientGroup.rightRel (twistedCentralizer θ (twistedConj θ h δ))) where
  toEquiv := twistedConjQuotEquiv θ h δ
  continuous_toFun :=
    continuous_quot_lift _ (continuous_quot_mk.comp (continuous_const.mul continuous_id))
  continuous_invFun :=
    continuous_quot_lift _ (continuous_quot_mk.comp (continuous_const.mul continuous_id))

@[simp] theorem coe_twistedConjQuotHomeomorph [TopologicalSpace G] [IsTopologicalGroup G]
    (θ : MulAut G) (h δ : G) :
    ⇑(twistedConjQuotHomeomorph θ h δ) = ⇑(twistedConjQuotEquiv θ h δ) := by rfl

/-- The $\theta$-twisted orbital integral $TO_\delta(\phi, \mu)$ of a complex-valued function
$\phi : G \to \mathbb{C}$ against a Borel measure $\mu$ on $G_\delta^\theta \backslash G$. -/
noncomputable def twistedOrbitalIntegral [TopologicalSpace G] (θ : MulAut G) (δ : G)
    (φ : G → ℂ)
    (μ : @Measure (Quotient (QuotientGroup.rightRel (twistedCentralizer θ δ))) (borel _)) : ℂ :=
  @MeasureTheory.integral _ ℂ _ _ (borel _) μ (fun q ↦ φ (twistedOrbEval θ δ q))

theorem twistedOrbitalIntegral_def [TopologicalSpace G] (θ : MulAut G) (δ : G) (φ : G → ℂ)
    (μ : @Measure (Quotient (QuotientGroup.rightRel (twistedCentralizer θ δ))) (borel _)) :
    twistedOrbitalIntegral θ δ φ μ =
      @MeasureTheory.integral _ ℂ _ _ (borel _) μ (fun q ↦ φ (twistedOrbEval θ δ q)) := by rfl

@[simp] theorem twistedOrbitalIntegral_zero [TopologicalSpace G] (θ : MulAut G) (δ : G)
    (μ : @Measure (Quotient (QuotientGroup.rightRel (twistedCentralizer θ δ))) (borel _)) :
    twistedOrbitalIntegral θ δ 0 μ = 0 := by
  let _ : MeasurableSpace (Quotient (QuotientGroup.rightRel (twistedCentralizer θ δ))) := borel _
  simp [twistedOrbitalIntegral]

theorem twistedOrbitalIntegral_smul [TopologicalSpace G] (θ : MulAut G) (δ : G) (c : ℂ)
    (φ : G → ℂ)
    (μ : @Measure (Quotient (QuotientGroup.rightRel (twistedCentralizer θ δ))) (borel _)) :
    twistedOrbitalIntegral θ δ (c • φ) μ = c * twistedOrbitalIntegral θ δ φ μ := by
  let _ : MeasurableSpace (Quotient (QuotientGroup.rightRel (twistedCentralizer θ δ))) := borel _
  simpa [twistedOrbitalIntegral, smul_eq_mul] using
    (MeasureTheory.integral_const_mul c (fun q ↦ φ (twistedOrbEval θ δ q)) (μ := μ))

theorem twistedOrbitalIntegral_add [TopologicalSpace G] (θ : MulAut G) (δ : G)
    {φ₁ φ₂ : G → ℂ}
    {μ : @Measure (Quotient (QuotientGroup.rightRel (twistedCentralizer θ δ))) (borel _)}
    (h₁ : Integrable[borel _] (fun q ↦ φ₁ (twistedOrbEval θ δ q)) μ)
    (h₂ : Integrable[borel _] (fun q ↦ φ₂ (twistedOrbEval θ δ q)) μ) :
    twistedOrbitalIntegral θ δ (φ₁ + φ₂) μ =
      twistedOrbitalIntegral θ δ φ₁ μ + twistedOrbitalIntegral θ δ φ₂ μ := by
  let _ : MeasurableSpace (Quotient (QuotientGroup.rightRel (twistedCentralizer θ δ))) := borel _
  simpa [twistedOrbitalIntegral] using MeasureTheory.integral_add h₁ h₂

theorem twistedOrbitalIntegral_eq_zero_of_disjoint [TopologicalSpace G] (θ : MulAut G) (δ : G)
    (φ : G → ℂ)
    (μ : @Measure (Quotient (QuotientGroup.rightRel (twistedCentralizer θ δ))) (borel _))
    (hφ : ∀ g : G, φ (g⁻¹ * δ * θ g) = 0) :
    twistedOrbitalIntegral θ δ φ μ = 0 := by
  let _ : MeasurableSpace (Quotient (QuotientGroup.rightRel (twistedCentralizer θ δ))) := borel _
  have hzero : (fun q ↦ φ (twistedOrbEval θ δ q)) = fun _ ↦ (0 : ℂ) := funext fun q ↦
    Quotient.inductionOn q fun g ↦ by simpa [twistedOrbEval_mk] using hφ g
  simp [twistedOrbitalIntegral, hzero]

/-- For the identity automorphism `1 : MulAut G`, the $\theta$-twisted orbital integral coincides
with the ordinary orbital integral over $G_\delta \backslash G$. -/
theorem twistedOrbitalIntegral_id_eq_ordinary [TopologicalSpace G] (δ : G) (φ : G → ℂ)
    (μ : @Measure (Quotient (QuotientGroup.rightRel (twistedCentralizer (1 : MulAut G) δ)))
      (borel _)) :
    twistedOrbitalIntegral (1 : MulAut G) δ φ μ =
      @MeasureTheory.integral _ ℂ _ _ (borel _) μ
        (fun q ↦ φ (Quotient.lift (fun g : G ↦ g⁻¹ * δ * g) (fun g₁ g₂ hrel ↦ by
          have hcomm : δ * (g₂ * g₁⁻¹) = (g₂ * g₁⁻¹) * δ :=
            (mem_twistedCentralizer_iff_mul_eq (1 : MulAut G) δ _).mp
              ((QuotientGroup.rightRel_apply).mp hrel)
          calc g₁⁻¹ * δ * g₁ = g₁⁻¹ * ((g₂ * g₁⁻¹)⁻¹ * ((g₂ * g₁⁻¹) * δ)) * g₁ := by group
            _ = g₁⁻¹ * ((g₂ * g₁⁻¹)⁻¹ * (δ * (g₂ * g₁⁻¹))) * g₁ := by rw [← hcomm]
            _ = g₂⁻¹ * δ * g₂ := by group) q)) := by rfl

/-- $\theta$-twisted conjugation invariance: pushing the orbit measure forward along
`twistedConjQuotEquiv` leaves the $\theta$-twisted orbital integral unchanged. -/
theorem twistedOrbitalIntegral_twistedConj_eq [TopologicalSpace G] [IsTopologicalGroup G]
    (θ : MulAut G) (h δ : G) (φ : G → ℂ)
    (μ : @Measure (Quotient (QuotientGroup.rightRel (twistedCentralizer θ δ))) (borel _)) :
    twistedOrbitalIntegral θ (twistedConj θ h δ) φ
        (@Measure.map _ _ (borel _) (borel _) (twistedConjQuotEquiv θ h δ) μ) =
      twistedOrbitalIntegral θ δ φ μ := by
  let _ : MeasurableSpace (Quotient (QuotientGroup.rightRel (twistedCentralizer θ δ))) := borel _
  let _ : MeasurableSpace
      (Quotient (QuotientGroup.rightRel (twistedCentralizer θ (twistedConj θ h δ)))) := borel _
  have _ : BorelSpace (Quotient (QuotientGroup.rightRel (twistedCentralizer θ δ))) := ⟨rfl⟩
  have _ : BorelSpace
      (Quotient (QuotientGroup.rightRel (twistedCentralizer θ (twistedConj θ h δ)))) := ⟨rfl⟩
  let e := (twistedConjQuotHomeomorph θ h δ).toMeasurableEquiv
  have hmap : Measure.map (twistedConjQuotEquiv θ h δ) μ = Measure.map e μ := rfl
  rw [twistedOrbitalIntegral_def, hmap, MeasureTheory.integral_map_equiv]
  simp only [twistedOrbitalIntegral_def]
  congr 1; funext q; exact congrArg φ (twistedOrbEval_twistedConjQuotEquiv θ h δ q)

theorem twistedOrbitalIntegral_dirac [TopologicalSpace G] (θ : MulAut G) (δ g : G) (φ : G → ℂ)
    [@MeasurableSingletonClass
      (Quotient (QuotientGroup.rightRel (twistedCentralizer θ δ))) (borel _)] :
    twistedOrbitalIntegral θ δ φ
        (@Measure.dirac _ (borel _)
          (Quotient.mk (QuotientGroup.rightRel (twistedCentralizer θ δ)) g)) =
      φ (g⁻¹ * δ * θ g) := by
  let _ : MeasurableSpace (Quotient (QuotientGroup.rightRel (twistedCentralizer θ δ))) := borel _
  rw [twistedOrbitalIntegral_def, MeasureTheory.integral_dirac, twistedOrbEval_mk]

theorem twistedOrbitalIntegral_dirac_of_continuous [TopologicalSpace G] [IsTopologicalGroup G]
    (θ : MulAut G) (hθ : Continuous θ) (δ g : G) {φ : G → ℂ} (hφ : Continuous φ) :
    twistedOrbitalIntegral θ δ φ
        (@Measure.dirac _ (borel _)
          (Quotient.mk (QuotientGroup.rightRel (twistedCentralizer θ δ)) g)) =
      φ (g⁻¹ * δ * θ g) := by
  let _ : MeasurableSpace (Quotient (QuotientGroup.rightRel (twistedCentralizer θ δ))) := borel _
  have _ : BorelSpace (Quotient (QuotientGroup.rightRel (twistedCentralizer θ δ))) := ⟨rfl⟩
  have hcont : Continuous (fun q ↦ φ (twistedOrbEval θ δ q)) :=
    hφ.comp (continuous_twistedOrbEval θ hθ δ)
  rw [twistedOrbitalIntegral_def, MeasureTheory.integral_dirac' _ _ hcont.stronglyMeasurable,
    twistedOrbEval_mk]

/-- The base-change norm map $N_\theta(\delta) = \delta \cdot \theta(\delta)$. -/
@[expose] def twistedNorm (θ : MulAut G) (δ : G) : G := δ * θ δ
theorem twistedNorm_def (θ : MulAut G) (δ : G) : twistedNorm θ δ = δ * θ δ := rfl
@[simp] theorem twistedNorm_one (θ : MulAut G) : twistedNorm θ 1 = 1 := by simp [twistedNorm]

/-- For an involution $\theta$, $N_\theta(g^{-1}\delta\theta(g)) = g^{-1} N_\theta(\delta) g$. -/
theorem twistedNorm_twistedConj {θ : MulAut G} (hθ : Function.Involutive θ) (g δ : G) :
    twistedNorm θ (twistedConj θ g δ) = g⁻¹ * twistedNorm θ δ * g := by
  simp only [twistedNorm, twistedConj, map_mul, map_inv, hθ g]; group

/-- If $\theta$ is an involution and $\delta$ commutes with $\theta(\delta)$, then
$N_\theta(\delta)$ is fixed by $\theta$. -/
theorem twistedNorm_fixed_of_commute {θ : MulAut G} (hθ : Function.Involutive θ) {δ : G}
    (hcomm : Commute δ (θ δ)) : θ (twistedNorm θ δ) = twistedNorm θ δ := by
  simp only [twistedNorm, map_mul, hθ δ]; exact hcomm.eq.symm

end TwistedConjugation

/-! ### Part 2: Unitary Base-Change Involution, Lie Algebras, and Weyl Discriminants -/

section UnitaryBaseChange

variable {F E : Type*} [Field F] [Field E] [Algebra F E] {n : ℕ}

private theorem gl_mul_inv_val (g : GL (Fin n) E) : g.1 * (g⁻¹ : GL (Fin n) E).1 = 1 :=
  Units.mul_inv g

private theorem gl_inv_mul_val (g : GL (Fin n) E) : (g⁻¹ : GL (Fin n) E).1 * g.1 = 1 :=
  Units.inv_mul g

private theorem matrix_map_ae_mul (σ : E ≃ₐ[F] E) (A B : Matrix (Fin n) (Fin n) E) :
    (A * B).map σ = A.map σ * B.map σ := by ext i j; simp [Matrix.mul_apply]
private theorem matrix_map_ae_neg (σ : E ≃ₐ[F] E) (A : Matrix (Fin n) (Fin n) E) :
    (-A).map σ = -A.map σ := by ext i j; simp
private theorem coe_sigmaTransposeGL_ae (σ : E ≃ₐ[F] E) (g : GL (Fin n) E) :
    (BruhatTits.sigmaTransposeGL σ.toRingHom g).1 = (g.1.map σ)ᵀ :=
  BruhatTits.coe_sigmaTransposeGL σ.toRingHom g
private theorem sigmaTransposeGL_eq_self_of_hermitian (σ : E ≃ₐ[F] E)
    {H : GL (Fin n) E} (hH : (H.1.map σ)ᵀ = H.1) :
    BruhatTits.sigmaTransposeGL σ.toRingHom H = H := by
  ext i j
  simpa [coe_sigmaTransposeGL_ae] using congrArg (fun M : Matrix (Fin n) (Fin n) E ↦ M i j) hH
private theorem inv_map_transpose_of_hermitian (σ : E ≃ₐ[F] E)
    {H : GL (Fin n) E} (hH : (H.1.map σ)ᵀ = H.1) :
    ((H⁻¹ : GL (Fin n) E).1.map σ)ᵀ = (H⁻¹ : GL (Fin n) E).1 := by
  rw [← coe_sigmaTransposeGL_ae σ H⁻¹, BruhatTits.sigmaTransposeGL_inv,
    sigmaTransposeGL_eq_self_of_hermitian σ hH]
private theorem map_transpose_inv_gl (σ : E ≃ₐ[F] E) (g : GL (Fin n) E) :
    ((g⁻¹ : GL (Fin n) E).1.map σ)ᵀ =
      ((BruhatTits.sigmaTransposeGL σ.toRingHom g)⁻¹ : GL (Fin n) E).1 := by
  rw [← coe_sigmaTransposeGL_ae σ g⁻¹, BruhatTits.sigmaTransposeGL_inv]
private theorem smul_matrix_apply (a : F) (X : Matrix (Fin n) (Fin n) E) (i j : Fin n) :
    (a • X) i j = algebraMap F E a * X i j := by rw [Matrix.smul_apply, Algebra.smul_def]

variable (F) in
/-- Scalar multiplication by $\eta \in E$ as an $F$-linear endomorphism of $M_n(E)$. -/
def etaMulLinearMap (η : E) :
    Matrix (Fin n) (Fin n) E →ₗ[F] Matrix (Fin n) (Fin n) E where
  toFun X := η • X
  map_add' X Y := smul_add η X Y
  map_smul' a X := by
    ext i j; rw [RingHom.id_apply, Matrix.smul_apply, smul_matrix_apply, smul_matrix_apply,
      Matrix.smul_apply, smul_eq_mul, smul_eq_mul]; ring

@[simp] theorem etaMulLinearMap_apply (η : E) (X : Matrix (Fin n) (Fin n) E) :
    etaMulLinearMap F η X = η • X := by rfl

private theorem eta_smul_comm_F (η : E) (a : F) (X : Matrix (Fin n) (Fin n) E) :
    η • (a • X) = a • (η • X) := by
  ext i j; rw [Matrix.smul_apply, smul_matrix_apply, smul_matrix_apply, Matrix.smul_apply,
    smul_eq_mul, smul_eq_mul]; ring

/-- The adjoint action $\mathrm{Ad}(g)(X) = g X g^{-1}$ as an $E$-linear endomorphism of
$M_n(E)$. -/
def adjointEndE (g : GL (Fin n) E) :
    Matrix (Fin n) (Fin n) E →ₗ[E] Matrix (Fin n) (Fin n) E where
  toFun X := g.1 * X * (g⁻¹ : GL (Fin n) E).1
  map_add' X Y := by simp [mul_add, add_mul]
  map_smul' c X := by simp

@[simp] theorem adjointEndE_apply (g : GL (Fin n) E) (X : Matrix (Fin n) (Fin n) E) :
    adjointEndE g X = g.1 * X * (g⁻¹ : GL (Fin n) E).1 := by rfl

variable (F) in
/-- The adjoint action $\mathrm{Ad}(g)(X) = g X g^{-1}$ viewed as an $F$-linear endomorphism of
$M_n(E)$. -/
def adjointEnd (g : GL (Fin n) E) :
    Matrix (Fin n) (Fin n) E →ₗ[F] Matrix (Fin n) (Fin n) E :=
  (adjointEndE g).restrictScalars F

@[simp] theorem adjointEnd_apply (g : GL (Fin n) E) (X : Matrix (Fin n) (Fin n) E) :
    adjointEnd F g X = g.1 * X * (g⁻¹ : GL (Fin n) E).1 := by rfl
@[simp] theorem adjointEnd_one : adjointEnd F (1 : GL (Fin n) E) = LinearMap.id := by
  ext X i j; simp
theorem adjointEnd_mul (g h : GL (Fin n) E) :
    adjointEnd F (g * h) = (adjointEnd F g).comp (adjointEnd F h) := by
  ext X i j; simp [Matrix.mul_assoc]

section Discriminant

variable (σ : E ≃ₐ[F] E) (hσ : Function.Involutive σ)
  (H : GL (Fin n) E) (hH : (H.1.map σ)ᵀ = H.1)

/-- The unitary base-change involution $\theta_H(g) = H^{-1} (\sigma(g)^T)^{-1} H$ on
$\mathrm{GL}_n(E)$ attached to an involutive $F$-automorphism $\sigma$ of $E$ and an invertible
$\sigma$-Hermitian matrix $H$. -/
def unitaryBaseChangeInvolution : MulAut (GL (Fin n) E) where
  toFun g := H⁻¹ * (BruhatTits.sigmaTransposeGL σ.toRingHom g)⁻¹ * H
  invFun g := H⁻¹ * (BruhatTits.sigmaTransposeGL σ.toRingHom g)⁻¹ * H
  left_inv g := by
    have hH' := sigmaTransposeGL_eq_self_of_hermitian σ hH
    have hσ' : Function.Involutive σ.toRingHom := hσ
    simp only [BruhatTits.sigmaTransposeGL_mul, BruhatTits.sigmaTransposeGL_inv, hH',
      BruhatTits.sigmaTransposeGL_sigmaTransposeGL hσ', _root_.mul_inv_rev]; group
  right_inv g := by
    have hH' := sigmaTransposeGL_eq_self_of_hermitian σ hH
    have hσ' : Function.Involutive σ.toRingHom := hσ
    simp only [BruhatTits.sigmaTransposeGL_mul, BruhatTits.sigmaTransposeGL_inv, hH',
      BruhatTits.sigmaTransposeGL_sigmaTransposeGL hσ', _root_.mul_inv_rev]; group
  map_mul' g₁ g₂ := by simp only [BruhatTits.sigmaTransposeGL_mul, _root_.mul_inv_rev]; group

@[simp] theorem unitaryBaseChangeInvolution_apply (g : GL (Fin n) E) :
    unitaryBaseChangeInvolution σ hσ H hH g =
      H⁻¹ * (BruhatTits.sigmaTransposeGL σ.toRingHom g)⁻¹ * H := by rfl

theorem unitaryBaseChangeInvolution_involutive :
    Function.Involutive (unitaryBaseChangeInvolution σ hσ H hH) :=
  (unitaryBaseChangeInvolution σ hσ H hH).left_inv

theorem unitaryBaseChangeInvolution_apply_apply (g : GL (Fin n) E) :
    unitaryBaseChangeInvolution σ hσ H hH (unitaryBaseChangeInvolution σ hσ H hH g) = g :=
  unitaryBaseChangeInvolution_involutive σ hσ H hH g

theorem unitaryBaseChangeInvolution_fixed_iff (g : GL (Fin n) E) :
    unitaryBaseChangeInvolution σ hσ H hH g = g ↔
      g ∈ BruhatTits.unitaryGroup σ.toRingHom H.1 := by
  rw [unitaryBaseChangeInvolution_apply, BruhatTits.mem_unitaryGroup_iff]
  constructor
  · intro hg
    have hmul : BruhatTits.sigmaTransposeGL σ.toRingHom g * H * g = H := by
      calc BruhatTits.sigmaTransposeGL σ.toRingHom g * H * g
            = BruhatTits.sigmaTransposeGL σ.toRingHom g * H *
                (H⁻¹ * (BruhatTits.sigmaTransposeGL σ.toRingHom g)⁻¹ * H) := by rw [hg]
        _ = H := by group
    simpa [BruhatTits.coe_sigmaTransposeGL, Matrix.mul_assoc] using
      congrArg (fun x : GL (Fin n) E ↦ x.1) hmul
  · intro hg
    have hmul : BruhatTits.sigmaTransposeGL σ.toRingHom g * H * g = H :=
      Units.ext (by simpa [BruhatTits.coe_sigmaTransposeGL, Matrix.mul_assoc] using hg)
    calc H⁻¹ * (BruhatTits.sigmaTransposeGL σ.toRingHom g)⁻¹ * H
          = H⁻¹ * (BruhatTits.sigmaTransposeGL σ.toRingHom g)⁻¹ *
              (BruhatTits.sigmaTransposeGL σ.toRingHom g * H * g) := by rw [hmul]
      _ = g := by group

theorem twistedNorm_mem_unitaryGroup_of_commute {δ : GL (Fin n) E}
    (hcomm : Commute δ (unitaryBaseChangeInvolution σ hσ H hH δ)) :
    twistedNorm (unitaryBaseChangeInvolution σ hσ H hH) δ ∈
      BruhatTits.unitaryGroup σ.toRingHom H.1 := by
  rw [← unitaryBaseChangeInvolution_fixed_iff σ hσ H hH]
  exact twistedNorm_fixed_of_commute (unitaryBaseChangeInvolution_involutive σ hσ H hH) hcomm

/-- The differential $d\theta_H(X) = -H^{-1} \sigma(X)^T H$ of the unitary base-change
involution, viewed as an $F$-linear endomorphism of $M_n(E)$. -/
def unitaryBaseChangeDiff :
    Matrix (Fin n) (Fin n) E →ₗ[F] Matrix (Fin n) (Fin n) E where
  toFun X := -((H⁻¹ : GL (Fin n) E).1 * (X.map σ)ᵀ * H.1)
  map_add' X Y := by
    rw [show ((X + Y).map σ)ᵀ = (X.map σ)ᵀ + (Y.map σ)ᵀ by ext i j; simp,
      Matrix.mul_add, Matrix.add_mul, neg_add]
  map_smul' a X := by
    have h1 : ((a • X).map σ)ᵀ = a • (X.map σ)ᵀ := by
      ext i j; rw [Matrix.transpose_apply, Matrix.map_apply, smul_matrix_apply, smul_matrix_apply,
        Matrix.transpose_apply, Matrix.map_apply, map_mul, AlgEquiv.commutes]
    rw [RingHom.id_apply, h1]; ext i j
    rw [Matrix.neg_apply, smul_matrix_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.mul_apply, smul_matrix_apply, mul_neg, Finset.mul_sum, Finset.sum_mul]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

@[simp] theorem unitaryBaseChangeDiff_apply (X : Matrix (Fin n) (Fin n) E) :
    unitaryBaseChangeDiff σ H X = -((H⁻¹ : GL (Fin n) E).1 * (X.map σ)ᵀ * H.1) := by rfl

theorem unitaryBaseChangeDiff_smul_E (c : E) (X : Matrix (Fin n) (Fin n) E) :
    unitaryBaseChangeDiff σ H (c • X) = σ c • unitaryBaseChangeDiff σ H X := by
  have h1 : ((c • X).map σ)ᵀ = σ c • (X.map σ)ᵀ := by ext i j; simp
  simp only [unitaryBaseChangeDiff_apply, h1, Matrix.mul_smul, Matrix.smul_mul, smul_neg]

include hσ hH in
theorem unitaryBaseChangeDiff_involutive : Function.Involutive (unitaryBaseChangeDiff σ H) :=
  fun X ↦ by
    have hX : ((X.map σ)ᵀ.map σ)ᵀ = X := by ext i j; exact hσ (X i j)
    have hmul : (((H⁻¹ : GL (Fin n) E).1 * (X.map σ)ᵀ * H.1).map σ)ᵀ =
        H.1 * X * (H⁻¹ : GL (Fin n) E).1 := by
      rw [matrix_map_ae_mul, matrix_map_ae_mul, Matrix.transpose_mul, Matrix.transpose_mul,
        hH, inv_map_transpose_of_hermitian σ hH, hX, Matrix.mul_assoc]
    rw [unitaryBaseChangeDiff_apply, unitaryBaseChangeDiff_apply,
      show ((-((H⁻¹ : GL (Fin n) E).1 * (X.map σ)ᵀ * H.1)).map σ)ᵀ =
        -(H.1 * X * (H⁻¹ : GL (Fin n) E).1) by rw [matrix_map_ae_neg, Matrix.transpose_neg, hmul],
      Matrix.mul_neg, Matrix.neg_mul, neg_neg]
    calc (H⁻¹ : GL (Fin n) E).1 * (H.1 * X * (H⁻¹ : GL (Fin n) E).1) * H.1
          = ((H⁻¹ : GL (Fin n) E).1 * H.1) * X * ((H⁻¹ : GL (Fin n) E).1 * H.1) := by
            simp only [Matrix.mul_assoc]
      _ = X := by rw [gl_inv_mul_val, Matrix.one_mul, Matrix.mul_one]

include hσ hH in
theorem unitaryBaseChangeDiff_apply_apply (X : Matrix (Fin n) (Fin n) E) :
    unitaryBaseChangeDiff σ H (unitaryBaseChangeDiff σ H X) = X :=
  unitaryBaseChangeDiff_involutive σ hσ H hH X

/-- The unitary Lie algebra $\mathfrak{u}(\sigma, H) = \{X \in M_n(E) \mid d\theta_H(X) = X\}$
as an $F$-submodule of $M_n(E)$. -/
def unitaryLieSubmodule : Submodule F (Matrix (Fin n) (Fin n) E) :=
  LinearMap.ker (LinearMap.id - unitaryBaseChangeDiff σ H)

@[simp] theorem mem_unitaryLieSubmodule_iff {X : Matrix (Fin n) (Fin n) E} :
    X ∈ unitaryLieSubmodule σ H ↔ unitaryBaseChangeDiff σ H X = X := by
  rw [unitaryLieSubmodule, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
    sub_eq_zero, eq_comm]

theorem mem_unitaryLieSubmodule_iff_skewHermitian {X : Matrix (Fin n) (Fin n) E} :
    X ∈ unitaryLieSubmodule σ H ↔ H.1 * X + (X.map σ)ᵀ * H.1 = 0 := by
  rw [mem_unitaryLieSubmodule_iff, unitaryBaseChangeDiff_apply]
  constructor
  · intro hX
    have h1 := congrArg (fun M ↦ H.1 * M) hX
    rw [Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      gl_mul_inv_val, Matrix.one_mul] at h1
    rw [← h1, neg_add_cancel]
  · intro hskew
    have h2 := congrArg (fun M ↦ (H⁻¹ : GL (Fin n) E).1 * M) (eq_neg_of_add_eq_zero_left hskew)
    rw [← Matrix.mul_assoc, gl_inv_mul_val, Matrix.one_mul, Matrix.mul_neg,
      ← Matrix.mul_assoc] at h2
    exact h2.symm

include hσ hH in
/-- Direct-sum decomposition $M_n(E) = \mathfrak{u}(\sigma, H) \oplus \eta \mathfrak{u}(\sigma, H)$
as $F$-vector spaces when $\mathrm{char}(F) \neq 2$ and $\eta \in E^\times$ satisfies
$\sigma(\eta) = -\eta$. -/
theorem unitaryLie_compl_eta (h2 : (2 : F) ≠ 0) {η : E} (hη0 : η ≠ 0) (hησ : σ η = -η) :
    IsCompl (unitaryLieSubmodule σ H)
      ((unitaryLieSubmodule σ H).map (etaMulLinearMap F η)) := by
  have hmap_eq : (unitaryLieSubmodule σ H).map (etaMulLinearMap F η) =
      LinearMap.ker (LinearMap.id + unitaryBaseChangeDiff σ H) := by
    ext Y
    simp only [Submodule.mem_map, mem_unitaryLieSubmodule_iff, etaMulLinearMap_apply,
      LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, add_eq_zero_iff_eq_neg]
    exact ⟨fun ⟨X, hX, hY⟩ ↦ hY ▸ by rw [unitaryBaseChangeDiff_smul_E, hησ, hX, neg_smul, neg_neg],
      fun hY ↦ ⟨η⁻¹ • Y, by
        rw [unitaryBaseChangeDiff_smul_E, map_inv₀, hησ, inv_neg, neg_smul, ← smul_neg, ← hY],
        smul_inv_smul₀ hη0 Y⟩⟩
  rw [hmap_eq]; constructor
  · rw [Submodule.disjoint_def]; intro X hX1 hX2
    have h1 := (mem_unitaryLieSubmodule_iff σ H).mp hX1
    have h2' : X + unitaryBaseChangeDiff σ H X = 0 := hX2
    rw [h1, ← two_smul F X] at h2'
    exact (smul_eq_zero.mp h2').resolve_left h2
  · rw [codisjoint_iff, eq_top_iff]; intro Z _
    let X := (2 : F)⁻¹ • (Z + unitaryBaseChangeDiff σ H Z)
    let Y := (2 : F)⁻¹ • (Z - unitaryBaseChangeDiff σ H Z)
    have hX : X ∈ unitaryLieSubmodule σ H := by
      rw [mem_unitaryLieSubmodule_iff]
      simp only [X, map_smul, map_add, unitaryBaseChangeDiff_apply_apply σ hσ H hH, add_comm]
    have hY : Y ∈ LinearMap.ker (LinearMap.id + unitaryBaseChangeDiff σ H) := by
      rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply]
      simp only [Y, map_smul, map_sub, unitaryBaseChangeDiff_apply_apply σ hσ H hH]
      rw [← smul_add, show (Z - unitaryBaseChangeDiff σ H Z) +
        (unitaryBaseChangeDiff σ H Z - Z) = 0 by abel, smul_zero]
    rw [show Z = X + Y by
      simp only [X, Y, ← smul_add]
      rw [show (Z + unitaryBaseChangeDiff σ H Z) + (Z - unitaryBaseChangeDiff σ H Z) =
        (2 : F) • Z by rw [two_smul]; abel, inv_smul_smul₀ h2]]
    exact Submodule.add_mem_sup hX hY

/-- The $F$-linear isomorphism $\mathfrak{u}(\sigma, H) \simeq_F \eta \mathfrak{u}(\sigma, H)$
given by scalar multiplication by $\eta \neq 0$. -/
noncomputable def unitaryLieEtaEquiv {η : E} (hη0 : η ≠ 0) :
    unitaryLieSubmodule σ H ≃ₗ[F] ((unitaryLieSubmodule σ H).map (etaMulLinearMap F η)) :=
  LinearEquiv.ofBijective ((etaMulLinearMap F η).submoduleMap (unitaryLieSubmodule σ H))
    ⟨fun _ _ hxy ↦ Subtype.ext (smul_right_injective _ hη0 (congrArg Subtype.val hxy)),
     fun ⟨_, hy⟩ ↦ let ⟨x, hx, h⟩ := Submodule.mem_map.mp hy; ⟨⟨x, hx⟩, Subtype.ext h⟩⟩

@[simp] theorem coe_unitaryLieEtaEquiv_apply {η : E} (hη0 : η ≠ 0) (x : unitaryLieSubmodule σ H) :
    (unitaryLieEtaEquiv σ H hη0 x : Matrix (Fin n) (Fin n) E) = η • x.1 := by rfl

/-- The $\theta_H$-twisted adjoint operator $\mathrm{Ad}(\delta) \circ d\theta_H$ on $M_n(E)$. -/
def twistedAdjointEnd (δ : GL (Fin n) E) :
    Matrix (Fin n) (Fin n) E →ₗ[F] Matrix (Fin n) (Fin n) E :=
  (adjointEnd F δ).comp (unitaryBaseChangeDiff σ H)

@[simp] theorem twistedAdjointEnd_apply (δ : GL (Fin n) E) (X : Matrix (Fin n) (Fin n) E) :
    twistedAdjointEnd σ H δ X = δ.1 * unitaryBaseChangeDiff σ H X * (δ⁻¹ : GL (Fin n) E).1 := by
  rfl

/-- Conjugation equivariance:
$d\theta_H(\mathrm{Ad}(g)(X)) = \mathrm{Ad}(\theta_H(g))(d\theta_H(X))$. -/
theorem unitaryBaseChangeDiff_adjointEnd (g : GL (Fin n) E) (X : Matrix (Fin n) (Fin n) E) :
    unitaryBaseChangeDiff σ H (adjointEnd F g X) =
      adjointEnd F (unitaryBaseChangeInvolution σ hσ H hH g) (unitaryBaseChangeDiff σ H X) := by
  let S := BruhatTits.sigmaTransposeGL σ.toRingHom g
  have hθinv : ((unitaryBaseChangeInvolution σ hσ H hH g)⁻¹ : GL (Fin n) E).1 =
      (H⁻¹ : GL (Fin n) E).1 * S.1 * H.1 := by
    have h1 : (unitaryBaseChangeInvolution σ hσ H hH g)⁻¹ = H⁻¹ * S * H := by
      change (H⁻¹ * S⁻¹ * H)⁻¹ = H⁻¹ * S * H; group
    rw [h1]; rfl
  have hmap : ((g.1 * X * (g⁻¹ : GL (Fin n) E).1).map σ)ᵀ =
      (S⁻¹ : GL (Fin n) E).1 * (X.map σ)ᵀ * S.1 := by
    rw [matrix_map_ae_mul, matrix_map_ae_mul, Matrix.transpose_mul, Matrix.transpose_mul,
      map_transpose_inv_gl σ g, ← coe_sigmaTransposeGL_ae σ g, Matrix.mul_assoc]
  rw [adjointEnd_apply, unitaryBaseChangeDiff_apply, hmap, adjointEnd_apply,
    unitaryBaseChangeDiff_apply, hθinv, unitaryBaseChangeInvolution_apply,
    Matrix.mul_neg, Matrix.neg_mul]
  congr 1
  calc (H⁻¹ : GL (Fin n) E).1 * ((S⁻¹ : GL (Fin n) E).1 * (X.map σ)ᵀ * S.1) * H.1
        = (H⁻¹ : GL (Fin n) E).1 * (S⁻¹ : GL (Fin n) E).1 * (H.1 * (H⁻¹ : GL (Fin n) E).1) *
            (X.map σ)ᵀ * (H.1 * (H⁻¹ : GL (Fin n) E).1) * S.1 * H.1 := by
          rw [gl_mul_inv_val]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = ((H⁻¹ * S⁻¹ * H : GL (Fin n) E).1) * ((H⁻¹ : GL (Fin n) E).1 * (X.map σ)ᵀ * H.1) *
          ((H⁻¹ : GL (Fin n) E).1 * S.1 * H.1) := by simp only [Units.val_mul, Matrix.mul_assoc]

/-- Fundamental square identity: $(\mathrm{Ad}(\delta) \circ d\theta_H)^2 =
\mathrm{Ad}(N_{\theta_H}(\delta))$. -/
theorem twistedAdjointEnd_sq (δ : GL (Fin n) E) :
    (twistedAdjointEnd σ H δ).comp (twistedAdjointEnd σ H δ) =
      adjointEnd F (twistedNorm (unitaryBaseChangeInvolution σ hσ H hH) δ) := by
  ext X i j; simp only [LinearMap.comp_apply, twistedAdjointEnd, twistedNorm]
  rw [unitaryBaseChangeDiff_adjointEnd σ hσ H hH δ (unitaryBaseChangeDiff σ H X),
    unitaryBaseChangeDiff_apply_apply σ hσ H hH X, adjointEnd_mul, LinearMap.comp_apply]

/-- Fundamental anti-commutation identity: for $\sigma(\eta) = -\eta$, the $\theta_H$-twisted
adjoint operator anti-commutes with scalar multiplication by $\eta$. -/
theorem twistedAdjointEnd_smul_eta (δ : GL (Fin n) E) {η : E} (hησ : σ η = -η)
    (X : Matrix (Fin n) (Fin n) E) :
    twistedAdjointEnd σ H δ (η • X) = -(η • twistedAdjointEnd σ H δ X) := by
  simp only [twistedAdjointEnd_apply, unitaryBaseChangeDiff_smul_E, hησ, neg_smul,
    Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- If $\gamma \in U(\sigma, H)$, then $\mathrm{Ad}(\gamma)$ commutes with $d\theta_H$. -/
theorem unitaryBaseChangeDiff_adjointEnd_of_mem_unitaryGroup (γ : GL (Fin n) E)
    (hγ : γ ∈ BruhatTits.unitaryGroup σ.toRingHom H.1) (X : Matrix (Fin n) (Fin n) E) :
    unitaryBaseChangeDiff σ H (adjointEnd F γ X) =
      adjointEnd F γ (unitaryBaseChangeDiff σ H X) := by
  let S := BruhatTits.sigmaTransposeGL σ.toRingHom γ
  have hunit : S.1 * H.1 * γ.1 = H.1 := by
    simpa [S, BruhatTits.coe_sigmaTransposeGL] using (BruhatTits.mem_unitaryGroup_iff).mp hγ
  have hright : S.1 * H.1 = H.1 * (γ⁻¹ : GL (Fin n) E).1 := by
    calc S.1 * H.1 = (S.1 * H.1 * γ.1) * (γ⁻¹ : GL (Fin n) E).1 := by
          rw [Matrix.mul_assoc, gl_mul_inv_val, Matrix.mul_one]
      _ = H.1 * (γ⁻¹ : GL (Fin n) E).1 := by rw [hunit]
  have hleft : (H⁻¹ : GL (Fin n) E).1 * (S⁻¹ : GL (Fin n) E).1 =
      γ.1 * (H⁻¹ : GL (Fin n) E).1 := by
    calc (H⁻¹ : GL (Fin n) E).1 * (S⁻¹ : GL (Fin n) E).1
          = (H⁻¹ : GL (Fin n) E).1 * (S⁻¹ : GL (Fin n) E).1 * (S.1 * H.1 * γ.1) *
              (H⁻¹ : GL (Fin n) E).1 := by
            rw [hunit, Matrix.mul_assoc, gl_mul_inv_val, Matrix.mul_one]
      _ = (H⁻¹ : GL (Fin n) E).1 * ((S⁻¹ : GL (Fin n) E).1 * S.1) * H.1 * γ.1 *
            (H⁻¹ : GL (Fin n) E).1 := by simp only [Matrix.mul_assoc]
      _ = γ.1 * (H⁻¹ : GL (Fin n) E).1 := by
            rw [gl_inv_mul_val, Matrix.mul_one, gl_inv_mul_val, Matrix.one_mul]
  have hmap : ((γ.1 * X * (γ⁻¹ : GL (Fin n) E).1).map σ)ᵀ =
      (S⁻¹ : GL (Fin n) E).1 * (X.map σ)ᵀ * S.1 := by
    rw [matrix_map_ae_mul, matrix_map_ae_mul, Matrix.transpose_mul, Matrix.transpose_mul,
      map_transpose_inv_gl σ γ, ← coe_sigmaTransposeGL_ae σ γ, Matrix.mul_assoc]
  rw [adjointEnd_apply, unitaryBaseChangeDiff_apply, hmap, adjointEnd_apply,
    unitaryBaseChangeDiff_apply, Matrix.mul_neg, Matrix.neg_mul]
  congr 1
  calc (H⁻¹ : GL (Fin n) E).1 * ((S⁻¹ : GL (Fin n) E).1 * (X.map σ)ᵀ * S.1) * H.1
        = ((H⁻¹ : GL (Fin n) E).1 * (S⁻¹ : GL (Fin n) E).1) * (X.map σ)ᵀ * (S.1 * H.1) := by
          simp only [Matrix.mul_assoc]
    _ = (γ.1 * (H⁻¹ : GL (Fin n) E).1) * (X.map σ)ᵀ * (H.1 * (γ⁻¹ : GL (Fin n) E).1) := by
          rw [hleft, hright]
    _ = γ.1 * ((H⁻¹ : GL (Fin n) E).1 * (X.map σ)ᵀ * H.1) * (γ⁻¹ : GL (Fin n) E).1 := by
          simp only [Matrix.mul_assoc]

/-- For $\gamma \in U(\sigma, H)$, $\mathrm{Ad}(\gamma)$ preserves $\mathfrak{u}(\sigma, H)$. -/
theorem adjointEnd_mem_unitaryLieSubmodule (γ : GL (Fin n) E)
    (hγ : γ ∈ BruhatTits.unitaryGroup σ.toRingHom H.1) {X : Matrix (Fin n) (Fin n) E}
    (hX : X ∈ unitaryLieSubmodule σ H) : adjointEnd F γ X ∈ unitaryLieSubmodule σ H := by
  rw [mem_unitaryLieSubmodule_iff] at hX ⊢
  rw [unitaryBaseChangeDiff_adjointEnd_of_mem_unitaryGroup σ H γ hγ X, hX]

/-- Restriction of $1 - \mathrm{Ad}(\gamma)$ to $\mathfrak{u}(\sigma, H)$ for
$\gamma \in U(\sigma, H)$. -/
def oneSubUnitaryAdjointEnd (γ : GL (Fin n) E)
    (hγ : γ ∈ BruhatTits.unitaryGroup σ.toRingHom H.1) :
    unitaryLieSubmodule σ H →ₗ[F] unitaryLieSubmodule σ H :=
  (LinearMap.id - adjointEnd F γ).restrict fun _ hX ↦
    Submodule.sub_mem _ hX (adjointEnd_mem_unitaryLieSubmodule σ H γ hγ hX)

@[simp] theorem coe_oneSubUnitaryAdjointEnd_apply (γ : GL (Fin n) E)
    (hγ : γ ∈ BruhatTits.unitaryGroup σ.toRingHom H.1) (X : unitaryLieSubmodule σ H) :
    (oneSubUnitaryAdjointEnd σ H γ hγ X : Matrix (Fin n) (Fin n) E) =
      X.1 - adjointEnd F γ X.1 := by rfl

/-- The unitary Weyl discriminant $D_{U(\sigma, H)}(\gamma) \in F$, defined as the determinant
of $1 - \mathrm{Ad}(\gamma)$ on
$\mathfrak{u}(\sigma, H) / \ker(1 - \mathrm{Ad}(\gamma)|_{\mathfrak{u}})$ for a finite field
extension $E / F$. -/
noncomputable def unitaryWeylDiscriminant [Module.Finite F E] (γ : GL (Fin n) E)
    (hγ : γ ∈ BruhatTits.unitaryGroup σ.toRingHom H.1) : F :=
  let T := oneSubUnitaryAdjointEnd σ H γ hγ
  have _ : Module.Finite F (Matrix (Fin n) (Fin n) E) := inferInstance
  let b := Module.finBasis F (unitaryLieSubmodule σ H ⧸ LinearMap.ker T)
  (LinearMap.toMatrix b b (Submodule.mapQ (LinearMap.ker T) (LinearMap.ker T) T fun _ hx ↦ by
    change T (T _) = 0; rw [LinearMap.mem_ker.mp hx, map_zero])).det

theorem unitaryWeylDiscriminant_def [Module.Finite F E] (γ : GL (Fin n) E)
    (hγ : γ ∈ BruhatTits.unitaryGroup σ.toRingHom H.1) :
    unitaryWeylDiscriminant σ H γ hγ =
      let T := oneSubUnitaryAdjointEnd σ H γ hγ
      LinearMap.det (Submodule.mapQ (LinearMap.ker T) (LinearMap.ker T) T fun _ hx ↦ by
        change T (T _) = 0; rw [LinearMap.mem_ker.mp hx, map_zero]) :=
  LinearMap.det_toMatrix _ _

/-- $1 - \mathrm{Ad}(\delta) \circ d\theta_H$ preserves
$\ker(1 - \mathrm{Ad}(N_{\theta_H}(\delta)))$. -/
theorem twistedAdjointEnd_maps_ker_oneSubNorm (δ : GL (Fin n) E) :
    LinearMap.ker (LinearMap.id -
        adjointEnd F (twistedNorm (unitaryBaseChangeInvolution σ hσ H hH) δ)) ≤
      Submodule.comap (LinearMap.id - twistedAdjointEnd σ H δ)
        (LinearMap.ker (LinearMap.id -
          adjointEnd F (twistedNorm (unitaryBaseChangeInvolution σ hσ H hH) δ))) := by
  intro X hX
  rw [Submodule.mem_comap, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.sub_apply, LinearMap.id_apply, map_sub]
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hX
  have hsq := twistedAdjointEnd_sq σ hσ H hH δ
  have hA2 : twistedAdjointEnd σ H δ (twistedAdjointEnd σ H δ X) = X := by
    have h1 := LinearMap.congr_fun hsq X; rw [LinearMap.comp_apply] at h1; exact h1.trans hX.symm
  have hA3 : adjointEnd F (twistedNorm (unitaryBaseChangeInvolution σ hσ H hH) δ)
      (twistedAdjointEnd σ H δ X) = twistedAdjointEnd σ H δ X := by
    have h1 := LinearMap.congr_fun hsq (twistedAdjointEnd σ H δ X)
    rw [LinearMap.comp_apply, hA2] at h1; exact h1.symm
  rw [← hX, hA3, sub_self]

/-- The $\theta_H$-twisted Weyl discriminant $D_{G, \theta}(\delta) \in F$, defined as the
determinant of $1 - \mathrm{Ad}(\delta) \circ d\theta_H$ induced on
$M_n(E) / \ker(1 - \mathrm{Ad}(N_{\theta_H}(\delta)))$ for a finite field extension $E / F$. -/
noncomputable def twistedWeylDiscriminant [Module.Finite F E] (δ : GL (Fin n) E) : F :=
  let K := LinearMap.ker
    (LinearMap.id - adjointEnd F (twistedNorm (unitaryBaseChangeInvolution σ hσ H hH) δ))
  have _ : Module.Finite F (Matrix (Fin n) (Fin n) E) := inferInstance
  let b := Module.finBasis F (Matrix (Fin n) (Fin n) E ⧸ K)
  (LinearMap.toMatrix b b (Submodule.mapQ K K (LinearMap.id - twistedAdjointEnd σ H δ)
    (twistedAdjointEnd_maps_ker_oneSubNorm σ hσ H hH δ))).det

theorem twistedWeylDiscriminant_def [Module.Finite F E] (δ : GL (Fin n) E) :
    twistedWeylDiscriminant σ hσ H hH δ =
      let K := LinearMap.ker
        (LinearMap.id - adjointEnd F (twistedNorm (unitaryBaseChangeInvolution σ hσ H hH) δ))
      LinearMap.det (Submodule.mapQ K K (LinearMap.id - twistedAdjointEnd σ H δ)
        (twistedAdjointEnd_maps_ker_oneSubNorm σ hσ H hH δ)) :=
  LinearMap.det_toMatrix _ _

/-- $\theta_H$-twisted conjugation invariance of the $\theta_H$-twisted Weyl discriminant. -/
theorem twistedWeylDiscriminant_twistedConj [Module.Finite F E] (g δ : GL (Fin n) E) :
    twistedWeylDiscriminant σ hσ H hH
        (twistedConj (unitaryBaseChangeInvolution σ hσ H hH) g δ) =
      twistedWeylDiscriminant σ hσ H hH δ := by
  let θ := unitaryBaseChangeInvolution σ hσ H hH
  let δ' := twistedConj θ g δ
  let K := LinearMap.ker (LinearMap.id - adjointEnd F (twistedNorm θ δ))
  let K' := LinearMap.ker (LinearMap.id - adjointEnd F (twistedNorm θ δ'))
  have hconjA : ∀ X, twistedAdjointEnd σ H δ' (adjointEnd F g⁻¹ X) =
      adjointEnd F g⁻¹ (twistedAdjointEnd σ H δ X) := fun X ↦ by
    change (g⁻¹ * δ * θ g).1 * unitaryBaseChangeDiff σ H (adjointEnd F g⁻¹ X) *
        ((g⁻¹ * δ * θ g)⁻¹ : GL (Fin n) E).1 =
      (g⁻¹ : GL (Fin n) E).1 * (δ.1 * unitaryBaseChangeDiff σ H X * (δ⁻¹ : GL (Fin n) E).1) *
        ((g⁻¹)⁻¹ : GL (Fin n) E).1
    rw [unitaryBaseChangeDiff_adjointEnd σ hσ H hH g⁻¹ X, adjointEnd_apply]
    have hθinv : ((θ g⁻¹)⁻¹ : GL (Fin n) E).1 = (θ g).1 := by rw [map_inv, inv_inv]
    have hδ'inv : ((g⁻¹ * δ * θ g)⁻¹ : GL (Fin n) E).1 =
        ((θ g)⁻¹ : GL (Fin n) E).1 * (δ⁻¹ : GL (Fin n) E).1 * g.1 := by
      have : (g⁻¹ * δ * θ g)⁻¹ = (θ g)⁻¹ * δ⁻¹ * g := by group
      rw [this]; rfl
    rw [hθinv, hδ'inv, map_inv, inv_inv]; simp only [Units.val_mul]
    calc ((g⁻¹ : GL (Fin n) E).1 * δ.1 * (θ g).1) *
            (((θ g)⁻¹ : GL (Fin n) E).1 * unitaryBaseChangeDiff σ H X * (θ g).1) *
            (((θ g)⁻¹ : GL (Fin n) E).1 * (δ⁻¹ : GL (Fin n) E).1 * g.1)
          = (g⁻¹ : GL (Fin n) E).1 * δ.1 * ((θ g).1 * ((θ g)⁻¹ : GL (Fin n) E).1) *
              unitaryBaseChangeDiff σ H X * ((θ g).1 * ((θ g)⁻¹ : GL (Fin n) E).1) *
              (δ⁻¹ : GL (Fin n) E).1 * g.1 := by simp only [Matrix.mul_assoc]
      _ = (g⁻¹ : GL (Fin n) E).1 * (δ.1 * unitaryBaseChangeDiff σ H X * (δ⁻¹ : GL (Fin n) E).1) *
            g.1 := by rw [gl_mul_inv_val]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  have hnorm : twistedNorm θ δ' = g⁻¹ * twistedNorm θ δ * g :=
    twistedNorm_twistedConj (unitaryBaseChangeInvolution_involutive σ hσ H hH) g δ
  have hgg : ∀ X, adjointEnd F g (adjointEnd F g⁻¹ X) = X := fun X ↦ by
    rw [← LinearMap.comp_apply, ← adjointEnd_mul, mul_inv_cancel, adjointEnd_one]; rfl
  have hgg' : ∀ X, adjointEnd F g⁻¹ (adjointEnd F g X) = X := fun X ↦ by
    rw [← LinearMap.comp_apply, ← adjointEnd_mul, inv_mul_cancel, adjointEnd_one]; rfl
  have hKmap : K ≤ Submodule.comap (adjointEnd F g⁻¹) K' := fun X hX ↦ by
    rw [Submodule.mem_comap, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
      sub_eq_zero]
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hX
    rw [hnorm, adjointEnd_mul, adjointEnd_mul, LinearMap.comp_apply, LinearMap.comp_apply, hgg,
      ← hX]
  have hK'map : K' ≤ Submodule.comap (adjointEnd F g) K := fun X hX ↦ by
    rw [Submodule.mem_comap, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
      sub_eq_zero]
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hX
    have hnorm' : twistedNorm θ δ = g * twistedNorm θ δ' * g⁻¹ := by rw [hnorm]; group
    rw [hnorm', adjointEnd_mul, adjointEnd_mul, LinearMap.comp_apply, LinearMap.comp_apply,
      hgg', ← hX]
  let e : (Matrix (Fin n) (Fin n) E ⧸ K) ≃ₗ[F] (Matrix (Fin n) (Fin n) E ⧸ K') :=
    LinearEquiv.ofLinearMap (Submodule.mapQ K K' (adjointEnd F g⁻¹) hKmap)
      (Submodule.mapQ K' K (adjointEnd F g) hK'map)
      (by ext X; change Submodule.Quotient.mk _ = Submodule.Quotient.mk X; rw [hgg'])
      (by ext X; change Submodule.Quotient.mk _ = Submodule.Quotient.mk X; rw [hgg])
  have hconj : Submodule.mapQ K' K' (LinearMap.id - twistedAdjointEnd σ H δ')
        (twistedAdjointEnd_maps_ker_oneSubNorm σ hσ H hH δ') =
      e.toLinearMap ∘ₗ Submodule.mapQ K K (LinearMap.id - twistedAdjointEnd σ H δ)
        (twistedAdjointEnd_maps_ker_oneSubNorm σ hσ H hH δ) ∘ₗ e.symm.toLinearMap := by
    ext X
    change Submodule.Quotient.mk (X - twistedAdjointEnd σ H δ' X) =
      Submodule.Quotient.mk (adjointEnd F g⁻¹ (adjointEnd F g X -
        twistedAdjointEnd σ H δ (adjointEnd F g X)))
    congr 1; rw [map_sub, hgg', ← hconjA (adjointEnd F g X), hgg']
  simp only [twistedWeylDiscriminant_def]; rw [hconj, LinearMap.det_conj]

private theorem det_prodMap_self {W : Type*} [AddCommGroup W] [Module F W] [Module.Finite F W]
    (T : Module.End F W) :
    LinearMap.det (T.prodMap T) = (LinearMap.det T) ^ 2 := by
  rw [LinearMap.det_prodMap, sq]

/-- Exact Weyl discriminant square comparison:
$D_{G, \theta}(\delta)^2 = D_{U(\sigma, H)}(N_{\theta_H}(\delta))^2$ in $F$ whenever
$[E : F] < \infty$, $\mathrm{char}(F) \neq 2$, there exists $\eta \in E^\times$ with
$\sigma(\eta) = -\eta$, and $\gamma = N_{\theta_H}(\delta) \in U(\sigma, H)$. -/
theorem twistedWeylDiscriminant_sq_eq_unitaryWeylDiscriminant_sq [Module.Finite F E]
    (h2 : (2 : F) ≠ 0) (hη : ∃ η : E, η ≠ 0 ∧ σ η = -η) (δ : GL (Fin n) E)
    (hγ : twistedNorm (unitaryBaseChangeInvolution σ hσ H hH) δ ∈
      BruhatTits.unitaryGroup σ.toRingHom H.1) :
    (twistedWeylDiscriminant σ hσ H hH δ) ^ 2 =
      (unitaryWeylDiscriminant σ H
        (twistedNorm (unitaryBaseChangeInvolution σ hσ H hH) δ) hγ) ^ 2 := by
  rcases hη with ⟨η, hη0, hησ⟩
  let γ := twistedNorm (unitaryBaseChangeInvolution σ hσ H hH) δ
  let A := twistedAdjointEnd σ H δ
  let K := LinearMap.ker (LinearMap.id - adjointEnd F γ)
  have hsq : A.comp A = adjointEnd F γ := twistedAdjointEnd_sq σ hσ H hH δ
  have hA_K : K ≤ Submodule.comap A K := fun X hX ↦ by
    rw [Submodule.mem_comap, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
      sub_eq_zero]
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hX
    have hA2 : A (A X) = X := by
      have h1 := LinearMap.congr_fun hsq X; rw [LinearMap.comp_apply] at h1; exact h1.trans hX.symm
    have h1 := LinearMap.congr_fun hsq (A X); rw [LinearMap.comp_apply, hA2] at h1; exact h1
  let Tminus : Module.End F (Matrix (Fin n) (Fin n) E ⧸ K) :=
    Submodule.mapQ K K (LinearMap.id - A) (twistedAdjointEnd_maps_ker_oneSubNorm σ hσ H hH δ)
  let Tplus : Module.End F (Matrix (Fin n) (Fin n) E ⧸ K) :=
    Submodule.mapQ K K (LinearMap.id + A) fun _ hX ↦ by
      rw [Submodule.mem_comap]; exact Submodule.add_mem K hX (hA_K hX)
  let Tsq : Module.End F (Matrix (Fin n) (Fin n) E ⧸ K) :=
    Submodule.mapQ K K (LinearMap.id - adjointEnd F γ) fun _ hX ↦ by
      rw [Submodule.mem_comap, LinearMap.mem_ker.mp hX]; exact Submodule.zero_mem K
  have hfactor : Tsq = Tminus ∘ₗ Tplus := by
    ext X
    change Submodule.Quotient.mk (X - adjointEnd F γ X) =
      Submodule.Quotient.mk ((X + A X) - A (X + A X))
    congr 1
    have hA2X : A (A X) = adjointEnd F γ X := by
      have h1 := LinearMap.congr_fun hsq X; rwa [LinearMap.comp_apply] at h1
    rw [map_add, hA2X]; abel
  have hsmul_K : ∀ c : E, K ≤ Submodule.comap (etaMulLinearMap F c) K := fun c X hX ↦ by
    rw [Submodule.mem_comap, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
      etaMulLinearMap_apply, sub_eq_zero]
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hX
    change c • X = adjointEndE γ (c • X); rw [map_smul]; exact congrArg (c • ·) hX
  let eη : (Matrix (Fin n) (Fin n) E ⧸ K) ≃ₗ[F] (Matrix (Fin n) (Fin n) E ⧸ K) :=
    LinearEquiv.ofLinearMap (Submodule.mapQ K K (etaMulLinearMap F η) (hsmul_K η))
      (Submodule.mapQ K K (etaMulLinearMap F η⁻¹) (hsmul_K η⁻¹))
      (by ext X; change Submodule.Quotient.mk (η • (η⁻¹ • X)) = Submodule.Quotient.mk X
          rw [smul_inv_smul₀ hη0])
      (by ext X; change Submodule.Quotient.mk (η⁻¹ • (η • X)) = Submodule.Quotient.mk X
          rw [inv_smul_smul₀ hη0])
  have hTplus_conj : Tplus = eη.toLinearMap ∘ₗ Tminus ∘ₗ eη.symm.toLinearMap := by
    ext X
    change Submodule.Quotient.mk (X + A X) = Submodule.Quotient.mk (η • (η⁻¹ • X - A (η⁻¹ • X)))
    congr 1
    have hηinvσ : σ η⁻¹ = -η⁻¹ := by rw [map_inv₀, hησ, inv_neg]
    rw [twistedAdjointEnd_smul_eta σ H δ hηinvσ X, sub_neg_eq_add, smul_add,
      smul_inv_smul₀ hη0, smul_inv_smul₀ hη0]
  have hdet_lhs : LinearMap.det Tsq = (twistedWeylDiscriminant σ hσ H hH δ) ^ 2 := by
    rw [twistedWeylDiscriminant_def, hfactor, LinearMap.det_comp, hTplus_conj, LinearMap.det_conj,
      sq]
  let Tu := oneSubUnitaryAdjointEnd σ H γ hγ
  let Ku := LinearMap.ker Tu
  let Wu := unitaryLieSubmodule σ H ⧸ Ku
  let T_Wu : Module.End F Wu :=
    Submodule.mapQ Ku Ku Tu fun _ hx ↦ by
      change Tu (Tu _) = 0; rw [LinearMap.mem_ker.mp hx, map_zero]
  have hKu_le_K : Ku ≤ Submodule.comap (unitaryLieSubmodule σ H).subtype K := fun _ hX ↦ by
    rw [Submodule.mem_comap, LinearMap.mem_ker]
    simpa [Tu, coe_oneSubUnitaryAdjointEnd_apply] using
      congrArg Subtype.val (LinearMap.mem_ker.mp hX)
  let in1 := Submodule.mapQ Ku K (unitaryLieSubmodule σ H).subtype hKu_le_K
  let in2 := Submodule.mapQ Ku K ((etaMulLinearMap F η).comp (unitaryLieSubmodule σ H).subtype)
      (fun _ hx ↦ hsmul_K η (hKu_le_K hx))
  let p1 : Matrix (Fin n) (Fin n) E →ₗ[F] unitaryLieSubmodule σ H :=
    { toFun := fun Z ↦ ⟨(2 : F)⁻¹ • (Z + unitaryBaseChangeDiff σ H Z), by
        rw [mem_unitaryLieSubmodule_iff, map_smul, map_add,
          unitaryBaseChangeDiff_apply_apply σ hσ H hH, add_comm]⟩
      map_add' := fun X Y ↦ Subtype.ext (by
        simp only [Submodule.coe_add, map_add, ← smul_add]; congr 1; abel)
      map_smul' := fun a X ↦ Subtype.ext (by
        simp only [SetLike.val_smul, map_smul, RingHom.id_apply, ← smul_add]; rw [smul_comm]) }
  let p2 : Matrix (Fin n) (Fin n) E →ₗ[F] unitaryLieSubmodule σ H :=
    { toFun := fun Z ↦ ⟨(2 : F)⁻¹ • (η⁻¹ • (Z - unitaryBaseChangeDiff σ H Z)), by
        rw [mem_unitaryLieSubmodule_iff, map_smul, unitaryBaseChangeDiff_smul_E,
          show σ η⁻¹ = -η⁻¹ by rw [map_inv₀, hησ, inv_neg], map_sub,
          unitaryBaseChangeDiff_apply_apply σ hσ H hH, neg_smul, ← smul_neg, neg_sub]⟩
      map_add' := fun X Y ↦ Subtype.ext (by
        simp only [Submodule.coe_add, map_add, ← smul_add]; congr 2; abel)
      map_smul' := fun a X ↦ Subtype.ext (by
        simp only [SetLike.val_smul, map_smul, RingHom.id_apply, ← smul_sub, eta_smul_comm_F η⁻¹ a]
        rw [smul_comm]) }
  have hp1_K : K ≤ Submodule.comap p1 Ku := fun Z hZ ↦ by
    rw [Submodule.mem_comap, LinearMap.mem_ker]
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hZ
    apply Subtype.ext
    simp only [Tu, coe_oneSubUnitaryAdjointEnd_apply, Submodule.coe_zero, p1, LinearMap.coe_mk,
      AddHom.coe_mk, map_smul, map_add]
    have hdZ : adjointEnd F γ (unitaryBaseChangeDiff σ H Z) = unitaryBaseChangeDiff σ H Z := by
      rw [← unitaryBaseChangeDiff_adjointEnd_of_mem_unitaryGroup σ H γ hγ Z, ← hZ]
    rw [← hZ, hdZ, sub_self]
  have hp2_K : K ≤ Submodule.comap p2 Ku := fun Z hZ ↦ by
    rw [Submodule.mem_comap, LinearMap.mem_ker]
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hZ
    apply Subtype.ext
    simp only [Tu, coe_oneSubUnitaryAdjointEnd_apply, Submodule.coe_zero, p2, LinearMap.coe_mk,
      AddHom.coe_mk, map_smul]
    have hsub : adjointEnd F γ (η⁻¹ • (Z - unitaryBaseChangeDiff σ H Z)) =
        η⁻¹ • (Z - unitaryBaseChangeDiff σ H Z) := by
      change adjointEndE γ (η⁻¹ • (Z - unitaryBaseChangeDiff σ H Z)) = _
      rw [map_smul, map_sub]
      have hdZ : adjointEndE γ (unitaryBaseChangeDiff σ H Z) = unitaryBaseChangeDiff σ H Z := by
        change adjointEnd F γ (unitaryBaseChangeDiff σ H Z) = _
        rw [← unitaryBaseChangeDiff_adjointEnd_of_mem_unitaryGroup σ H γ hγ Z, ← hZ]
      have hZ' : adjointEndE γ Z = Z := hZ.symm; rw [hZ', hdZ]
    rw [hsub, sub_self]
  let eSplit : (Wu × Wu) ≃ₗ[F] (Matrix (Fin n) (Fin n) E ⧸ K) :=
    LinearEquiv.ofLinearMap (in1.coprod in2)
      ((Submodule.mapQ K Ku p1 hp1_K).prod (Submodule.mapQ K Ku p2 hp2_K))
      (by
        ext Z; change Submodule.Quotient.mk ((p1 Z).1 + η • (p2 Z).1) = Submodule.Quotient.mk Z
        congr 1; simp only [p1, p2, LinearMap.coe_mk, AddHom.coe_mk]
        rw [eta_smul_comm_F η (2 : F)⁻¹, smul_inv_smul₀ hη0, ← smul_add,
          show (Z + unitaryBaseChangeDiff σ H Z) + (Z - unitaryBaseChangeDiff σ H Z) =
            (2 : F) • Z by rw [two_smul]; abel, inv_smul_smul₀ h2])
      (by
        apply LinearMap.ext; rintro ⟨q₁, q₂⟩
        refine Quotient.inductionOn₂ q₁ q₂ fun u v ↦ ?_
        have hu := (mem_unitaryLieSubmodule_iff σ H).mp u.2
        have hv := (mem_unitaryLieSubmodule_iff σ H).mp v.2
        apply Prod.ext
        · change Submodule.Quotient.mk (p1 (u.1 + η • v.1)) = Submodule.Quotient.mk u
          congr 1; apply Subtype.ext
          change (2 : F)⁻¹ • (u.1 + η • v.1 + unitaryBaseChangeDiff σ H (u.1 + η • v.1)) = u.1
          rw [map_add, unitaryBaseChangeDiff_smul_E, hησ, hu, hv, neg_smul,
            show u.1 + η • v.1 + (u.1 + -(η • v.1)) = (2 : F) • u.1 by rw [two_smul]; abel,
            inv_smul_smul₀ h2]
        · change Submodule.Quotient.mk (p2 (u.1 + η • v.1)) = Submodule.Quotient.mk v
          congr 1; apply Subtype.ext
          change (2 : F)⁻¹ • (η⁻¹ • (u.1 + η • v.1 -
            unitaryBaseChangeDiff σ H (u.1 + η • v.1))) = v.1
          rw [map_add, unitaryBaseChangeDiff_smul_E, hησ, hu, hv, neg_smul,
            show u.1 + η • v.1 - (u.1 + -(η • v.1)) = (2 : F) • (η • v.1) by rw [two_smul]; abel,
            eta_smul_comm_F η⁻¹ (2 : F), inv_smul_smul₀ hη0, inv_smul_smul₀ h2])
  have hTsq_conj : Tsq = eSplit.toLinearMap ∘ₗ T_Wu.prodMap T_Wu ∘ₗ eSplit.symm.toLinearMap := by
    apply LinearMap.ext; intro q
    have hstep : ∀ w : Wu × Wu, Tsq (eSplit w) = eSplit ((T_Wu.prodMap T_Wu) w) := by
      rintro ⟨q₁, q₂⟩
      refine Quotient.inductionOn₂ q₁ q₂ fun u v ↦ ?_
      change Submodule.Quotient.mk ((u.1 + η • v.1) - adjointEnd F γ (u.1 + η • v.1)) =
        Submodule.Quotient.mk ((u.1 - adjointEnd F γ u.1) + η • (v.1 - adjointEnd F γ v.1))
      congr 1
      rw [map_add, show adjointEnd F γ (η • v.1) = η • adjointEnd F γ v.1 from
        (adjointEndE γ).map_smul η v.1, smul_sub]; abel
    simpa [LinearEquiv.apply_symm_apply] using hstep (eSplit.symm q)
  have hdet_rhs : LinearMap.det Tsq = (unitaryWeylDiscriminant σ H γ hγ) ^ 2 := by
    rw [unitaryWeylDiscriminant_def, hTsq_conj, LinearMap.det_conj, det_prodMap_self]
  exact hdet_lhs.symm.trans hdet_rhs

include hσ hH in
/-- Base-change comparison: when $E^\sigma = F$, $\mathrm{char}(F) \neq 2$, and
$\sigma(\eta) = -\eta$ for some $\eta \in E^\times$, the unitary Weyl discriminant embeds
into $E$ as the $E$-linear determinant of $1 - \mathrm{Ad}(\gamma)$ on
$M_n(E) / \ker(1 - \mathrm{Ad}(\gamma))$. -/
theorem algebraMap_unitaryWeylDiscriminant [Module.Finite F E] (h2 : (2 : F) ≠ 0)
    (hη : ∃ η : E, η ≠ 0 ∧ σ η = -η)
    (hfixed : ∀ x : E, σ x = x → x ∈ Set.range (algebraMap F E))
    (γ : GL (Fin n) E) (hγ : γ ∈ BruhatTits.unitaryGroup σ.toRingHom H.1) :
    let f : Matrix (Fin n) (Fin n) E →ₗ[E] Matrix (Fin n) (Fin n) E :=
      LinearMap.id - adjointEndE γ
    algebraMap F E (unitaryWeylDiscriminant σ H γ hγ) =
      LinearMap.det
        (Submodule.mapQ (LinearMap.ker f) (LinearMap.ker f) f fun _ hx ↦ by
          change f (f _) = 0; rw [LinearMap.mem_ker.mp hx, map_zero]) := by
  intro f; rcases hη with ⟨η, hη0, hησ⟩
  have h2E : (2 : E) ≠ 0 := fun h ↦
    h2 ((algebraMap F E).injective (by rw [map_ofNat, map_zero, h]))
  have hdecomp : ∀ x : E, ∃ a b : F, x = algebraMap F E a + algebraMap F E b * η := fun x ↦ by
    let x1 : E := (2 : E)⁻¹ * (x + σ x)
    let x2 : E := (2 : E)⁻¹ * (η⁻¹ * (x - σ x))
    rcases hfixed x1 (by simp only [x1, map_mul, map_inv₀, map_ofNat, map_add, hσ x, add_comm])
      with ⟨a, ha⟩
    rcases hfixed x2 (by
      simp only [x2, map_mul, map_inv₀, map_ofNat, map_sub, hησ, hσ x, inv_neg]; ring) with ⟨b, hb⟩
    refine ⟨a, b, ?_⟩; rw [ha, hb]; simp only [x1, x2]
    calc x = (2 : E)⁻¹ * ((2 : E) * x) := by rw [← mul_assoc, inv_mul_cancel₀ h2E, one_mul]
      _ = (2 : E)⁻¹ * ((x + σ x) + (x - σ x)) := by congr 1; ring
      _ = (2 : E)⁻¹ * (x + σ x) + (2 : E)⁻¹ * ((x - σ x) * (η⁻¹ * η)) := by
            rw [inv_mul_cancel₀ hη0, mul_one, mul_add]
      _ = (2 : E)⁻¹ * (x + σ x) + (2 : E)⁻¹ * (η⁻¹ * (x - σ x)) * η := by ring
  let Tu := oneSubUnitaryAdjointEnd σ H γ hγ
  let Ku := LinearMap.ker Tu
  let Wu := unitaryLieSubmodule σ H ⧸ Ku
  let T_Wu : Module.End F Wu :=
    Submodule.mapQ Ku Ku Tu fun _ hx ↦ by
      change Tu (Tu _) = 0; rw [LinearMap.mem_ker.mp hx, map_zero]
  let KE : Submodule E (Matrix (Fin n) (Fin n) E) := LinearMap.ker f
  let VE := Matrix (Fin n) (Fin n) E ⧸ KE
  let T_VE : Module.End E VE :=
    Submodule.mapQ KE KE f fun _ hx ↦ by change f (f _) = 0; rw [LinearMap.mem_ker.mp hx, map_zero]
  have _ : Module.Finite F (Matrix (Fin n) (Fin n) E) := inferInstance
  have _ : Module.Finite F Wu := inferInstance
  let b := Module.finBasis F Wu
  have hKu_le_KE : Ku ≤ Submodule.comap (unitaryLieSubmodule σ H).subtype (KE.restrictScalars F) :=
    fun u hu ↦ by
      change f u.1 = 0
      simpa [f, Tu, coe_oneSubUnitaryAdjointEnd_apply] using
        congrArg Subtype.val (LinearMap.mem_ker.mp hu)
  let ιW : Wu →ₗ[F] VE :=
    Submodule.mapQ Ku (KE.restrictScalars F) (unitaryLieSubmodule σ H).subtype hKu_le_KE
  have hsplit_zero : ∀ w₁ w₂ : Wu, ιW w₁ + η • ιW w₂ = 0 → w₁ = 0 ∧ w₂ = 0 := fun w₁ w₂ hw ↦
    Quotient.inductionOn₂ w₁ w₂ (fun u v huv ↦ by
      have hmem : u.1 + η • v.1 ∈ KE :=
        (Submodule.Quotient.mk_eq_zero KE).mp (huv : Submodule.Quotient.mk (p := KE) _ = 0)
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hmem
      have hγu := adjointEnd_mem_unitaryLieSubmodule σ H γ hγ u.2
      have hγv := adjointEnd_mem_unitaryLieSubmodule σ H γ hγ v.2
      have hdiff : (u.1 - adjointEnd F γ u.1) + η • (v.1 - adjointEnd F γ v.1) = 0 := by
        have h1 : (u.1 + η • v.1) - adjointEnd F γ (u.1 + η • v.1) = 0 := by
          change (u.1 + η • v.1) - adjointEndE γ (u.1 + η • v.1) = 0; rw [← hmem, sub_self]
        rw [map_add, show adjointEnd F γ (η • v.1) = η • adjointEnd F γ v.1 from
          (adjointEndE γ).map_smul η v.1] at h1
        rw [smul_sub, ← h1]; abel
      have hcompl := unitaryLie_compl_eta σ hσ H hH h2 hη0 hησ
      have hu0 : u.1 - adjointEnd F γ u.1 = 0 :=
        Submodule.disjoint_def.mp hcompl.disjoint _ (Submodule.sub_mem _ u.2 hγu)
          ((eq_neg_of_add_eq_zero_left hdiff).symm ▸ Submodule.neg_mem _
            ⟨v.1 - adjointEnd F γ v.1, Submodule.sub_mem _ v.2 hγv, rfl⟩)
      have hv0 : v.1 - adjointEnd F γ v.1 = 0 := by
        rw [hu0, zero_add] at hdiff; exact (smul_eq_zero.mp hdiff).resolve_left hη0
      exact ⟨(Submodule.Quotient.mk_eq_zero Ku).mpr (Subtype.ext hu0),
        (Submodule.Quotient.mk_eq_zero Ku).mpr (Subtype.ext hv0)⟩) hw
  let fE : Fin (Module.finrank F Wu) → VE := fun i ↦ ιW (b i)
  have hli : LinearIndependent E fE := Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
    choose a b' hab using fun j ↦ hdecomp (g j)
    have hsum : ∑ j, g j • fE j = ιW (∑ j, a j • b j) + η • ιW (∑ j, b' j • b j) := by
      rw [map_sum, map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hab j, add_smul, map_smul, map_smul]
      congr 1
      · exact algebraMap_smul E (a j) (ιW (b j))
      · rw [mul_comm, mul_smul]; exact congrArg (η • ·) (algebraMap_smul E (b' j) (ιW (b j)))
    rw [hsum] at hg; have ⟨ha0, hb0⟩ := hsplit_zero _ _ hg
    rw [hab i, (Fintype.linearIndependent_iff.mp b.linearIndependent a ha0) i,
      (Fintype.linearIndependent_iff.mp b.linearIndependent b' hb0) i, map_zero, zero_mul, add_zero]
  have hsp : ⊤ ≤ Submodule.span E (Set.range fE) := fun q _ ↦
    Quotient.inductionOn q fun Z ↦ by
      have hZmem : Z ∈ unitaryLieSubmodule σ H ⊔
          (unitaryLieSubmodule σ H).map (etaMulLinearMap F η) := by
        rw [(unitaryLie_compl_eta σ hσ H hH h2 hη0 hησ).sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hZmem with ⟨u, hu, _, hy, rfl⟩
      rcases Submodule.mem_map.mp hy with ⟨v, hv, rfl⟩
      have hmemW : ∀ w : Wu, ιW w ∈ Submodule.span E (Set.range fE) := fun w ↦ by
        rw [← b.sum_repr w, map_sum]
        refine Submodule.sum_mem _ fun i _ ↦ ?_
        rw [map_smul, ← algebraMap_smul E (b.repr w i) (ιW (b i))]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      change ιW (Submodule.Quotient.mk ⟨u, hu⟩) + η • ιW (Submodule.Quotient.mk ⟨v, hv⟩) ∈ _
      exact Submodule.add_mem _ (hmemW _) (Submodule.smul_mem _ η (hmemW _))
  let bE : Module.Basis (Fin (Module.finrank F Wu)) E VE := Module.Basis.mk hli hsp
  have hbE_apply : ∀ i, bE i = ιW (b i) := fun i ↦ by simp [bE, fE]
  have hmat : LinearMap.toMatrix bE bE T_VE =
    (LinearMap.toMatrix b b T_Wu).map (algebraMap F E) := by
    ext i j
    have hcomm : T_VE (ιW (b j)) = ιW (T_Wu (b j)) := Quotient.inductionOn (b j) fun _ ↦ rfl
    have hrepr : T_VE (bE j) = ∑ k, algebraMap F E ((LinearMap.toMatrix b b T_Wu) k j) • bE k := by
      rw [hbE_apply, hcomm, ← b.sum_repr (T_Wu (b j)), map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, ← algebraMap_smul E, ← hbE_apply, LinearMap.toMatrix_apply]
    rw [LinearMap.toMatrix_apply, hrepr, map_sum, Finset.sum_apply']
    simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Matrix.map_apply]
  rw [unitaryWeylDiscriminant_def]
  change algebraMap F E (LinearMap.det T_Wu) = LinearMap.det T_VE
  rw [← LinearMap.det_toMatrix b, ← LinearMap.det_toMatrix bE, hmat, RingHom.map_det]; rfl

include hσ hH in
/-- Exact product formula for the unitary Weyl discriminant on a regular diagonal unitary matrix
$\gamma = \mathrm{diag}(u_0, \dots, u_{n-1})$ with pairwise distinct entries $u_i$. -/
theorem unitaryWeylDiscriminant_diagonal [Module.Finite F E] (h2 : (2 : F) ≠ 0)
    (hη : ∃ η : E, η ≠ 0 ∧ σ η = -η)
    (hfixed : ∀ x : E, σ x = x → x ∈ Set.range (algebraMap F E))
    (γ : GL (Fin n) E) (hγ : γ ∈ BruhatTits.unitaryGroup σ.toRingHom H.1)
    {u : Fin n → E} (hγdiag : γ.1 = Matrix.diagonal u) (hu : Function.Injective u) :
    algebraMap F E (unitaryWeylDiscriminant σ H γ hγ) =
      ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (1 - u i * (u j)⁻¹) := by
  rw [algebraMap_unitaryWeylDiscriminant σ hσ H hH h2 hη hfixed γ hγ]
  let f : Matrix (Fin n) (Fin n) E →ₗ[E] Matrix (Fin n) (Fin n) E := LinearMap.id - adjointEndE γ
  have hu0 : ∀ i, u i ≠ 0 := fun i hi ↦ by
    have hdet : γ.1.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det γ.1).mp ⟨γ, rfl⟩).ne_zero
    rw [hγdiag, Matrix.det_diagonal] at hdet
    exact hdet (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  have hγinv : (γ⁻¹ : GL (Fin n) E).1 = Matrix.diagonal (fun i ↦ (u i)⁻¹) := by
    have hmul : Matrix.diagonal u * Matrix.diagonal (fun i ↦ (u i)⁻¹) = 1 := by
      rw [Matrix.diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
      · subst hij; simp [mul_inv_cancel₀ (hu0 i)]
      · simp [hij]
    calc (γ⁻¹ : GL (Fin n) E).1
          = (γ⁻¹ : GL (Fin n) E).1 * (γ.1 * Matrix.diagonal (fun i ↦ (u i)⁻¹)) := by
            rw [hγdiag, hmul, Matrix.mul_one]
      _ = ((γ⁻¹ : GL (Fin n) E).1 * γ.1) * Matrix.diagonal (fun i ↦ (u i)⁻¹) :=
            (Matrix.mul_assoc _ _ _).symm
      _ = Matrix.diagonal (fun i ↦ (u i)⁻¹) := by rw [gl_inv_mul_val, Matrix.one_mul]
  have hact_entry : ∀ (X : Matrix (Fin n) (Fin n) E) (i j : Fin n),
      f X i j = (1 - u i * (u j)⁻¹) * X i j := fun X i j ↦ by
    change X i j - (γ.1 * X * (γ⁻¹ : GL (Fin n) E).1) i j = _
    rw [hγdiag, hγinv, Matrix.mul_diagonal, Matrix.diagonal_mul]; ring
  let KE : Submodule E (Matrix (Fin n) (Fin n) E) := LinearMap.ker f
  have hmem_KE : ∀ X, X ∈ KE ↔ ∀ i j : Fin n, i ≠ j → X i j = 0 := fun X ↦ by
    rw [LinearMap.mem_ker]; constructor
    · intro hX i j hij
      have hij0 := congrArg (fun M : Matrix (Fin n) (Fin n) E ↦ M i j) hX
      rw [hact_entry, Matrix.zero_apply] at hij0
      have hfac : 1 - u i * (u j)⁻¹ ≠ 0 := fun h0 ↦ hij (hu (by
        calc u i = u i * (u j)⁻¹ * u j := by rw [mul_assoc, inv_mul_cancel₀ (hu0 j), mul_one]
          _ = u j := by rw [(sub_eq_zero.mp h0).symm, one_mul]))
      exact (mul_eq_zero.mp hij0).resolve_left hfac
    · intro hX; ext i j; rw [hact_entry, Matrix.zero_apply]
      by_cases hij : i = j
      · subst hij; simp [mul_inv_cancel₀ (hu0 i)]
      · rw [hX i j hij, mul_zero]
  let OffDiag := {p : Fin n × Fin n // p.1 ≠ p.2}
  let vOff : OffDiag → Matrix (Fin n) (Fin n) E ⧸ KE :=
    fun p ↦ Submodule.mkQ KE (Matrix.single p.1.1 p.1.2 (1 : E))
  have hsingle_eval : ∀ (c : OffDiag → E) (p : OffDiag),
      (∑ q : OffDiag, c q • Matrix.single q.1.1 q.1.2 (1 : E)) p.1.1 p.1.2 = c p := fun c p ↦ by
    rw [Matrix.sum_apply]
    have hterm : ∀ q : OffDiag,
        (c q • Matrix.single q.1.1 q.1.2 (1 : E)) p.1.1 p.1.2 = if q = p then c q else 0 :=
      fun q ↦ by
        by_cases hqp : q = p
        · subst hqp; simp [Matrix.single]
        · have hne : ¬ (q.1.1 = p.1.1 ∧ q.1.2 = p.1.2) := fun ⟨h1, h2'⟩ ↦
            hqp (Subtype.ext (Prod.ext h1 h2'))
          simp [hqp, Matrix.single, hne]
    simp [hterm]
  have hli : LinearIndependent E vOff := Fintype.linearIndependent_iff.mpr fun c hc p ↦ by
    have hmk : Submodule.mkQ KE (∑ q : OffDiag, c q • Matrix.single q.1.1 q.1.2 (1 : E)) = 0 := by
      rw [map_sum]; simpa only [vOff, map_smul] using hc
    have hmem := (hmem_KE _).mp ((Submodule.Quotient.mk_eq_zero KE).mp hmk) p.1.1 p.1.2 p.2
    rwa [hsingle_eval c p] at hmem
  have hsp : ⊤ ≤ Submodule.span E (Set.range vOff) := fun q _ ↦
    Quotient.inductionOn q fun X ↦ by
      have hdiff : X - ∑ p : OffDiag, X p.1.1 p.1.2 • Matrix.single p.1.1 p.1.2 (1 : E) ∈ KE :=
        (hmem_KE _).mpr fun i j hij ↦ by
          rw [Matrix.sub_apply, hsingle_eval (fun p ↦ X p.1.1 p.1.2) ⟨(i, j), hij⟩, sub_self]
      have hsub0 : Submodule.mkQ KE X = ∑ p : OffDiag, X p.1.1 p.1.2 • vOff p := by
        have h0 : Submodule.mkQ KE
            (X - ∑ p : OffDiag, X p.1.1 p.1.2 • Matrix.single p.1.1 p.1.2 (1 : E)) = 0 :=
          (Submodule.Quotient.mk_eq_zero KE).mpr hdiff
        rw [map_sub, map_sum, sub_eq_zero] at h0; simpa only [vOff, map_smul] using h0
      change Submodule.mkQ KE X ∈ Submodule.span E (Set.range vOff); rw [hsub0]
      exact Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
  let bOff : Module.Basis OffDiag E (Matrix (Fin n) (Fin n) E ⧸ KE) := Module.Basis.mk hli hsp
  let T_VE : Module.End E (Matrix (Fin n) (Fin n) E ⧸ KE) :=
    Submodule.mapQ KE KE f fun _ hx ↦ by change f (f _) = 0; rw [LinearMap.mem_ker.mp hx, map_zero]
  have hdiag : LinearMap.toMatrix bOff bOff T_VE =
      Matrix.diagonal (fun p : OffDiag ↦ 1 - u p.1.1 * (u p.1.2)⁻¹) := by
    ext p q
    have hact : T_VE (bOff q) = (1 - u q.1.1 * (u q.1.2)⁻¹) • bOff q := by
      have hmatq : f (Matrix.single q.1.1 q.1.2 (1 : E)) =
          (1 - u q.1.1 * (u q.1.2)⁻¹) • Matrix.single q.1.1 q.1.2 (1 : E) := by
        ext i j; rw [hact_entry, Matrix.smul_apply, smul_eq_mul]
        by_cases hij : q.1.1 = i ∧ q.1.2 = j
        · rcases hij with ⟨rfl, rfl⟩; rfl
        · simp [Matrix.single, hij]
      rw [show bOff q = Submodule.mkQ KE (Matrix.single q.1.1 q.1.2 (1 : E)) by simp [bOff, vOff]]
      change Submodule.mkQ KE (f (Matrix.single q.1.1 q.1.2 (1 : E))) = _
      rw [hmatq, map_smul]
    rw [LinearMap.toMatrix_apply, hact, map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
      Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Matrix.diagonal_apply]
    by_cases hpq : p = q
    · subst hpq; simp
    · simp [hpq, Ne.symm hpq]
  change LinearMap.det T_VE = _
  rw [← LinearMap.det_toMatrix bOff, hdiag, Matrix.det_diagonal]
  have hprod : (∏ p : OffDiag, (1 - u p.1.1 * (u p.1.2)⁻¹)) =
      ∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 ≠ p.2),
        (1 - u p.1 * (u p.2)⁻¹) :=
    Finset.prod_nbij (fun p : OffDiag ↦ p.1) (fun p _ ↦ by simp [p.2])
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun p hp ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact ⟨⟨p, hp⟩, by simp, rfl⟩) (fun _ _ ↦ rfl)
  rw [hprod]
  let fEmb : ((_ : Fin n) × Fin n) ↪ (Fin n × Fin n) :=
    ⟨fun x ↦ (x.1, x.2), fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by
      simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl⟩
  have hfilter : ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 ≠ p.2)) =
      (Finset.univ.sigma fun i : Fin n ↦ Finset.univ.erase i).map fEmb := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_sigma,
      Finset.mem_erase, fEmb]
    exact ⟨fun h ↦ ⟨⟨i, j⟩, ⟨h.symm, trivial⟩, rfl⟩,
      fun ⟨⟨a, b⟩, ⟨hab, _⟩, h⟩ ↦ by cases h; exact hab.symm⟩
  rw [hfilter, Finset.prod_map, Finset.prod_sigma]; rfl

end Discriminant

section Normalized

variable [Module.Finite F E] (v : AbsoluteValue F ℝ) (σ : E ≃ₐ[F] E) (hσ : Function.Involutive σ)
  (H : GL (Fin n) E) (hH : (H.1.map σ)ᵀ = H.1)

/-- Equality of real absolute values of the $\theta_H$-twisted and unitary Weyl discriminants
for every absolute value $v$ on $F$. -/
theorem abs_twistedWeylDiscriminant_eq
    (h2 : (2 : F) ≠ 0) (hη : ∃ η : E, η ≠ 0 ∧ σ η = -η) (δ : GL (Fin n) E)
    (hγ : twistedNorm (unitaryBaseChangeInvolution σ hσ H hH) δ ∈
      BruhatTits.unitaryGroup σ.toRingHom H.1) :
    v (twistedWeylDiscriminant σ hσ H hH δ) =
      v (unitaryWeylDiscriminant σ H
        (twistedNorm (unitaryBaseChangeInvolution σ hσ H hH) δ) hγ) := by
  have hsq := twistedWeylDiscriminant_sq_eq_unitaryWeylDiscriminant_sq σ hσ H hH h2 hη δ hγ
  exact (sq_eq_sq₀ (v.nonneg _) (v.nonneg _)).mp (by rw [← map_pow, ← map_pow, hsq])

/-- Normalized $\theta_H$-twisted Weyl discriminant factor $|D_{G, \theta}(\delta)|_v^{1/2}$. -/
noncomputable def twistedWeylDiscriminantFactor (δ : GL (Fin n) E) : ℝ :=
  Real.sqrt (v (twistedWeylDiscriminant σ hσ H hH δ))
theorem twistedWeylDiscriminantFactor_def (δ : GL (Fin n) E) :
    twistedWeylDiscriminantFactor v σ hσ H hH δ =
      Real.sqrt (v (twistedWeylDiscriminant σ hσ H hH δ)) := by rfl
theorem twistedWeylDiscriminantFactor_nonneg (δ : GL (Fin n) E) :
    0 ≤ twistedWeylDiscriminantFactor v σ hσ H hH δ := Real.sqrt_nonneg _
theorem twistedWeylDiscriminantFactor_twistedConj (g δ : GL (Fin n) E) :
    twistedWeylDiscriminantFactor v σ hσ H hH
        (twistedConj (unitaryBaseChangeInvolution σ hσ H hH) g δ) =
      twistedWeylDiscriminantFactor v σ hσ H hH δ := by
  simp [twistedWeylDiscriminantFactor, twistedWeylDiscriminant_twistedConj]

/-- Normalized unitary Weyl discriminant factor $|D_{U(\sigma, H)}(\gamma)|_v^{1/2}$. -/
noncomputable def unitaryWeylDiscriminantFactor (γ : GL (Fin n) E)
    (hγ : γ ∈ BruhatTits.unitaryGroup σ.toRingHom H.1) : ℝ :=
  Real.sqrt (v (unitaryWeylDiscriminant σ H γ hγ))
theorem unitaryWeylDiscriminantFactor_def (γ : GL (Fin n) E)
    (hγ : γ ∈ BruhatTits.unitaryGroup σ.toRingHom H.1) :
    unitaryWeylDiscriminantFactor v σ H γ hγ =
      Real.sqrt (v (unitaryWeylDiscriminant σ H γ hγ)) := by rfl
theorem unitaryWeylDiscriminantFactor_nonneg (γ : GL (Fin n) E)
    (hγ : γ ∈ BruhatTits.unitaryGroup σ.toRingHom H.1) :
    0 ≤ unitaryWeylDiscriminantFactor v σ H γ hγ := Real.sqrt_nonneg _

/-- Equality of normalized Weyl discriminant factors for $\delta$ and
$\gamma = N_{\theta_H}(\delta) \in U(\sigma, H)$. -/
theorem twistedWeylDiscriminantFactor_eq_unitaryWeylDiscriminantFactor
    (h2 : (2 : F) ≠ 0) (hη : ∃ η : E, η ≠ 0 ∧ σ η = -η) (δ : GL (Fin n) E)
    (hγ : twistedNorm (unitaryBaseChangeInvolution σ hσ H hH) δ ∈
      BruhatTits.unitaryGroup σ.toRingHom H.1) :
    twistedWeylDiscriminantFactor v σ hσ H hH δ =
      unitaryWeylDiscriminantFactor v σ H
        (twistedNorm (unitaryBaseChangeInvolution σ hσ H hH) δ) hγ := by
  simp only [twistedWeylDiscriminantFactor, unitaryWeylDiscriminantFactor]
  rw [abs_twistedWeylDiscriminant_eq v σ hσ H hH h2 hη δ hγ]

/-- Weyl-normalized $\theta_H$-twisted orbital integral
$|D_{G, \theta}(\delta)|_v^{1/2} TO_\delta(\phi, \mu)$. -/
noncomputable def normalizedTwistedOrbitalIntegral [TopologicalSpace (GL (Fin n) E)]
    (δ : GL (Fin n) E) (φ : GL (Fin n) E → ℂ)
    (μ : @Measure (Quotient (QuotientGroup.rightRel
      (twistedCentralizer (unitaryBaseChangeInvolution σ hσ H hH) δ))) (borel _)) : ℂ :=
  (twistedWeylDiscriminantFactor v σ hσ H hH δ : ℂ) *
    twistedOrbitalIntegral (unitaryBaseChangeInvolution σ hσ H hH) δ φ μ
theorem normalizedTwistedOrbitalIntegral_def [TopologicalSpace (GL (Fin n) E)]
    (δ : GL (Fin n) E) (φ : GL (Fin n) E → ℂ)
    (μ : @Measure (Quotient (QuotientGroup.rightRel
      (twistedCentralizer (unitaryBaseChangeInvolution σ hσ H hH) δ))) (borel _)) :
    normalizedTwistedOrbitalIntegral v σ hσ H hH δ φ μ =
      (twistedWeylDiscriminantFactor v σ hσ H hH δ : ℂ) *
        twistedOrbitalIntegral (unitaryBaseChangeInvolution σ hσ H hH) δ φ μ := by rfl
@[simp] theorem normalizedTwistedOrbitalIntegral_zero [TopologicalSpace (GL (Fin n) E)]
    (δ : GL (Fin n) E)
    (μ : @Measure (Quotient (QuotientGroup.rightRel
      (twistedCentralizer (unitaryBaseChangeInvolution σ hσ H hH) δ))) (borel _)) :
    normalizedTwistedOrbitalIntegral v σ hσ H hH δ 0 μ = 0 := by
  simp [normalizedTwistedOrbitalIntegral]
theorem normalizedTwistedOrbitalIntegral_smul [TopologicalSpace (GL (Fin n) E)]
    (δ : GL (Fin n) E) (c : ℂ) (φ : GL (Fin n) E → ℂ)
    (μ : @Measure (Quotient (QuotientGroup.rightRel
      (twistedCentralizer (unitaryBaseChangeInvolution σ hσ H hH) δ))) (borel _)) :
    normalizedTwistedOrbitalIntegral v σ hσ H hH δ (c • φ) μ =
      c * normalizedTwistedOrbitalIntegral v σ hσ H hH δ φ μ := by
  simp only [normalizedTwistedOrbitalIntegral, twistedOrbitalIntegral_smul]; ring
theorem normalizedTwistedOrbitalIntegral_add [TopologicalSpace (GL (Fin n) E)]
    (δ : GL (Fin n) E) {φ₁ φ₂ : GL (Fin n) E → ℂ}
    {μ : @Measure (Quotient (QuotientGroup.rightRel
      (twistedCentralizer (unitaryBaseChangeInvolution σ hσ H hH) δ))) (borel _)}
    (h₁ : Integrable[borel _]
      (fun q ↦ φ₁ (twistedOrbEval (unitaryBaseChangeInvolution σ hσ H hH) δ q)) μ)
    (h₂ : Integrable[borel _]
      (fun q ↦ φ₂ (twistedOrbEval (unitaryBaseChangeInvolution σ hσ H hH) δ q)) μ) :
    normalizedTwistedOrbitalIntegral v σ hσ H hH δ (φ₁ + φ₂) μ =
      normalizedTwistedOrbitalIntegral v σ hσ H hH δ φ₁ μ +
        normalizedTwistedOrbitalIntegral v σ hσ H hH δ φ₂ μ := by
  simp only [normalizedTwistedOrbitalIntegral, twistedOrbitalIntegral_add _ _ h₁ h₂, mul_add]
theorem normalizedTwistedOrbitalIntegral_eq_unitaryFactor [TopologicalSpace (GL (Fin n) E)]
    (h2 : (2 : F) ≠ 0) (hη : ∃ η : E, η ≠ 0 ∧ σ η = -η) (δ : GL (Fin n) E)
    (hγ : twistedNorm (unitaryBaseChangeInvolution σ hσ H hH) δ ∈
      BruhatTits.unitaryGroup σ.toRingHom H.1) (φ : GL (Fin n) E → ℂ)
    (μ : @Measure (Quotient (QuotientGroup.rightRel
      (twistedCentralizer (unitaryBaseChangeInvolution σ hσ H hH) δ))) (borel _)) :
    normalizedTwistedOrbitalIntegral v σ hσ H hH δ φ μ =
      (unitaryWeylDiscriminantFactor v σ H
        (twistedNorm (unitaryBaseChangeInvolution σ hσ H hH) δ) hγ : ℂ) *
        twistedOrbitalIntegral (unitaryBaseChangeInvolution σ hσ H hH) δ φ μ := by
  simp only [normalizedTwistedOrbitalIntegral]
  rw [twistedWeylDiscriminantFactor_eq_unitaryWeylDiscriminantFactor v σ hσ H hH h2 hη δ hγ]
theorem normalizedTwistedOrbitalIntegral_twistedConj_eq [TopologicalSpace (GL (Fin n) E)]
    [IsTopologicalGroup (GL (Fin n) E)] (h δ : GL (Fin n) E) (φ : GL (Fin n) E → ℂ)
    (μ : @Measure (Quotient (QuotientGroup.rightRel
      (twistedCentralizer (unitaryBaseChangeInvolution σ hσ H hH) δ))) (borel _)) :
    normalizedTwistedOrbitalIntegral v σ hσ H hH
        (twistedConj (unitaryBaseChangeInvolution σ hσ H hH) h δ) φ
        (@Measure.map _ _ (borel _) (borel _)
          (twistedConjQuotEquiv (unitaryBaseChangeInvolution σ hσ H hH) h δ) μ) =
      normalizedTwistedOrbitalIntegral v σ hσ H hH δ φ μ := by
  simp only [normalizedTwistedOrbitalIntegral, twistedWeylDiscriminantFactor_twistedConj,
    twistedOrbitalIntegral_twistedConj_eq]

end Normalized
end UnitaryBaseChange

/-! ### Part 3: Concrete $n = 2$ Non-Vacuity Witnesses over $\mathbb{C} / \mathbb{R}$ -/

section ConcreteWitness

/-- Complex conjugation on $\mathbb{C}$ is involutive. -/
theorem conjAe_involutive : Function.Involutive (Complex.conjAe : ℂ ≃ₐ[ℝ] ℂ) := star_involutive

private theorem conjAe_fixed (x : ℂ) (hx : Complex.conjAe x = x) :
    x ∈ Set.range (algebraMap ℝ ℂ) := by
  refine ⟨x.re, Complex.ext rfl ?_⟩
  have h1 := congrArg Complex.im hx
  change -x.im = x.im at h1
  simp only [Complex.coe_algebraMap, Complex.ofReal_im]
  linarith

/-- Signature $(1, 1)$ Hermitian form $H = \mathrm{diag}(1, -1)$ in $\mathrm{GL}_2(\mathbb{C})$. -/
noncomputable def witnessForm : GL (Fin 2) ℂ :=
  Matrix.GeneralLinearGroup.mk'' (Matrix.diagonal ![(1 : ℂ), -1]) <| by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]; norm_num
theorem witnessForm_val : witnessForm.1 = Matrix.diagonal ![(1 : ℂ), -1] := by rfl
theorem witnessForm_hermitian : (witnessForm.1.map Complex.conjAe)ᵀ = witnessForm.1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [witnessForm_val]

/-- Base-change involution on $\mathrm{GL}_2(\mathbb{C})$ for $H = \mathrm{diag}(1, -1)$. -/
noncomputable abbrev witnessInvolution : MulAut (GL (Fin 2) ℂ) :=
  unitaryBaseChangeInvolution Complex.conjAe conjAe_involutive witnessForm witnessForm_hermitian

/-- Concrete element $\delta = \mathrm{diag}(i, 1) \in \mathrm{GL}_2(\mathbb{C})$. -/
noncomputable def witnessDelta : GL (Fin 2) ℂ :=
  Matrix.GeneralLinearGroup.mk'' (Matrix.diagonal ![Complex.I, (1 : ℂ)]) <| by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]; simp [Complex.I_ne_zero]
theorem witnessDelta_val : witnessDelta.1 = Matrix.diagonal ![Complex.I, (1 : ℂ)] := by rfl

/-- Regular diagonal unitary element $\gamma = \mathrm{diag}(-1, 1) \in U(1, 1)(\mathbb{R})$. -/
noncomputable def witnessGamma : GL (Fin 2) ℂ :=
  Matrix.GeneralLinearGroup.mk'' (Matrix.diagonal ![(-1 : ℂ), 1]) <| by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]; norm_num
theorem witnessGamma_val : witnessGamma.1 = Matrix.diagonal ![(-1 : ℂ), 1] := by rfl

theorem unitaryBaseChangeInvolution_witnessDelta :
    witnessInvolution witnessDelta = witnessDelta := by
  rw [unitaryBaseChangeInvolution_fixed_iff, BruhatTits.mem_unitaryGroup_iff]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [witnessDelta_val, witnessForm_val, Matrix.mul_apply, Fin.sum_univ_two]

theorem twistedNorm_witnessDelta :
    twistedNorm witnessInvolution witnessDelta = witnessGamma := by
  rw [twistedNorm_def, unitaryBaseChangeInvolution_witnessDelta]
  apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;>
    simp [witnessDelta_val, witnessGamma_val, Matrix.mul_apply, Fin.sum_univ_two]

theorem witnessGamma_mem_unitaryGroup :
    witnessGamma ∈ BruhatTits.unitaryGroup Complex.conjAe.toRingHom witnessForm.1 := by
  rw [← twistedNorm_witnessDelta]
  refine twistedNorm_mem_unitaryGroup_of_commute Complex.conjAe conjAe_involutive witnessForm
    witnessForm_hermitian ?_
  rw [unitaryBaseChangeInvolution_witnessDelta]

theorem unitaryWeylDiscriminant_witnessGamma :
    unitaryWeylDiscriminant Complex.conjAe witnessForm witnessGamma
        witnessGamma_mem_unitaryGroup = 4 := by
  have hu : Function.Injective (![(-1 : ℂ), 1] : Fin 2 → ℂ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num at hij
  have hE := unitaryWeylDiscriminant_diagonal Complex.conjAe conjAe_involutive witnessForm
    witnessForm_hermitian (by norm_num) ⟨Complex.I, Complex.I_ne_zero, by simp⟩ conjAe_fixed
    witnessGamma witnessGamma_mem_unitaryGroup witnessGamma_val hu
  have h4 : (∏ i : Fin 2, ∏ j ∈ Finset.univ.erase i,
      (1 - (![(-1 : ℂ), 1] i) * (![(-1 : ℂ), 1] j)⁻¹)) = (4 : ℂ) := by
    rw [Fin.prod_univ_two, show (Finset.univ : Finset (Fin 2)).erase 0 = {1} by decide,
      show (Finset.univ : Finset (Fin 2)).erase 1 = {0} by decide]; norm_num
  rw [h4] at hE; exact (algebraMap ℝ ℂ).injective (by simpa using hE)

theorem abs_twistedWeylDiscriminant_witnessDelta :
    AbsoluteValue.abs (twistedWeylDiscriminant Complex.conjAe conjAe_involutive witnessForm
        witnessForm_hermitian witnessDelta) = 4 := by
  have hγ : twistedNorm witnessInvolution witnessDelta ∈
      BruhatTits.unitaryGroup Complex.conjAe.toRingHom witnessForm.1 := by
    rw [twistedNorm_witnessDelta]; exact witnessGamma_mem_unitaryGroup
  rw [abs_twistedWeylDiscriminant_eq AbsoluteValue.abs Complex.conjAe conjAe_involutive witnessForm
    witnessForm_hermitian (by norm_num) ⟨Complex.I, Complex.I_ne_zero, by simp⟩ witnessDelta hγ]
  have heq : unitaryWeylDiscriminant Complex.conjAe witnessForm
      (twistedNorm witnessInvolution witnessDelta) hγ =
      unitaryWeylDiscriminant Complex.conjAe witnessForm witnessGamma
        witnessGamma_mem_unitaryGroup := by congr 1; exact twistedNorm_witnessDelta
  rw [heq, unitaryWeylDiscriminant_witnessGamma]; norm_num

theorem twistedWeylDiscriminantFactor_witnessDelta :
    twistedWeylDiscriminantFactor AbsoluteValue.abs Complex.conjAe conjAe_involutive witnessForm
        witnessForm_hermitian witnessDelta = 2 := by
  rw [twistedWeylDiscriminantFactor_def, abs_twistedWeylDiscriminant_witnessDelta,
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem normalizedTwistedOrbitalIntegral_witnessDelta_dirac :
    normalizedTwistedOrbitalIntegral AbsoluteValue.abs Complex.conjAe conjAe_involutive witnessForm
        witnessForm_hermitian witnessDelta (fun _ ↦ (1 : ℂ))
        (@Measure.dirac _ (borel _) (Quotient.mk (QuotientGroup.rightRel
          (twistedCentralizer witnessInvolution witnessDelta)) 1)) = 2 := by
  rw [normalizedTwistedOrbitalIntegral_def, twistedWeylDiscriminantFactor_witnessDelta]
  have hcontθ : Continuous witnessInvolution := by
    have hst : Continuous (BruhatTits.sigmaTransposeGL Complex.conjAe.toRingHom (n := 2)) := by
      rw [Units.continuous_iff]; refine ⟨?_, ?_⟩
      · rw [show (Units.val ∘ BruhatTits.sigmaTransposeGL Complex.conjAe.toRingHom (n := 2)) =
            fun x : GL (Fin 2) ℂ ↦ ((x : Matrix (Fin 2) (Fin 2) ℂ).map (starRingEnd ℂ))ᵀ from
          funext fun x ↦ BruhatTits.coe_sigmaTransposeGL _ x]
        exact (Units.continuous_val.matrix_map Complex.continuous_conj).matrix_transpose
      · change Continuous (fun x : GL (Fin 2) ℂ ↦
          ((BruhatTits.sigmaTransposeGL Complex.conjAe.toRingHom x)⁻¹ : GL (Fin 2) ℂ).1)
        rw [show (fun x : GL (Fin 2) ℂ ↦
            ((BruhatTits.sigmaTransposeGL Complex.conjAe.toRingHom x)⁻¹ : GL (Fin 2) ℂ).1) =
            fun x ↦ (((x⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).map (starRingEnd ℂ))ᵀ from
          funext fun x ↦ by rw [← BruhatTits.sigmaTransposeGL_inv, BruhatTits.coe_sigmaTransposeGL]
                            rfl]
        exact ((Units.continuous_val.comp continuous_inv).matrix_map
          Complex.continuous_conj).matrix_transpose
    exact (continuous_const.mul hst.inv).mul continuous_const
  rw [twistedOrbitalIntegral_dirac_of_continuous _ hcontθ _ 1 continuous_const]; norm_num

theorem normalizedTwistedOrbitalIntegral_witnessDelta_ne_zero :
    normalizedTwistedOrbitalIntegral AbsoluteValue.abs Complex.conjAe conjAe_involutive witnessForm
        witnessForm_hermitian witnessDelta (fun _ ↦ (1 : ℂ))
        (@Measure.dirac _ (borel _) (Quotient.mk (QuotientGroup.rightRel
          (twistedCentralizer witnessInvolution witnessDelta)) 1)) ≠ 0 := by
  rw [normalizedTwistedOrbitalIntegral_witnessDelta_dirac]; norm_num

end ConcreteWitness

end PaperLib.UnitaryEndoscopy

end
