module

public import Mathlib.RingTheory.Jacobson.Ring
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveVelu
public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Generator
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

import Mathlib.Algebra.Module.Submodule.Union
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Comap
import TauCeti.Analysis.Complex.Fuchsian.Compactification.FiniteHolomorphicMap
import TauCeti.Analysis.Complex.Fuchsian.Compactification.RiemannHurwitz
import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Signature
import TauCeti.Analysis.Complex.UpperHalfPlane.Rho
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Fuchsian

/-!
# Regular Meromorphic Local Rings, Galois Cover `X1Upper1`, and Hecke Fiber Separation

This module establishes the foundational ring-theoretic and analytic cover results used for the
algebraic-analytic comparison of modular curves and Hecke correspondences:

1. **Regular meromorphic local rings, Nullstellensatz, and fixed-field descent** (`RegAt`,
   `evalRegAt`, `nullstellensatz_eq_zero`, `exists_eq_fractionRing_fixedPoints`,
   `evalRegAt_point_add`, `evalRegAt_point_double`, `evalRegAt_point_nsmul`): the local ring of
   meromorphic functions regular at a point of a connected Riemann surface, specialization of
   elliptic-curve point arithmetic over `RegAt x`, the Nullstellensatz vanishing criterion for
   reduced finite-type $\mathbb{C}$-algebras, and elementary denominator-norm descent for fixed
   points in fraction fields under finite group actions.
2. **The intermediate Galois cover `X1Upper1 L ℓ → X1Upper0 L ℓ`** (`Gamma1Upper1`, `X1Upper1`,
   `projUpper1ToUpper0`, `comapUpper1ToUpper0`, `comapUpper1ToX1`, `upper1DeckAut`,
   `exists_comapUpper1ToUpper0_eq_of_fixed_of_integral`): the deck group
   $(\mathbb{Z}/\ell\mathbb{Z})^\times$ and integral descent from `ℳ(X1Upper1 L ℓ)` to
   `ℳ(X1Upper0 L ℓ)`.
3. **Fiber separation on `X1Upper0 L ℓ`** (`adjoin_heckeComap_eq_top`): proving that the pulled-back
   Tate normal form coordinates under both Hecke degeneracy maps generate `ℳ(X1Upper0 L ℓ)` over
   $\mathbb{C}$.

All results are proved under standard Lean axioms.

## References

* F. Diamond and J. Shurman, *A First Course in Modular Forms*, Springer, 2005, §§1.5, 5.2, 7.7.
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Princeton University Press, 1985.
* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Springer, 2009, Chapter III.
-/

public noncomputable section

open Complex CongruenceSubgroup Filter Function Matrix Matrix.SpecialLinearGroup MulAction OnePoint
  PeriodPair Polynomial Set Subgroup Subgroup.CompactifiedQuotient TauCeti
  TauCeti.AlgebraicGeometry TauCeti.Fuchsian TauCeti.ModularGroup UpperHalfPlane WeierstrassCurve
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveModel
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveHecke
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveVelu
open scoped Manifold MatrixGroups ModularForm Pointwise Topology WithZero
open scoped PaperLib.GaloisRepresentation.ModularNewform.ModularCurveModel
open scoped PaperLib.GaloisRepresentation.ModularNewform.ModularCurveHecke

namespace PaperLib.GaloisRepresentation.ModularNewform.ModularCurveSpan

/-! ### Section 1: Regular Meromorphic Local Rings, Nullstellensatz, and Fixed-Field Descent -/

section RegularLocalRing

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [ConnectedSpace X]

/-- The $\mathbb{C}$-subalgebra of meromorphic functions on $X$ that are regular (finite) at $x$. -/
def RegAt (x : X) : Subalgebra ℂ (RiemannSurface.MeromorphicFunction X) where
  carrier := {f | f x ≠ (∞ : OnePoint ℂ)}
  mul_mem' {f g} hf hg := by
    change (f * g) x ≠ (∞ : OnePoint ℂ)
    rw [RiemannSurface.MeromorphicFunction.mul_apply hf hg]
    exact OnePoint.coe_ne_infty _
  one_mem' := by simp
  add_mem' {f g} hf hg := by
    change (f + g) x ≠ (∞ : OnePoint ℂ)
    rw [RiemannSurface.MeromorphicFunction.add_apply hf hg]
    exact OnePoint.coe_ne_infty _
  zero_mem' := by simp
  algebraMap_mem' c := by simp

@[simp]
theorem mem_RegAt {x : X} {f : RiemannSurface.MeromorphicFunction X} :
    f ∈ RegAt x ↔ f x ≠ (∞ : OnePoint ℂ) := Iff.rfl

/-- Evaluation at $x$ as a $\mathbb{C}$-algebra homomorphism `RegAt x →ₐ[ℂ] ℂ`. -/
def evalRegAt (x : X) : RegAt x →ₐ[ℂ] ℂ where
  toFun f := f.1.finitePart x
  map_one' := by simp [RiemannSurface.MeromorphicFunction.finitePart_one]
  map_mul' f g :=
    RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe
      (RiemannSurface.MeromorphicFunction.mul_apply f.2 g.2)
  map_zero' := by simp [RiemannSurface.MeromorphicFunction.finitePart_zero]
  map_add' f g :=
    RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe
      (RiemannSurface.MeromorphicFunction.add_apply f.2 g.2)
  commutes' c := by simp [RiemannSurface.MeromorphicFunction.finitePart_algebraMap]

theorem evalRegAt_apply (x : X) (f : RegAt x) : evalRegAt x f = f.1.finitePart x := by
  unfold evalRegAt; rfl

theorem coe_evalRegAt (x : X) (f : RegAt x) : (evalRegAt x f : OnePoint ℂ) = f.1 x :=
  RiemannSurface.MeromorphicFunction.coe_finitePart f.2

theorem isUnit_RegAt_iff (x : X) (f : RegAt x) : IsUnit f ↔ evalRegAt x f ≠ 0 := by
  constructor
  · intro hf
    exact (hf.map (evalRegAt x).toRingHom).ne_zero
  · intro hne
    have hinv_ne : f.1⁻¹ x ≠ (∞ : OnePoint ℂ) := by
      rw [RiemannSurface.MeromorphicFunction.inv_apply_of_eq_coe (coe_evalRegAt x f).symm hne]
      exact OnePoint.coe_ne_infty _
    have hf0 : f.1 ≠ 0 := fun h0 ↦ hne (by
      simp [h0, evalRegAt_apply, RiemannSurface.MeromorphicFunction.finitePart_zero])
    exact isUnit_iff_exists_inv.mpr ⟨⟨f.1⁻¹, hinv_ne⟩, Subtype.ext (mul_inv_cancel₀ hf0)⟩

instance instIsLocalRingRegAt (x : X) : IsLocalRing (RegAt x) :=
  IsLocalRing.of_nonunits_add fun {a b} ha hb hab ↦ by
    simp only [mem_nonunits_iff, isUnit_RegAt_iff] at ha hb hab
    push Not at ha hb
    exact hab (by rw [map_add, ha, hb, add_zero])

theorem div_mem_RegAt {x : X} {f g : RiemannSurface.MeromorphicFunction X} (hf : f ∈ RegAt x)
    (hg : g ∈ RegAt x) (hg0 : evalRegAt x ⟨g, hg⟩ ≠ 0) : f / g ∈ RegAt x := by
  obtain ⟨u, hu⟩ := (isUnit_RegAt_iff x ⟨g, hg⟩).mpr hg0
  have _hg_ne : g ≠ 0 := fun h0 ↦ hg0 (by
    simp [h0, evalRegAt_apply, RiemannSurface.MeromorphicFunction.finitePart_zero])
  have hinv : g⁻¹ = ((u⁻¹ : (RegAt x)ˣ) : RegAt x).1 := by
    have hmul : g * ((u⁻¹ : (RegAt x)ˣ) : RegAt x).1 = 1 := by
      have : (⟨g, hg⟩ : RegAt x) * ((u⁻¹ : (RegAt x)ˣ) : RegAt x) = 1 := by
        rw [← hu]; exact Units.mul_inv u
      exact congrArg Subtype.val this
    exact (eq_inv_of_mul_eq_one_right hmul).symm
  rw [div_eq_mul_inv, hinv]
  exact (RegAt x).mul_mem hf ((u⁻¹ : (RegAt x)ˣ) : RegAt x).2

theorem evalRegAt_div {x : X} {f g : RiemannSurface.MeromorphicFunction X} (hf : f ∈ RegAt x)
    (hg : g ∈ RegAt x) (hg0 : evalRegAt x ⟨g, hg⟩ ≠ 0) :
    evalRegAt x ⟨f / g, div_mem_RegAt hf hg hg0⟩ =
      evalRegAt x ⟨f, hf⟩ / evalRegAt x ⟨g, hg⟩ := by
  have hg_ne : g ≠ 0 := fun h0 ↦ hg0 (by
    simp [h0, evalRegAt_apply, RiemannSurface.MeromorphicFunction.finitePart_zero])
  have hmul : (⟨f / g, div_mem_RegAt hf hg hg0⟩ : RegAt x) * ⟨g, hg⟩ = ⟨f, hf⟩ :=
    Subtype.ext (div_mul_cancel₀ f hg_ne)
  have hev := congrArg (evalRegAt x) hmul
  rw [map_mul] at hev
  exact (eq_div_iff hg0).mpr hev

/-- If $f \in \mathcal{M}(X)$ satisfies a monic polynomial with coefficients regular at $x$,
then $f$ is regular at $x$. -/
theorem ne_infty_of_monic_eval_zero {x : X} {f : RiemannSurface.MeromorphicFunction X}
    {p : Polynomial (RiemannSurface.MeromorphicFunction X)} (hp : p.Monic)
    (hcoeff : ∀ i, p.coeff i x ≠ (∞ : OnePoint ℂ)) (heval : p.eval f = 0) :
    f x ≠ (∞ : OnePoint ℂ) := by
  intro hinf
  have hf0 : f ≠ 0 := fun h0 ↦ OnePoint.coe_ne_infty (0 : ℂ) (by simp [h0] at hinf)
  have hinv0 : f⁻¹ x = ((0 : ℂ) : OnePoint ℂ) :=
    RiemannSurface.MeromorphicFunction.inv_apply_of_eq_infty hinf
  have hinv_mem : f⁻¹ ∈ RegAt x := by rw [mem_RegAt, hinv0]; exact OnePoint.coe_ne_infty _
  set d := p.natDegree
  have hsum : ∑ i ∈ Finset.range (d + 1), p.coeff i * f ^ i = 0 := by
    simpa [Polynomial.eval_eq_sum_range] using heval
  have hdiv : ∑ i ∈ Finset.range (d + 1), p.coeff i * (f⁻¹) ^ (d - i) = 0 := by
    have hmul : (f⁻¹) ^ d * ∑ i ∈ Finset.range (d + 1), p.coeff i * f ^ i = 0 := by
      rw [hsum, mul_zero]
    rw [Finset.mul_sum] at hmul
    convert hmul using 2 with i hi
    have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpow : (f⁻¹) ^ d * f ^ i = (f⁻¹) ^ (d - i) := by
      calc (f⁻¹) ^ d * f ^ i = (f⁻¹) ^ (d - i + i) * f ^ i := by rw [Nat.sub_add_cancel hi_le]
        _ = (f⁻¹) ^ (d - i) * ((f⁻¹) ^ i * f ^ i) := by rw [pow_add, mul_assoc]
        _ = (f⁻¹) ^ (d - i) := by rw [← mul_pow, inv_mul_cancel₀ hf0, one_pow, mul_one]
    rw [← hpow]; ring
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, hp.coeff_natDegree] at hdiv
  let s : RegAt x := ∑ i ∈ Finset.range d, ⟨p.coeff i, hcoeff i⟩ * ⟨f⁻¹, hinv_mem⟩ ^ (d - i)
  have hs_val : s.1 + 1 = 0 := by
    change (RegAt x).val s + 1 = 0
    simp only [s, map_sum, map_mul, map_pow]
    exact hdiv
  have hs_ev : evalRegAt x s = 0 := by
    simp only [s, map_sum, map_mul, map_pow, evalRegAt_apply,
      RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe hinv0]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hpos : 0 < d - i := Nat.sub_pos_of_lt (Finset.mem_range.mp hi)
    rw [zero_pow hpos.ne', mul_zero]
  have h10 : evalRegAt x (s + 1) = 0 := by
    have : s + 1 = 0 := Subtype.ext hs_val
    rw [this, map_zero]
  rw [map_add, hs_ev, map_one, zero_add] at h10
  exact one_ne_zero h10

/-! #### Specialization of Elliptic-Curve Point Operations over `RegAt x` -/

/-- A pair `(P, Pc)` of generic and specialized affine points lifts to a point over `RegAt x`. -/
abbrev HasRegAtSpec {x : X} (Wreg : WeierstrassCurve (RegAt x))
    (P : (Wreg.map (RegAt x).val.toRingHom).toAffine.Point)
    (Pc : (Wreg.map (evalRegAt x).toRingHom).toAffine.Point) : Prop :=
  ∃ (x₃ y₃ : RiemannSurface.MeromorphicFunction X) (hx₃ : x₃ ∈ RegAt x) (hy₃ : y₃ ∈ RegAt x)
    (h₃ : (Wreg.map (RegAt x).val.toRingHom).toAffine.Nonsingular x₃ y₃)
    (h₃c : (Wreg.map (evalRegAt x).toRingHom).toAffine.Nonsingular
      (evalRegAt x ⟨x₃, hx₃⟩) (evalRegAt x ⟨y₃, hy₃⟩)),
    P = Affine.Point.some x₃ y₃ h₃ ∧
    Pc = Affine.Point.some (evalRegAt x ⟨x₃, hx₃⟩) (evalRegAt x ⟨y₃, hy₃⟩) h₃c

/-- Negation on a Weierstrass curve over `RegAt x` specializes cleanly under `evalRegAt x`. -/
theorem evalRegAt_point_neg {x : X} (Wreg : WeierstrassCurve (RegAt x))
    {x₁ y₁ : RiemannSurface.MeromorphicFunction X} (hx₁ : x₁ ∈ RegAt x) (hy₁ : y₁ ∈ RegAt x)
    (h₁ : (Wreg.map (RegAt x).val.toRingHom).toAffine.Nonsingular x₁ y₁)
    (h₁c : (Wreg.map (evalRegAt x).toRingHom).toAffine.Nonsingular
      (evalRegAt x ⟨x₁, hx₁⟩) (evalRegAt x ⟨y₁, hy₁⟩)) :
    HasRegAtSpec Wreg (-(Affine.Point.some x₁ y₁ h₁))
      (-(Affine.Point.some (evalRegAt x ⟨x₁, hx₁⟩) (evalRegAt x ⟨y₁, hy₁⟩) h₁c)) := by
  let W := Wreg.map (RegAt x).val.toRingHom
  let Wc := Wreg.map (evalRegAt x).toRingHom
  let ny : RegAt x := -⟨y₁, hy₁⟩ - Wreg.a₁ * ⟨x₁, hx₁⟩ - Wreg.a₃
  have hny_val : ny.1 = W.toAffine.negY x₁ y₁ := by
    simp [ny, W, WeierstrassCurve.Affine.negY]
  have hny_ev : evalRegAt x ny =
      Wc.toAffine.negY (evalRegAt x ⟨x₁, hx₁⟩) (evalRegAt x ⟨y₁, hy₁⟩) := by
    simp [ny, Wc, WeierstrassCurve.Affine.negY]
  refine ⟨x₁, ny.1, hx₁, ny.2, hny_val ▸ (W.toAffine.nonsingular_neg x₁ y₁).mpr h₁,
    hny_ev ▸ (Wc.toAffine.nonsingular_neg _ _).mpr h₁c, ?_, ?_⟩
  · rw [Affine.Point.neg_some, Affine.Point.some.injEq]; exact ⟨rfl, hny_val.symm⟩
  · rw [Affine.Point.neg_some, Affine.Point.some.injEq]; exact ⟨rfl, hny_ev.symm⟩

/-- Addition of two affine points with distinct specialized $x$-coordinates specializes cleanly
under `evalRegAt x`. -/
theorem evalRegAt_point_add_of_x_ne {x : X} [DecidableEq (RiemannSurface.MeromorphicFunction X)]
    (Wreg : WeierstrassCurve (RegAt x))
    {x₁ y₁ x₂ y₂ : RiemannSurface.MeromorphicFunction X}
    (hx₁ : x₁ ∈ RegAt x) (hy₁ : y₁ ∈ RegAt x) (hx₂ : x₂ ∈ RegAt x) (hy₂ : y₂ ∈ RegAt x)
    (h₁ : (Wreg.map (RegAt x).val.toRingHom).toAffine.Nonsingular x₁ y₁)
    (h₂ : (Wreg.map (RegAt x).val.toRingHom).toAffine.Nonsingular x₂ y₂)
    (h₁c : (Wreg.map (evalRegAt x).toRingHom).toAffine.Nonsingular
      (evalRegAt x ⟨x₁, hx₁⟩) (evalRegAt x ⟨y₁, hy₁⟩))
    (h₂c : (Wreg.map (evalRegAt x).toRingHom).toAffine.Nonsingular
      (evalRegAt x ⟨x₂, hx₂⟩) (evalRegAt x ⟨y₂, hy₂⟩))
    (hxne : evalRegAt x ⟨x₁, hx₁⟩ ≠ evalRegAt x ⟨x₂, hx₂⟩) :
    HasRegAtSpec Wreg (Affine.Point.some x₁ y₁ h₁ + Affine.Point.some x₂ y₂ h₂)
      (Affine.Point.some (evalRegAt x ⟨x₁, hx₁⟩) (evalRegAt x ⟨y₁, hy₁⟩) h₁c +
        Affine.Point.some (evalRegAt x ⟨x₂, hx₂⟩) (evalRegAt x ⟨y₂, hy₂⟩) h₂c) := by
  let W := Wreg.map (RegAt x).val.toRingHom
  let Wc := Wreg.map (evalRegAt x).toRingHom
  have hxne_f : x₁ ≠ x₂ := fun h ↦ hxne (congrArg (evalRegAt x) (Subtype.ext h))
  have hden_ev : evalRegAt x ⟨x₁ - x₂, (RegAt x).sub_mem hx₁ hx₂⟩ ≠ 0 := by
    change evalRegAt x (⟨x₁, hx₁⟩ - ⟨x₂, hx₂⟩) ≠ 0
    rw [map_sub]; exact sub_ne_zero.mpr hxne
  have hsl_mem : W.toAffine.slope x₁ x₂ y₁ y₂ ∈ RegAt x := by
    rw [W.toAffine.slope_of_X_ne hxne_f]
    exact div_mem_RegAt ((RegAt x).sub_mem hy₁ hy₂) ((RegAt x).sub_mem hx₁ hx₂) hden_ev
  let slReg : RegAt x := ⟨W.toAffine.slope x₁ x₂ y₁ y₂, hsl_mem⟩
  have hsl_ev : evalRegAt x slReg =
      Wc.toAffine.slope (evalRegAt x ⟨x₁, hx₁⟩) (evalRegAt x ⟨x₂, hx₂⟩)
        (evalRegAt x ⟨y₁, hy₁⟩) (evalRegAt x ⟨y₂, hy₂⟩) := by
    rw [Wc.toAffine.slope_of_X_ne hxne]
    have h1 : slReg = ⟨(y₁ - y₂) / (x₁ - x₂),
        div_mem_RegAt ((RegAt x).sub_mem hy₁ hy₂) ((RegAt x).sub_mem hx₁ hx₂) hden_ev⟩ :=
      Subtype.ext (W.toAffine.slope_of_X_ne hxne_f)
    rw [h1, evalRegAt_div ((RegAt x).sub_mem hy₁ hy₂) ((RegAt x).sub_mem hx₁ hx₂) hden_ev]
    have hnum : (⟨y₁ - y₂, (RegAt x).sub_mem hy₁ hy₂⟩ : RegAt x) = ⟨y₁, hy₁⟩ - ⟨y₂, hy₂⟩ := rfl
    have hden : (⟨x₁ - x₂, (RegAt x).sub_mem hx₁ hx₂⟩ : RegAt x) = ⟨x₁, hx₁⟩ - ⟨x₂, hx₂⟩ := rfl
    rw [hnum, hden, map_sub, map_sub]
  let x₃Reg : RegAt x := slReg ^ 2 + Wreg.a₁ * slReg - Wreg.a₂ - ⟨x₁, hx₁⟩ - ⟨x₂, hx₂⟩
  let ny₃Reg : RegAt x := slReg * (x₃Reg - ⟨x₁, hx₁⟩) + ⟨y₁, hy₁⟩
  let y₃Reg : RegAt x := -ny₃Reg - Wreg.a₁ * x₃Reg - Wreg.a₃
  have hx₃_val : x₃Reg.1 = W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂) := by
    simp [x₃Reg, slReg, W, WeierstrassCurve.Affine.addX]
  have hy₃_val : y₃Reg.1 = W.toAffine.addY x₁ x₂ y₁ (W.toAffine.slope x₁ x₂ y₁ y₂) := by
    simp [y₃Reg, ny₃Reg, x₃Reg, slReg, W, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.negAddY]
  have hx₃_ev : evalRegAt x x₃Reg =
      Wc.toAffine.addX (evalRegAt x ⟨x₁, hx₁⟩) (evalRegAt x ⟨x₂, hx₂⟩)
        (Wc.toAffine.slope (evalRegAt x ⟨x₁, hx₁⟩) (evalRegAt x ⟨x₂, hx₂⟩)
          (evalRegAt x ⟨y₁, hy₁⟩) (evalRegAt x ⟨y₂, hy₂⟩)) := by
    simp [x₃Reg, hsl_ev, Wc, WeierstrassCurve.Affine.addX]
  have hy₃_ev : evalRegAt x y₃Reg =
      Wc.toAffine.addY (evalRegAt x ⟨x₁, hx₁⟩) (evalRegAt x ⟨x₂, hx₂⟩) (evalRegAt x ⟨y₁, hy₁⟩)
        (Wc.toAffine.slope (evalRegAt x ⟨x₁, hx₁⟩) (evalRegAt x ⟨x₂, hx₂⟩)
          (evalRegAt x ⟨y₁, hy₁⟩) (evalRegAt x ⟨y₂, hy₂⟩)) := by
    simp [y₃Reg, ny₃Reg, x₃Reg, hsl_ev, Wc, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.negAddY]
  have hadd := Affine.Point.add_of_X_ne (h₁ := h₁) (h₂ := h₂) hxne_f
  have hadd_c := Affine.Point.add_of_X_ne (h₁ := h₁c) (h₂ := h₂c) hxne
  refine ⟨x₃Reg.1, y₃Reg.1, x₃Reg.2, y₃Reg.2,
    hx₃_val ▸ hy₃_val ▸ W.toAffine.nonsingular_add h₁ h₂ (fun h ↦ hxne_f h.1),
    hx₃_ev ▸ hy₃_ev ▸ Wc.toAffine.nonsingular_add h₁c h₂c (fun h ↦ hxne h.1), ?_, ?_⟩
  · rw [hadd, Affine.Point.some.injEq]; exact ⟨hx₃_val.symm, hy₃_val.symm⟩
  · rw [hadd_c, Affine.Point.some.injEq]; exact ⟨hx₃_ev.symm, hy₃_ev.symm⟩

/-- Doubling an affine point whose specialization is not $2$-torsion specializes cleanly under
`evalRegAt x`. -/
theorem evalRegAt_point_double {x : X} [DecidableEq (RiemannSurface.MeromorphicFunction X)]
    (Wreg : WeierstrassCurve (RegAt x))
    {x₁ y₁ : RiemannSurface.MeromorphicFunction X} (hx₁ : x₁ ∈ RegAt x) (hy₁ : y₁ ∈ RegAt x)
    (h₁ : (Wreg.map (RegAt x).val.toRingHom).toAffine.Nonsingular x₁ y₁)
    (h₁c : (Wreg.map (evalRegAt x).toRingHom).toAffine.Nonsingular
      (evalRegAt x ⟨x₁, hx₁⟩) (evalRegAt x ⟨y₁, hy₁⟩))
    (h2c : evalRegAt x ⟨y₁, hy₁⟩ ≠
      (Wreg.map (evalRegAt x).toRingHom).toAffine.negY
        (evalRegAt x ⟨x₁, hx₁⟩) (evalRegAt x ⟨y₁, hy₁⟩)) :
    HasRegAtSpec Wreg (Affine.Point.some x₁ y₁ h₁ + Affine.Point.some x₁ y₁ h₁)
      (Affine.Point.some (evalRegAt x ⟨x₁, hx₁⟩) (evalRegAt x ⟨y₁, hy₁⟩) h₁c +
        Affine.Point.some (evalRegAt x ⟨x₁, hx₁⟩) (evalRegAt x ⟨y₁, hy₁⟩) h₁c) := by
  let W := Wreg.map (RegAt x).val.toRingHom
  let Wc := Wreg.map (evalRegAt x).toRingHom
  let numReg : RegAt x :=
    3 * ⟨x₁, hx₁⟩ ^ 2 + 2 * Wreg.a₂ * ⟨x₁, hx₁⟩ + Wreg.a₄ - Wreg.a₁ * ⟨y₁, hy₁⟩
  let denReg : RegAt x := ⟨y₁, hy₁⟩ - (-⟨y₁, hy₁⟩ - Wreg.a₁ * ⟨x₁, hx₁⟩ - Wreg.a₃)
  have hden_ev : evalRegAt x denReg ≠ 0 := by
    have : evalRegAt x denReg =
        evalRegAt x ⟨y₁, hy₁⟩ -
          Wc.toAffine.negY (evalRegAt x ⟨x₁, hx₁⟩) (evalRegAt x ⟨y₁, hy₁⟩) := by
      simp [denReg, Wc, WeierstrassCurve.Affine.negY]
    rw [this]; exact sub_ne_zero.mpr h2c
  have hy_ne : y₁ ≠ W.toAffine.negY x₁ y₁ := fun heq ↦ by
    have h0 : denReg = 0 := Subtype.ext (by
      have hval : denReg.1 = y₁ - (-y₁ - Wreg.a₁.1 * x₁ - Wreg.a₃.1) := rfl
      have hneg : W.toAffine.negY x₁ y₁ = -y₁ - Wreg.a₁.1 * x₁ - Wreg.a₃.1 := by
        simp [W, WeierstrassCurve.Affine.negY]
      rw [hval, ← hneg]
      exact sub_eq_zero.mpr heq)
    exact hden_ev (by rw [h0, map_zero])
  have hsl_eq : W.toAffine.slope x₁ x₁ y₁ y₁ = numReg.1 / denReg.1 := by
    rw [W.toAffine.slope_of_Y_ne rfl hy_ne]
    have hnum : numReg.1 =
        3 * x₁ ^ 2 + 2 * Wreg.a₂.1 * x₁ + Wreg.a₄.1 - Wreg.a₁.1 * y₁ := rfl
    have hden : denReg.1 = y₁ - (-y₁ - Wreg.a₁.1 * x₁ - Wreg.a₃.1) := rfl
    simp [hnum, hden, W, WeierstrassCurve.Affine.negY]
  have hsl_mem : W.toAffine.slope x₁ x₁ y₁ y₁ ∈ RegAt x :=
    hsl_eq ▸ div_mem_RegAt numReg.2 denReg.2 hden_ev
  let slReg : RegAt x := ⟨W.toAffine.slope x₁ x₁ y₁ y₁, hsl_mem⟩
  have hsl_ev : evalRegAt x slReg =
      Wc.toAffine.slope (evalRegAt x ⟨x₁, hx₁⟩) (evalRegAt x ⟨x₁, hx₁⟩)
        (evalRegAt x ⟨y₁, hy₁⟩) (evalRegAt x ⟨y₁, hy₁⟩) := by
    rw [Wc.toAffine.slope_of_Y_ne rfl h2c]
    have h1 : slReg = ⟨numReg.1 / denReg.1, div_mem_RegAt numReg.2 denReg.2 hden_ev⟩ :=
      Subtype.ext hsl_eq
    rw [h1, evalRegAt_div numReg.2 denReg.2 hden_ev]
    change evalRegAt x numReg / evalRegAt x denReg = _
    simp only [numReg, denReg, map_sub, map_add, map_mul, map_neg, map_pow, map_ofNat, Wc,
      WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
      WeierstrassCurve.map_a₄, WeierstrassCurve.Affine.negY, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
  let x₃Reg : RegAt x := slReg ^ 2 + Wreg.a₁ * slReg - Wreg.a₂ - ⟨x₁, hx₁⟩ - ⟨x₁, hx₁⟩
  let ny₃Reg : RegAt x := slReg * (x₃Reg - ⟨x₁, hx₁⟩) + ⟨y₁, hy₁⟩
  let y₃Reg : RegAt x := -ny₃Reg - Wreg.a₁ * x₃Reg - Wreg.a₃
  have hx₃_val : x₃Reg.1 = W.toAffine.addX x₁ x₁ (W.toAffine.slope x₁ x₁ y₁ y₁) := by
    simp [x₃Reg, slReg, W, WeierstrassCurve.Affine.addX]
  have hy₃_val : y₃Reg.1 = W.toAffine.addY x₁ x₁ y₁ (W.toAffine.slope x₁ x₁ y₁ y₁) := by
    simp [y₃Reg, ny₃Reg, x₃Reg, slReg, W, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.negAddY]
  have hx₃_ev : evalRegAt x x₃Reg =
      Wc.toAffine.addX (evalRegAt x ⟨x₁, hx₁⟩) (evalRegAt x ⟨x₁, hx₁⟩)
        (Wc.toAffine.slope (evalRegAt x ⟨x₁, hx₁⟩) (evalRegAt x ⟨x₁, hx₁⟩)
          (evalRegAt x ⟨y₁, hy₁⟩) (evalRegAt x ⟨y₁, hy₁⟩)) := by
    simp [x₃Reg, hsl_ev, Wc, WeierstrassCurve.Affine.addX]
  have hy₃_ev : evalRegAt x y₃Reg =
      Wc.toAffine.addY (evalRegAt x ⟨x₁, hx₁⟩) (evalRegAt x ⟨x₁, hx₁⟩) (evalRegAt x ⟨y₁, hy₁⟩)
        (Wc.toAffine.slope (evalRegAt x ⟨x₁, hx₁⟩) (evalRegAt x ⟨x₁, hx₁⟩)
          (evalRegAt x ⟨y₁, hy₁⟩) (evalRegAt x ⟨y₁, hy₁⟩)) := by
    simp [y₃Reg, ny₃Reg, x₃Reg, hsl_ev, Wc, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.negAddY]
  have hadd := Affine.Point.add_self_of_Y_ne (h₁ := h₁) hy_ne
  have hadd_c := Affine.Point.add_self_of_Y_ne (h₁ := h₁c) h2c
  refine ⟨x₃Reg.1, y₃Reg.1, x₃Reg.2, y₃Reg.2,
    hx₃_val ▸ hy₃_val ▸ W.toAffine.nonsingular_add h₁ h₁ (fun h ↦ hy_ne h.2),
    hx₃_ev ▸ hy₃_ev ▸ Wc.toAffine.nonsingular_add h₁c h₁c (fun h ↦ h2c h.2), ?_, ?_⟩
  · rw [hadd, Affine.Point.some.injEq]; exact ⟨hx₃_val.symm, hy₃_val.symm⟩
  · rw [hadd_c, Affine.Point.some.injEq]; exact ⟨hx₃_ev.symm, hy₃_ev.symm⟩

/-- Multiples $m \cdot P$ ($1 \le m < N$) of a point $P$ whose specialization has exact order $N$
stay regular in `RegAt x` and specialize to $m \cdot P_c$. -/
theorem evalRegAt_point_nsmul {x : X} [DecidableEq (RiemannSurface.MeromorphicFunction X)]
    (Wreg : WeierstrassCurve (RegAt x))
    {x₁ y₁ : RiemannSurface.MeromorphicFunction X} (hx₁ : x₁ ∈ RegAt x) (hy₁ : y₁ ∈ RegAt x)
    (h₁ : (Wreg.map (RegAt x).val.toRingHom).toAffine.Nonsingular x₁ y₁)
    (h₁c : (Wreg.map (evalRegAt x).toRingHom).toAffine.Nonsingular
      (evalRegAt x ⟨x₁, hx₁⟩) (evalRegAt x ⟨y₁, hy₁⟩))
    {N : ℕ} (hord : addOrderOf
      (Affine.Point.some (evalRegAt x ⟨x₁, hx₁⟩) (evalRegAt x ⟨y₁, hy₁⟩) h₁c) = N)
    {m : ℕ} (hm0 : 0 < m) (hmN : m < N) :
    let W := Wreg.map (RegAt x).val.toRingHom
    let Wc := Wreg.map (evalRegAt x).toRingHom
    ∃ (xm ym : RiemannSurface.MeromorphicFunction X) (hxm : xm ∈ RegAt x) (hym : ym ∈ RegAt x)
      (hm : W.toAffine.Nonsingular xm ym)
      (hmc : Wc.toAffine.Nonsingular (evalRegAt x ⟨xm, hxm⟩) (evalRegAt x ⟨ym, hym⟩)),
      m • Affine.Point.some x₁ y₁ h₁ = Affine.Point.some xm ym hm ∧
      m • Affine.Point.some (evalRegAt x ⟨x₁, hx₁⟩) (evalRegAt x ⟨y₁, hy₁⟩) h₁c =
        Affine.Point.some (evalRegAt x ⟨xm, hxm⟩) (evalRegAt x ⟨ym, hym⟩) hmc := by
  intro W Wc
  induction m with
  | zero => exact (Nat.lt_irrefl 0 hm0).elim
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · exact ⟨x₁, y₁, hx₁, hy₁, h₁, h₁c, one_nsmul _, one_nsmul _⟩
    · rcases eq_or_ne k 1 with rfl | hk1
      · have h2ne : (2 : ℕ) •
            Affine.Point.some (evalRegAt x ⟨x₁, hx₁⟩) (evalRegAt x ⟨y₁, hy₁⟩) h₁c ≠ 0 :=
          nsmul_ne_zero_of_lt_addOrderOf (by omega) (by rw [hord]; exact hmN)
        have hyne : evalRegAt x ⟨y₁, hy₁⟩ ≠
            Wc.toAffine.negY (evalRegAt x ⟨x₁, hx₁⟩) (evalRegAt x ⟨y₁, hy₁⟩) := fun heq ↦
          h2ne (by rw [two_nsmul]; exact Affine.Point.add_self_of_Y_eq heq)
        obtain ⟨x₃, y₃, hx₃, hy₃, h₃, h₃c, hadd, hadd_c⟩ :=
          evalRegAt_point_double Wreg hx₁ hy₁ h₁ h₁c hyne
        exact ⟨x₃, y₃, hx₃, hy₃, h₃, h₃c, by rw [two_nsmul]; exact hadd,
          by rw [two_nsmul]; exact hadd_c⟩
      · obtain ⟨xk, yk, hxk, hyk, hk, hkc, hkm, hkmc⟩ :=
          ih (Nat.pos_of_ne_zero hk0) (by omega)
        have hxne : evalRegAt x ⟨xk, hxk⟩ ≠ evalRegAt x ⟨x₁, hx₁⟩ := by
          intro heq
          rcases (Affine.Point.X_eq_iff (h₁ := hkc) (h₂ := h₁c)).mp heq with hEq | hNeg
          · rw [← hkmc] at hEq
            have hsub : (k - 1) •
                Affine.Point.some (evalRegAt x ⟨x₁, hx₁⟩) (evalRegAt x ⟨y₁, hy₁⟩) h₁c = 0 := by
              have h1 : (k - 1) •
                  Affine.Point.some (evalRegAt x ⟨x₁, hx₁⟩) (evalRegAt x ⟨y₁, hy₁⟩) h₁c +
                  Affine.Point.some (evalRegAt x ⟨x₁, hx₁⟩) (evalRegAt x ⟨y₁, hy₁⟩) h₁c =
                  Affine.Point.some (evalRegAt x ⟨x₁, hx₁⟩) (evalRegAt x ⟨y₁, hy₁⟩) h₁c := by
                rw [← succ_nsmul, Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)]; exact hEq
              exact add_right_cancel (h1.trans (zero_add _).symm)
            exact nsmul_ne_zero_of_lt_addOrderOf (by omega) (by rw [hord]; omega) hsub
          · rw [← hkmc] at hNeg
            have hsum : (k + 1) •
                Affine.Point.some (evalRegAt x ⟨x₁, hx₁⟩) (evalRegAt x ⟨y₁, hy₁⟩) h₁c = 0 := by
              rw [succ_nsmul, hNeg, neg_add_cancel]
            exact nsmul_ne_zero_of_lt_addOrderOf (by omega) (by rw [hord]; exact hmN) hsum
        obtain ⟨x₃, y₃, hx₃, hy₃, h₃, h₃c, hadd, hadd_c⟩ :=
          evalRegAt_point_add_of_x_ne Wreg hxk hyk hx₁ hy₁ hk h₁ hkc h₁c hxne
        exact ⟨x₃, y₃, hx₃, hy₃, h₃, h₃c, by rw [succ_nsmul, hkm, hadd],
          by rw [succ_nsmul, hkmc, hadd_c]⟩

end RegularLocalRing

/-- **Nullstellensatz vanishing criterion**: in any reduced finite-type $\mathbb{C}$-algebra $A$,
an element killed by every $\mathbb{C}$-algebra homomorphism $A \to \mathbb{C}$ is zero. -/
theorem nullstellensatz_eq_zero {A : Type*} [CommRing A] [Algebra ℂ A] [IsReduced A]
    [Algebra.FiniteType ℂ A] {f : A} (h : ∀ ψ : A →ₐ[ℂ] ℂ, ψ f = 0) : f = 0 := by
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := ℂ) (B := A)
  have hmem : f ∈ (⊥ : Ideal A).jacobson := by
    rw [Ideal.jacobson, Ideal.mem_sInf]
    rintro m ⟨-, hm⟩
    let _ : Field (A ⧸ m) := Ideal.Quotient.field m
    have : Module.Finite ℂ (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing ℂ (A ⧸ m)
    have hbij : Function.Bijective (algebraMap ℂ (A ⧸ m)) :=
      IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ) (K := A ⧸ m)
    let e : ℂ ≃ₐ[ℂ] A ⧸ m := AlgEquiv.ofBijective (Algebra.ofId ℂ (A ⧸ m)) hbij
    let ψ : A →ₐ[ℂ] ℂ := e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ m)
    have hψ : ψ f = 0 := h ψ
    have hmk : Ideal.Quotient.mk m f = 0 := by
      have := congrArg e hψ
      simpa [ψ] using this
    exact Ideal.Quotient.eq_zero_iff_mem.mp hmk
  rw [← Ideal.radical_eq_jacobson] at hmem
  exact IsReduced.eq_zero f hmem

/-- **Denominator-norm descent for fixed points in fraction fields**: if a finite group $G$ acts by
$\mathbb{C}$-algebra automorphisms on an integral domain $R$, then every $G$-invariant element of
$\mathrm{Frac}(R)$ lies in the image of $\mathrm{Frac}(R^G)$. -/
theorem exists_eq_fractionRing_fixedPoints {G R : Type*} [Group G] [Finite G]
    [CommRing R] [IsDomain R] [Algebra ℂ R] (act : G →* (R ≃ₐ[ℂ] R))
    (R₀ : Subalgebra ℂ R) (hR₀ : ∀ r : R, r ∈ R₀ ↔ ∀ g : G, act g r = r)
    {a : FractionRing R}
    (ha : ∀ g : G,
      IsLocalization.map (M := nonZeroDivisors R) (T := nonZeroDivisors R) (FractionRing R)
        (act g).toRingHom (fun _ hr ↦ mem_nonZeroDivisors_of_ne_zero
          ((map_ne_zero_iff _ (act g).injective).mpr (nonZeroDivisors.ne_zero hr))) a = a) :
    ∃ b : FractionRing R₀,
      IsLocalization.map (M := nonZeroDivisors R₀) (T := nonZeroDivisors R) (FractionRing R)
        R₀.val.toRingHom (fun _ hr ↦ mem_nonZeroDivisors_of_ne_zero
          (fun h ↦ nonZeroDivisors.ne_zero hr (Subtype.ext h))) b = a := by
  classical
  have : Fintype G := Fintype.ofFinite G
  obtain ⟨⟨x, ⟨y, hy⟩⟩, ha_eq⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) a
  change IsLocalization.mk' (FractionRing R) x ⟨y, hy⟩ = a at ha_eq
  subst ha_eq
  have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
  let N : R := ∏ g : G, act g y
  have hN0 : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun g _ ↦
    (map_ne_zero_iff _ (act g).injective).mpr hy0
  have hN_mem : N ∈ R₀ := (hR₀ N).mpr fun g ↦ by
    simp only [N, map_prod]
    refine Fintype.prod_equiv (Equiv.mulLeft g) _ _ fun h ↦ ?_
    simp [map_mul]
  let rest : R := ∏ g ∈ Finset.univ.erase (1 : G), act g y
  have hrest_mul : y * rest = N := by
    have h1 : act (1 : G) y = y := by simp
    rw [← h1]
    exact Finset.mul_prod_erase Finset.univ (fun g ↦ act g y) (Finset.mem_univ 1)
  let x' : R := x * rest
  have hx'_eq : IsLocalization.mk' (FractionRing R) x ⟨y, hy⟩ =
      IsLocalization.mk' (FractionRing R) x' ⟨N, mem_nonZeroDivisors_of_ne_zero hN0⟩ := by
    rw [IsLocalization.mk'_eq_iff_eq]
    apply congrArg (algebraMap R (FractionRing R))
    dsimp only [x']
    rw [← hrest_mul]
    ring
  have hx'_mem : x' ∈ R₀ := (hR₀ x').mpr fun g ↦ by
    have hag := ha g
    rw [hx'_eq] at hag
    have hmap := IsLocalization.map_mk' (M := nonZeroDivisors R) (S := FractionRing R)
      (T := nonZeroDivisors R) (Q := FractionRing R) (g := (act g).toRingHom)
      (hy := fun _ hr ↦ mem_nonZeroDivisors_of_ne_zero
        ((map_ne_zero_iff _ (act g).injective).mpr (nonZeroDivisors.ne_zero hr)))
      x' ⟨N, mem_nonZeroDivisors_of_ne_zero hN0⟩
    rw [hmap] at hag
    have hNg : act g N = N := (hR₀ N).mp hN_mem g
    have hfrac := IsFractionRing.injective R (FractionRing R)
      ((IsLocalization.mk'_eq_iff_eq).mp hag)
    change N * act g x' = act g N * x' at hfrac
    rw [hNg] at hfrac
    exact mul_left_cancel₀ hN0 hfrac
  let x₀ : R₀ := ⟨x', hx'_mem⟩
  let N₀ : R₀ := ⟨N, hN_mem⟩
  have hN0' : N₀ ≠ 0 := fun h ↦ hN0 (congrArg Subtype.val h)
  refine ⟨IsLocalization.mk' (FractionRing R₀) x₀ ⟨N₀, mem_nonZeroDivisors_of_ne_zero hN0'⟩, ?_⟩
  have hmap := IsLocalization.map_mk' (M := nonZeroDivisors R₀) (S := FractionRing R₀)
    (T := nonZeroDivisors R) (Q := FractionRing R) (g := R₀.val.toRingHom)
    (hy := fun _ hr ↦ mem_nonZeroDivisors_of_ne_zero
      (fun h ↦ nonZeroDivisors.ne_zero hr (Subtype.ext h)))
    x₀ ⟨N₀, mem_nonZeroDivisors_of_ne_zero hN0'⟩
  rw [hmap, hx'_eq]
  rfl

/-! ### Section 2: The Galois Cover `X1Upper1 L ℓ → X1Upper0 L ℓ` and Deck Action -/

section Upper1Cover

/-- The congruence subgroup $\Gamma_1(L) \cap \Gamma^1(\ell)$ of matrices
$\gamma \in \Gamma_1(L)$ with $\ell \mid \gamma_{01}$ and $\gamma_{00} \equiv 1 \pmod{\ell}$. -/
def Gamma1Upper1 (L ℓ : ℕ) : Subgroup SL(2, ℤ) where
  carrier := {γ | γ ∈ Gamma1Upper0 L ℓ ∧ ((γ 0 0 : ℤ) : ZMod ℓ) = 1}
  mul_mem' {a b} ha hb := by
    refine ⟨mul_mem ha.1 hb.1, ?_⟩
    obtain ⟨k, hk⟩ := ha.1.2
    have h00 : (a * b) 0 0 = a 0 0 * b 0 0 + a 0 1 * b 1 0 := by
      simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    rw [h00, hk]; simp [ha.2, hb.2]
  one_mem' := ⟨one_mem _, by simp⟩
  inv_mem' {a} ha := by
    refine ⟨inv_mem ha.1, ?_⟩
    have hdet := a.det_coe; rw [Matrix.det_fin_two] at hdet
    obtain ⟨k, hk⟩ := ha.1.2
    have h11 : ((a 1 1 : ℤ) : ZMod ℓ) = 1 := by
      have hm := congrArg (Int.cast : ℤ → ZMod ℓ) hdet; rw [hk] at hm; simpa [ha.2] using hm
    have hinv00 : (a⁻¹ : SL(2, ℤ)) 0 0 = a 1 1 := by
      rw [Matrix.SpecialLinearGroup.SL2_inv_expl]; simp
    rw [hinv00, h11]

theorem mem_Gamma1Upper1 {L ℓ : ℕ} {γ : SL(2, ℤ)} :
    γ ∈ Gamma1Upper1 L ℓ ↔ γ ∈ Gamma1Upper0 L ℓ ∧ ((γ 0 0 : ℤ) : ZMod ℓ) = 1 := Iff.rfl

theorem Gamma1Upper1_le_Gamma1Upper0 (L ℓ : ℕ) : Gamma1Upper1 L ℓ ≤ Gamma1Upper0 L ℓ :=
  fun _ h ↦ h.1

theorem Gamma1Upper1_le_Gamma1 (L ℓ : ℕ) : Gamma1Upper1 L ℓ ≤ Gamma1 L :=
  (Gamma1Upper1_le_Gamma1Upper0 L ℓ).trans (Gamma1Upper0_le_Gamma1 L ℓ)

theorem Gamma_mul_le_Gamma1Upper1 (L ℓ : ℕ) :
    CongruenceSubgroup.Gamma (L * ℓ) ≤ Gamma1Upper1 L ℓ := fun γ hγ ↦ by
  have h1 := Gamma_le_Gamma1 (L * ℓ) hγ
  obtain ⟨h00, h11, h10⟩ := (Gamma1_mem (L * ℓ) γ).mp h1
  have h01 : ((γ 0 1 : ℤ) : ZMod (L * ℓ)) = 0 := (CongruenceSubgroup.Gamma_mem.mp hγ).2.1
  have hdvdL : (L : ℤ) ∣ (L * ℓ : ℕ) := by exact_mod_cast dvd_mul_right L ℓ
  have hdvdℓ : (ℓ : ℤ) ∣ (L * ℓ : ℕ) := by exact_mod_cast dvd_mul_left ℓ L
  have hmodL (x y : ℤ) (h : (x : ZMod (L * ℓ)) = y) : (x : ZMod L) = y := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h ⊢; exact hdvdL.trans h
  have hmodℓ (x y : ℤ) (h : (x : ZMod (L * ℓ)) = y) : (x : ZMod ℓ) = y := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h ⊢; exact hdvdℓ.trans h
  refine ⟨⟨(Gamma1_mem L γ).mpr ⟨by simpa using hmodL _ 1 (by simpa using h00),
      by simpa using hmodL _ 1 (by simpa using h11),
      by simpa using hmodL _ 0 (by simpa using h10)⟩, ?_⟩,
    by simpa using hmodℓ _ 1 (by simpa using h00)⟩
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mp (by simpa using hmodℓ _ 0 (by simpa using h01))

scoped instance instFiniteIndexGamma1Upper1 (L ℓ : ℕ) [NeZero L] [NeZero ℓ] :
    (Gamma1Upper1 L ℓ).FiniteIndex :=
  Subgroup.finiteIndex_of_le (Gamma_mul_le_Gamma1Upper1 L ℓ)

scoped instance instIsFiniteRelIndexGamma1Upper1 (L ℓ : ℕ) [NeZero L] [NeZero ℓ] :
    ((Gamma1Upper1 L ℓ).map sl2zToPSL2R).IsFiniteRelIndex
      ((Gamma1Upper0 L ℓ).map sl2zToPSL2R) :=
  (Subgroup.isFiniteRelIndex_of_finiteIndex (K := Gamma1Upper0 L ℓ)).map sl2zToPSL2R

/-- The compactified modular curve $X(\Gamma_1(L) \cap \Gamma^1(\ell))$. -/
abbrev X1Upper1 (L ℓ : ℕ) : Type := ((Gamma1Upper1 L ℓ).map sl2zToPSL2R).CompactifiedQuotient

scoped instance instCompactSpaceX1Upper1 (L ℓ : ℕ) [NeZero L] [NeZero ℓ] :
    CompactSpace (X1Upper1 L ℓ) :=
  (Gamma1Upper1 L ℓ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

/-- Finite holomorphic covering $X(\Gamma_1(L) \cap \Gamma^1(\ell)) \to X_1(L; \ell)$. -/
def projUpper1ToUpper0 (L ℓ : ℕ) [NeZero L] [NeZero ℓ] :
    RiemannSurface.FiniteHolomorphicMap (X1Upper1 L ℓ) (X1Upper0 L ℓ) :=
  compactifiedQuotientFiniteHolomorphicMap
    (Subgroup.map_mono (Gamma1Upper1_le_Gamma1Upper0 L ℓ))

@[simp]
theorem projUpper1ToUpper0_ofQuotient_mk (L ℓ : ℕ) [NeZero L] [NeZero ℓ] (z : ℍ) :
    projUpper1ToUpper0 L ℓ (.ofQuotient (Quotient.mk'' z)) = .ofQuotient (Quotient.mk'' z) := by
  unfold projUpper1ToUpper0
  rw [coe_compactifiedQuotientFiniteHolomorphicMap, compactifiedQuotientMap_ofQuotient,
    Quotient.mk''_eq_mk, TauCeti.Setoid.map_of_le_mk, Quotient.mk''_eq_mk]

/-- Pullback of meromorphic functions along $X(\Gamma_1(L) \cap \Gamma^1(\ell)) \to X_1(L; \ell)$.
-/
def comapUpper1ToUpper0 (L ℓ : ℕ) [NeZero L] [NeZero ℓ] :
    RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ) →ₐ[ℂ]
      RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ) :=
  RiemannSurface.MeromorphicFunction.comapₐ (projUpper1ToUpper0 L ℓ)
    (projUpper1ToUpper0 L ℓ).holomorphic (projUpper1ToUpper0 L ℓ).nonconstant

theorem comapUpper1ToUpper0_injective (L ℓ : ℕ) [NeZero L] [NeZero ℓ] :
    Function.Injective (comapUpper1ToUpper0 L ℓ) :=
  RiemannSurface.MeromorphicFunction.comapₐ_injective _ _ _

@[simp]
theorem comapUpper1ToUpper0_apply_ofQuotient_mk (L ℓ : ℕ) [NeZero L] [NeZero ℓ]
    (F : RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ)) (z : ℍ) :
    comapUpper1ToUpper0 L ℓ F (.ofQuotient (Quotient.mk'' z)) =
      F (.ofQuotient (Quotient.mk'' z)) := by
  unfold comapUpper1ToUpper0
  rw [RiemannSurface.MeromorphicFunction.comapₐ_apply,
    RiemannSurface.MeromorphicFunction.comap_apply, projUpper1ToUpper0_ofQuotient_mk]

/-- Pullback of meromorphic functions from $X_1(L)$ to $X(\Gamma_1(L) \cap \Gamma^1(\ell))$. -/
def comapUpper1ToX1 (L ℓ : ℕ) [NeZero L] [NeZero ℓ] :
    RiemannSurface.MeromorphicFunction (X1 L) →ₐ[ℂ]
      RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ) :=
  (comapUpper1ToUpper0 L ℓ).comp (heckeComap₁ L ℓ)

@[simp]
theorem comapUpper1ToX1_apply_ofQuotient_mk (L ℓ : ℕ) [NeZero L] [NeZero ℓ]
    (F : RiemannSurface.MeromorphicFunction (X1 L)) (z : ℍ) :
    comapUpper1ToX1 L ℓ F (.ofQuotient (Quotient.mk'' z)) = F (.ofQuotient (Quotient.mk'' z)) := by
  simp [comapUpper1ToX1]

/-- For $\gcd(\ell, L) = 1$ and $c \in (\mathbb{Z}/\ell\mathbb{Z})^\times$, a chosen lift in
$\Gamma_1(L) \cap \Gamma^0(\ell)$ with upper-left entry $\equiv c \pmod{\ell}$. -/
def gamma1Upper0Twist {L ℓ : ℕ} (hcop : Nat.Coprime ℓ L) (c : (ZMod ℓ)ˣ) : SL(2, ℤ) :=
  let Mℓ : SL(2, ZMod ℓ) := ⟨!![(c : ZMod ℓ), 0; 0, (c⁻¹ : ZMod ℓ)], by
    rw [Matrix.det_fin_two_of]; simp⟩
  (Matrix.SpecialLinearGroup.map_intCast_zmod_prod_surjective hcop.symm (1, Mℓ)).choose

theorem gamma1Upper0Twist_mem_Gamma1Upper0 {L ℓ : ℕ} (hcop : Nat.Coprime ℓ L) (c : (ZMod ℓ)ˣ) :
    gamma1Upper0Twist hcop c ∈ Gamma1Upper0 L ℓ := by
  let Mℓ : SL(2, ZMod ℓ) := ⟨!![(c : ZMod ℓ), 0; 0, (c⁻¹ : ZMod ℓ)], by
    rw [Matrix.det_fin_two_of]; simp⟩
  have hspec := (Matrix.SpecialLinearGroup.map_intCast_zmod_prod_surjective hcop.symm
    (1, Mℓ)).choose_spec
  change (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod L)) (gamma1Upper0Twist hcop c),
    Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod ℓ)) (gamma1Upper0Twist hcop c)) =
    (1, Mℓ) at hspec
  have hL : gamma1Upper0Twist hcop c ∈ CongruenceSubgroup.Gamma L := by
    have hL1 : Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod L)) (gamma1Upper0Twist hcop c) =
        1 := congrArg Prod.fst hspec
    refine CongruenceSubgroup.Gamma_mem.mpr ⟨?_, ?_, ?_, ?_⟩
    · simpa using congrArg (fun M : SL(2, ZMod L) ↦ (M : Matrix (Fin 2) (Fin 2) (ZMod L)) 0 0) hL1
    · simpa using congrArg (fun M : SL(2, ZMod L) ↦ (M : Matrix (Fin 2) (Fin 2) (ZMod L)) 0 1) hL1
    · simpa using congrArg (fun M : SL(2, ZMod L) ↦ (M : Matrix (Fin 2) (Fin 2) (ZMod L)) 1 0) hL1
    · simpa using congrArg (fun M : SL(2, ZMod L) ↦ (M : Matrix (Fin 2) (Fin 2) (ZMod L)) 1 1) hL1
  refine ⟨Gamma_le_Gamma1 L hL, ?_⟩
  have h01 := congrArg (fun M : SL(2, ZMod ℓ) ↦ (M : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) 0 1)
    (congrArg Prod.snd hspec)
  simp only [Mℓ, Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply, Int.coe_castRingHom,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h01
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mp h01

theorem gamma1Upper0Twist_apply_zero_zero {L ℓ : ℕ} (hcop : Nat.Coprime ℓ L) (c : (ZMod ℓ)ˣ) :
    ((gamma1Upper0Twist hcop c 0 0 : ℤ) : ZMod ℓ) = (c : ZMod ℓ) := by
  let Mℓ : SL(2, ZMod ℓ) := ⟨!![(c : ZMod ℓ), 0; 0, (c⁻¹ : ZMod ℓ)], by
    rw [Matrix.det_fin_two_of]; simp⟩
  have hspec := (Matrix.SpecialLinearGroup.map_intCast_zmod_prod_surjective hcop.symm
    (1, Mℓ)).choose_spec
  have h00 := congrArg (fun M : SL(2, ZMod ℓ) ↦ (M : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) 0 0)
    (congrArg Prod.snd hspec)
  simpa [gamma1Upper0Twist, Mℓ] using h00

theorem gamma1Upper0_normalizes_Gamma1Upper1 {L ℓ : ℕ} {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1Upper0 L ℓ)
    {δ : SL(2, ℤ)} (hδ : δ ∈ Gamma1Upper1 L ℓ) : γ * δ * γ⁻¹ ∈ Gamma1Upper1 L ℓ := by
  refine ⟨mul_mem (mul_mem hγ hδ.1) (inv_mem hγ), ?_⟩
  obtain ⟨kγ, hkγ⟩ := hγ.2
  obtain ⟨kδ, hkδ⟩ := hδ.1.2
  have hdetγ := γ.det_coe; rw [Matrix.det_fin_two] at hdetγ
  have hprod : ((γ 0 0 : ℤ) : ZMod ℓ) * ((γ 1 1 : ℤ) : ZMod ℓ) = 1 := by
    have hm := congrArg (Int.cast : ℤ → ZMod ℓ) hdetγ; rw [hkγ] at hm; simpa using hm
  have h00 : ((γ * δ * γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 =
      (γ 0 0 * δ 0 0 + γ 0 1 * δ 1 0) * γ 1 1 + (γ 0 0 * δ 0 1 + γ 0 1 * δ 1 1) * (-γ 1 0) := by
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
    simp
  rw [h00, hkγ, hkδ]; push_cast; simp [hδ.2, hprod]

theorem gamma1Upper0_conj_Gamma1Upper1_map {L ℓ : ℕ} {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1Upper0 L ℓ) :
    ConjAct.toConjAct (sl2zToPSL2R γ) • ((Gamma1Upper1 L ℓ).map sl2zToPSL2R) =
      (Gamma1Upper1 L ℓ).map sl2zToPSL2R := by
  ext x
  simp only [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, Subgroup.mem_map, ConjAct.smul_def,
    ConjAct.ofConjAct_inv, ConjAct.ofConjAct_toConjAct, inv_inv]
  constructor
  · rintro ⟨δ, hδ, hδx⟩
    refine ⟨γ * δ * γ⁻¹, gamma1Upper0_normalizes_Gamma1Upper1 hγ hδ, ?_⟩
    rw [map_mul, map_mul, map_inv, hδx]; group
  · rintro ⟨δ, hδ, rfl⟩
    refine ⟨γ⁻¹ * δ * γ, by simpa using gamma1Upper0_normalizes_Gamma1Upper1 (inv_mem hγ) hδ, ?_⟩
    rw [map_mul, map_mul, map_inv]

/-- The deck automorphism of $\mathcal{M}(X(\Gamma_1(L) \cap \Gamma^1(\ell)))$ over
$\mathcal{M}(X_1(L; \ell))$ attached to $c \in (\mathbb{Z}/\ell\mathbb{Z})^\times$. -/
def upper1DeckAut {L ℓ : ℕ} (hcop : Nat.Coprime ℓ L) (c : (ZMod ℓ)ˣ) :
    RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ) ≃ₐ[ℂ]
      RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ) :=
  Subgroup.compactifiedQuotientConjComap
    (gamma1Upper0_conj_Gamma1Upper1_map (gamma1Upper0Twist_mem_Gamma1Upper0 hcop c))

theorem upper1DeckAut_eq_of_mem_Gamma1Upper0 {L ℓ : ℕ}
    (hcop : Nat.Coprime ℓ L) {c : (ZMod ℓ)ˣ} {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1Upper0 L ℓ)
    (hc : ((γ 0 0 : ℤ) : ZMod ℓ) = (c : ZMod ℓ)) :
    upper1DeckAut hcop c =
      Subgroup.compactifiedQuotientConjComap (gamma1Upper0_conj_Gamma1Upper1_map hγ) := by
  have hrel : γ * (gamma1Upper0Twist hcop c)⁻¹ ∈ Gamma1Upper1 L ℓ := by
    refine ⟨mul_mem hγ (inv_mem (gamma1Upper0Twist_mem_Gamma1Upper0 hcop c)), ?_⟩
    set σ := gamma1Upper0Twist hcop c
    obtain ⟨kγ, hkγ⟩ := hγ.2
    obtain ⟨kσ, hkσ⟩ := (gamma1Upper0Twist_mem_Gamma1Upper0 hcop c).2
    have hdetσ := σ.det_coe; rw [Matrix.det_fin_two] at hdetσ
    have hprodσ : ((σ 0 0 : ℤ) : ZMod ℓ) * ((σ 1 1 : ℤ) : ZMod ℓ) = 1 := by
      have hm := congrArg (Int.cast : ℤ → ZMod ℓ) hdetσ; rw [hkσ] at hm; simpa using hm
    have h00 : ((γ * σ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 =
        γ 0 0 * σ 1 1 + γ 0 1 * (-σ 1 0) := by
      simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
      simp
    rw [h00, hkγ]; push_cast
    rw [hc, ← gamma1Upper0Twist_apply_zero_zero hcop c]
    simpa using hprodσ
  refine AlgEquiv.ext fun F ↦
    Subgroup.CompactifiedQuotient.meromorphicFunction_ext (Γ := (Gamma1Upper1 L ℓ).map sl2zToPSL2R)
      fun z ↦ ?_
  simp only [upper1DeckAut, Subgroup.compactifiedQuotientConjComap_apply,
    Subgroup.compactifiedQuotientConj_ofQuotient, Subgroup.quotientConjHomeomorph_mk]
  congr 2; apply Quotient.sound
  refine ⟨⟨sl2zToPSL2R (gamma1Upper0Twist hcop c * γ⁻¹), Subgroup.mem_map_of_mem _ (by
    simpa [_root_.mul_inv_rev] using inv_mem hrel)⟩, ?_⟩
  change sl2zToPSL2R (gamma1Upper0Twist hcop c * γ⁻¹) • (sl2zToPSL2R γ • z) =
    sl2zToPSL2R (gamma1Upper0Twist hcop c) • z
  rw [map_mul, map_inv, mul_smul, inv_smul_smul]

theorem upper1DeckAut_apply_ofQuotient {L ℓ : ℕ}
    (hcop : Nat.Coprime ℓ L) {c : (ZMod ℓ)ˣ} {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1Upper0 L ℓ)
    (hc : ((γ 0 0 : ℤ) : ZMod ℓ) = (c : ZMod ℓ))
    (F : RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ)) (z : ℍ) :
    upper1DeckAut hcop c F (.ofQuotient (Quotient.mk'' z)) =
      F (.ofQuotient (Quotient.mk'' (γ • z))) := by
  rw [upper1DeckAut_eq_of_mem_Gamma1Upper0 hcop hγ hc, Subgroup.compactifiedQuotientConjComap_apply,
    Subgroup.compactifiedQuotientConj_ofQuotient, Quotient.mk''_eq_mk,
    Subgroup.quotientConjHomeomorph_mk, sl2zToPSL2R_smul]

theorem upper1DeckAut_one {L ℓ : ℕ} (hcop : Nat.Coprime ℓ L) :
    upper1DeckAut hcop 1 = AlgEquiv.refl := by
  rw [upper1DeckAut_eq_of_mem_Gamma1Upper0 hcop (one_mem (Gamma1Upper0 L ℓ)) (by simp)]
  exact Subgroup.compactifiedQuotientConjComap_of_mem (Γ := (Gamma1Upper1 L ℓ).map sl2zToPSL2R)
    (Subgroup.mem_map_of_mem _ (one_mem _)) _

theorem upper1DeckAut_mul {L ℓ : ℕ} (hcop : Nat.Coprime ℓ L)
    (c₁ c₂ : (ZMod ℓ)ˣ) (F : RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ)) :
    upper1DeckAut hcop (c₁ * c₂) F = upper1DeckAut hcop c₁ (upper1DeckAut hcop c₂ F) := by
  set γ₁ := gamma1Upper0Twist hcop c₁
  set γ₂ := gamma1Upper0Twist hcop c₂
  have hγ₁ : γ₁ ∈ Gamma1Upper0 L ℓ := gamma1Upper0Twist_mem_Gamma1Upper0 hcop c₁
  have hγ₂ : γ₂ ∈ Gamma1Upper0 L ℓ := gamma1Upper0Twist_mem_Gamma1Upper0 hcop c₂
  have hc₁ : ((γ₁ 0 0 : ℤ) : ZMod ℓ) = (c₁ : ZMod ℓ) := gamma1Upper0Twist_apply_zero_zero hcop c₁
  have hc₂ : ((γ₂ 0 0 : ℤ) : ZMod ℓ) = (c₂ : ZMod ℓ) := gamma1Upper0Twist_apply_zero_zero hcop c₂
  have hc₁₂ : (((γ₂ * γ₁ : SL(2, ℤ)) 0 0 : ℤ) : ZMod ℓ) = ((c₁ * c₂ : (ZMod ℓ)ˣ) : ZMod ℓ) := by
    obtain ⟨k₂, hk₂⟩ := hγ₂.2
    have h00 : (γ₂ * γ₁) 0 0 = γ₂ 0 0 * γ₁ 0 0 + γ₂ 0 1 * γ₁ 1 0 := by
      simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    rw [h00, hk₂]; push_cast; simp [hc₁, hc₂, mul_comm]
  refine Subgroup.CompactifiedQuotient.meromorphicFunction_ext
    (Γ := (Gamma1Upper1 L ℓ).map sl2zToPSL2R) fun z ↦ ?_
  rw [upper1DeckAut_apply_ofQuotient hcop (mul_mem hγ₂ hγ₁) hc₁₂,
    upper1DeckAut_apply_ofQuotient hcop hγ₁ hc₁,
    upper1DeckAut_apply_ofQuotient hcop hγ₂ hc₂, mul_smul]

theorem upper1DeckAut_comapUpper1ToUpper0 {L ℓ : ℕ} [NeZero L] [NeZero ℓ]
    (hcop : Nat.Coprime ℓ L) (c : (ZMod ℓ)ˣ)
    (F : RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ)) :
    upper1DeckAut hcop c (comapUpper1ToUpper0 L ℓ F) = comapUpper1ToUpper0 L ℓ F := by
  refine Subgroup.CompactifiedQuotient.meromorphicFunction_ext
    (Γ := (Gamma1Upper1 L ℓ).map sl2zToPSL2R) fun z ↦ ?_
  have hγ := gamma1Upper0Twist_mem_Gamma1Upper0 hcop c
  rw [upper1DeckAut_apply_ofQuotient hcop hγ (gamma1Upper0Twist_apply_zero_zero hcop c),
    comapUpper1ToUpper0_apply_ofQuotient_mk, comapUpper1ToUpper0_apply_ofQuotient_mk]
  congr 2; apply Quotient.sound
  exact ⟨⟨sl2zToPSL2R (gamma1Upper0Twist hcop c), Subgroup.mem_map_of_mem _ hγ⟩,
    sl2zToPSL2R_smul _ z⟩

/-- **Integral deck-invariant descent**: a meromorphic function on `X1Upper1 L ℓ` that is regular
on $\mathbb{H}$, fixed by `upper1DeckAut`, and integral over `ℳ(X1Upper0 L ℓ)` descends to
`ℳ(X1Upper0 L ℓ)`. -/
theorem exists_comapUpper1ToUpper0_eq_of_fixed_of_integral {L ℓ : ℕ} [NeZero L] [NeZero ℓ]
    (hcop : Nat.Coprime ℓ L) {F : RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ)}
    (hreg : ∀ z : ℍ, F (.ofQuotient (Quotient.mk'' z)) ≠ (∞ : OnePoint ℂ))
    (hfix : ∀ c : (ZMod ℓ)ˣ, upper1DeckAut hcop c F = F)
    (p : Polynomial (RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ))) (hp : p.Monic)
    (hpeval : (p.map (comapUpper1ToUpper0 L ℓ).toRingHom).eval F = 0) :
    ∃ G : RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ), comapUpper1ToUpper0 L ℓ G = F := by
  let f : ℍ → ℂ := fun z ↦ F.finitePart (.ofQuotient (Quotient.mk'' z))
  have hf_mdiff : MDiff f := fun z ↦ by
    have h1 := F.mdifferentiableAt_finitePart (hreg z)
    have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
        (fun w : ℍ ↦ (CompactifiedQuotient.ofQuotient (Quotient.mk'' w) : X1Upper1 L ℓ)) z :=
      (Subgroup.CompactifiedQuotient.mdifferentiable_ofQuotient
        (Γ := (Gamma1Upper1 L ℓ).map sl2zToPSL2R) (Quotient.mk'' z)).comp z
        (Subgroup.mdifferentiable_quotientMk ((Gamma1Upper1 L ℓ).map sl2zToPSL2R) z)
    exact h1.comp z h2
  have hf_inv : ∀ γ ∈ Gamma1Upper0 L ℓ, ∀ z : ℍ, f (γ • z) = f z := fun γ hγ z ↦ by
    obtain ⟨k, hk⟩ := hγ.2
    have hdet := γ.det_coe; rw [Matrix.det_fin_two] at hdet
    have hprod : ((γ 0 0 : ℤ) : ZMod ℓ) * ((γ 1 1 : ℤ) : ZMod ℓ) = 1 := by
      have hm := congrArg (Int.cast : ℤ → ZMod ℓ) hdet; rw [hk] at hm; simpa using hm
    let c : (ZMod ℓ)ˣ := ⟨((γ 0 0 : ℤ) : ZMod ℓ), ((γ 1 1 : ℤ) : ZMod ℓ), hprod,
      (mul_comm ((γ 0 0 : ℤ) : ZMod ℓ) ((γ 1 1 : ℤ) : ZMod ℓ)) ▸ hprod⟩
    have hEq := congrArg (fun H : RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ) ↦
      H.finitePart (.ofQuotient (Quotient.mk'' z))) (hfix c)
    have hval := upper1DeckAut_apply_ofQuotient hcop hγ (c := c) rfl F z
    have hfp : (upper1DeckAut hcop c F).finitePart (.ofQuotient (Quotient.mk'' z)) =
        F.finitePart (.ofQuotient (Quotient.mk'' (γ • z))) :=
      RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe
        (hval.trans (RiemannSurface.MeromorphicFunction.coe_finitePart (hreg (γ • z))).symm)
    exact hfp.symm.trans hEq
  have hf_inv_psl : ∀ (g : (Gamma1Upper0 L ℓ).map sl2zToPSL2R) (z : ℍ), f (g • z) = f z := by
    rintro ⟨_, ⟨γ, hγ, rfl⟩⟩ z
    change f (sl2zToPSL2R γ • z) = f z
    rw [sl2zToPSL2R_smul]
    exact hf_inv γ hγ z
  have hd : 0 < p.natDegree := by
    by_contra h0
    have hd0 : p.natDegree = 0 := by omega
    have hp1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hp hd0
    simp [hp1] at hpeval
  let coeffs : Fin p.natDegree → RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ) :=
    fun i ↦ p.coeff i.1
  have hpoly : ∀ z : ℍ,
      (∀ i : Fin p.natDegree, coeffs i (.ofQuotient (Quotient.mk'' z)) ≠ (∞ : OnePoint ℂ)) →
      f z ^ p.natDegree + ∑ i : Fin p.natDegree,
        (coeffs i).finitePart (.ofQuotient (Quotient.mk'' z)) * f z ^ (i : ℕ) = 0 := by
    intro z hci
    let x : X1Upper1 L ℓ := .ofQuotient (Quotient.mk'' z)
    have hci_all (i : ℕ) (hi : i < p.natDegree + 1) :
        comapUpper1ToUpper0 L ℓ (p.coeff i) ∈ RegAt x := by
      rw [mem_RegAt, comapUpper1ToUpper0_apply_ofQuotient_mk]
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
      · exact hci ⟨i, hlt⟩
      · rw [hp.coeff_natDegree]; simp
    let s : RegAt x := ∑ i ∈ (Finset.range (p.natDegree + 1)).attach,
      ⟨comapUpper1ToUpper0 L ℓ (p.coeff i.1), hci_all i.1 (Finset.mem_range.mp i.2)⟩ *
        ⟨F, hreg z⟩ ^ i.1
    have hs0 : s.1 = 0 := by
      have hev := hpeval
      rw [Polynomial.eval_eq_sum_range, Polynomial.natDegree_map_eq_of_injective
        (comapUpper1ToUpper0_injective L ℓ)] at hev
      change (RegAt x).val s = 0
      simp only [s, map_sum, map_mul, map_pow, Subalgebra.coe_val]
      have hsum : ∑ i ∈ (Finset.range (p.natDegree + 1)).attach,
          comapUpper1ToUpper0 L ℓ (p.coeff i.1) * F ^ i.1 =
          ∑ i ∈ Finset.range (p.natDegree + 1),
            comapUpper1ToUpper0 L ℓ (p.coeff i) * F ^ i :=
        Finset.sum_attach (Finset.range (p.natDegree + 1))
          (fun i ↦ comapUpper1ToUpper0 L ℓ (p.coeff i) * F ^ i)
      rw [hsum]
      simpa using hev
    have hev0 : evalRegAt x s = 0 := by
      have : s = 0 := Subtype.ext hs0
      rw [this, map_zero]
    simp only [s, map_sum, map_mul, map_pow, evalRegAt_apply] at hev0
    have hev_range : ∑ i ∈ Finset.range (p.natDegree + 1),
        (comapUpper1ToUpper0 L ℓ (p.coeff i)).finitePart x * f z ^ i = 0 := by
      have h1 := Finset.sum_attach (Finset.range (p.natDegree + 1))
        (fun i ↦ (comapUpper1ToUpper0 L ℓ (p.coeff i)).finitePart x * f z ^ i)
      simpa [f, x] using h1.symm.trans hev0
    rw [Finset.sum_range_succ, hp.coeff_natDegree, map_one,
      RiemannSurface.MeromorphicFunction.finitePart_one, Pi.one_apply, one_mul,
      add_comm] at hev_range
    dsimp only [coeffs]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ (p.coeff i).finitePart (.ofQuotient (Quotient.mk'' z)) *
      f z ^ i)]
    convert hev_range using 2
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    congr 1
    exact (RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe
      ((comapUpper1ToUpper0_apply_ofQuotient_mk L ℓ (p.coeff i) z).trans
        (RiemannSurface.MeromorphicFunction.coe_finitePart
          (hci ⟨i, Finset.mem_range.mp hi⟩)).symm)).symm
  obtain ⟨G, hG⟩ := meromorphicFunction_of_integral_uhp (Γ := (Gamma1Upper0 L ℓ).map sl2zToPSL2R)
    f hf_inv_psl hf_mdiff hd coeffs hpoly
  refine ⟨G, Subgroup.CompactifiedQuotient.meromorphicFunction_ext
    (Γ := (Gamma1Upper1 L ℓ).map sl2zToPSL2R) fun z ↦ ?_⟩
  rw [comapUpper1ToUpper0_apply_ofQuotient_mk, hG z]
  exact RiemannSurface.MeromorphicFunction.coe_finitePart (hreg z)

end Upper1Cover

/-! ### Section 3: Fiber Separation and Function Field Generation on `X1Upper0 L ℓ` -/

section FiberSeparation

/-- The finite holomorphic $j$-covering $X_1(L; \ell) \to \widehat{\mathbb{C}}$. -/
def jGamma1Upper0 (L ℓ : ℕ) [NeZero L] [NeZero ℓ] :
    RiemannSurface.FiniteHolomorphicMap (X1Upper0 L ℓ) (OnePoint ℂ) :=
  jFiniteHolomorphicMap.comp
    (compactifiedQuotientFiniteHolomorphicMap
      (Gamma1Upper0 L ℓ).map_sl2zToPSL2R_le_range_psl2zToPSL2R)

private theorem jGamma1Upper0_ofQuotient_mk (L ℓ : ℕ) [NeZero L] [NeZero ℓ] (z : ℍ) :
    jGamma1Upper0 L ℓ (.ofQuotient (Quotient.mk'' z)) =
      (TauCeti.ModularForm.j z : OnePoint ℂ) := by
  unfold jGamma1Upper0
  rw [RiemannSurface.FiniteHolomorphicMap.coe_comp, Function.comp_apply,
    coe_jFiniteHolomorphicMap, coe_compactifiedQuotientFiniteHolomorphicMap,
    compactifiedQuotientMap_ofQuotient, Quotient.mk''_eq_mk, TauCeti.Setoid.map_of_le_mk,
    jSphere_ofQuotient, jQuotient_mk]

private theorem jGamma1Upper0_ofCusp (L ℓ : ℕ) [NeZero L] [NeZero ℓ]
    (C : ((Gamma1Upper0 L ℓ).map sl2zToPSL2R).CuspOrbit) :
    jGamma1Upper0 L ℓ (.ofCusp C) = (∞ : OnePoint ℂ) := by
  unfold jGamma1Upper0
  rw [RiemannSurface.FiniteHolomorphicMap.coe_comp, Function.comp_apply,
    coe_jFiniteHolomorphicMap, coe_compactifiedQuotientFiniteHolomorphicMap,
    compactifiedQuotientMap_ofCusp, jSphere_ofCusp]

private theorem branchValues_jGamma1Upper0_subset (L ℓ : ℕ) [NeZero L] [NeZero ℓ] :
    ((jGamma1Upper0 L ℓ).branchValues : Set (OnePoint ℂ)) ⊆
      {((0 : ℂ) : OnePoint ℂ), ((1728 : ℂ) : OnePoint ℂ), (∞ : OnePoint ℂ)} := by
  intro y hy
  unfold jGamma1Upper0 at hy
  rw [RiemannSurface.FiniteHolomorphicMap.branchValues_comp] at hy
  have hjbr : jFiniteHolomorphicMap.branchValues = ∅ := by
    ext w
    simp only [Set.mem_empty_iff_false, iff_false,
      RiemannSurface.FiniteHolomorphicMap.mem_branchValues_iff]
    rintro ⟨u, -, hlt⟩
    have hle := RiemannSurface.localMultiplicity_le_degree jFiniteHolomorphicMap u
    have hdeg : RiemannSurface.degree jFiniteHolomorphicMap = 1 := by
      rw [show RiemannSurface.degree jFiniteHolomorphicMap = RiemannSurface.degree jSphere from
        congrArg RiemannSurface.degree coe_jFiniteHolomorphicMap, degree_jSphere]
    omega
  rw [hjbr, Set.union_empty] at hy
  rcases hy with ⟨u, hu, rfl⟩
  rw [coe_jFiniteHolomorphicMap]
  rcases TauCeti.Fuchsian.branchValues_subset_ellipticOrbits_union_cusps
    (Gamma1Upper0 L ℓ).map_sl2zToPSL2R_le_range_psl2zToPSL2R hu with ⟨q, hq, rfl⟩ | ⟨C, rfl⟩
  · rw [ellipticOrbits_psl2zToPSL2RRange] at hq
    rcases hq with rfl | rfl
    · exact Or.inl (coe_jBiholomorph ▸ jBiholomorph_ρ)
    · exact Or.inr (Or.inl (coe_jBiholomorph ▸ jBiholomorph_I))
  · exact Or.inr (Or.inr (jSphere_ofCusp C))

private lemma gl2_fix_I_mul_irrational {t : ℝ} (ht : 0 < t) (hirr : ∀ q : ℚ, t ^ 2 ≠ (q : ℝ))
    {M : GL (Fin 2) ℚ} (hdet : M.det = 1)
    (hfix : Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) M •
      (⟨Complex.I * t, by simp [ht]⟩ : ℍ) = ⟨Complex.I * t, by simp [ht]⟩) :
    (M : Matrix (Fin 2) (Fin 2) ℚ) = 1 ∨ (M : Matrix (Fin 2) (Fin 2) ℚ) = -1 := by
  set z₀ : ℍ := ⟨Complex.I * t, by simp [ht]⟩
  have hdetR : (0 : ℝ) < (Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) M).det := by
    have h : (((Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) M).det : ℝˣ) : ℝ) =
        ((M.det : ℚ) : ℝ) := by
      change ((M.1 : Matrix (Fin 2) (Fin 2) ℚ).map (algebraMap ℚ ℝ)).det = (algebraMap ℚ ℝ) M.1.det
      exact ((algebraMap ℚ ℝ).map_det M.1).symm
    rw [h, hdet]; norm_num
  have hcoe := congrArg UpperHalfPlane.coe hfix
  rw [UpperHalfPlane.coe_smul_of_det_pos hdetR, UpperHalfPlane.num, UpperHalfPlane.denom] at hcoe
  simp only [Matrix.GeneralLinearGroup.map_apply, z₀] at hcoe
  set a : ℚ := (M : Matrix (Fin 2) (Fin 2) ℚ) 0 0
  set b : ℚ := (M : Matrix (Fin 2) (Fin 2) ℚ) 0 1
  set c : ℚ := (M : Matrix (Fin 2) (Fin 2) ℚ) 1 0
  set d : ℚ := (M : Matrix (Fin 2) (Fin 2) ℚ) 1 1
  have hden0 : ((c : ℝ) : ℂ) * (Complex.I * t) + ((d : ℝ) : ℂ) ≠ 0 := by
    simpa [UpperHalfPlane.denom, Matrix.GeneralLinearGroup.map_apply, z₀, c, d] using
      UpperHalfPlane.denom_ne_zero (Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) M) z₀
  have hmul : ((a : ℝ) : ℂ) * (Complex.I * t) + ((b : ℝ) : ℂ) =
      (Complex.I * t) * (((c : ℝ) : ℂ) * (Complex.I * t) + ((d : ℝ) : ℂ)) :=
    (div_eq_iff hden0).mp (by simpa [a, b, c, d] using hcoe)
  have hre := congrArg Complex.re hmul
  have him := congrArg Complex.im hmul
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, zero_mul, sub_zero, mul_zero, zero_sub, add_zero, zero_add, Complex.add_im,
    Complex.mul_im, one_mul] at hre him
  have hc0 : c = 0 := by
    by_contra hc
    have ht2 : t ^ 2 = ((-b / c : ℚ) : ℝ) := by
      push_cast; field_simp [(Rat.cast_ne_zero.mpr hc : (c : ℝ) ≠ 0)]; linarith
    exact hirr (-b / c) ht2
  have hb0 : b = 0 := by
    rw [hc0] at hre
    have hbr : (b : ℝ) = 0 := by
      simp only [Rat.cast_zero, zero_mul] at hre
      linarith
    exact_mod_cast hbr
  have had : a = d := by
    have : (a : ℝ) = (d : ℝ) := mul_right_cancel₀ ht.ne' (by linarith)
    exact_mod_cast this
  have hdet_eq : a * d - b * c = 1 := by
    have h1 : (M.1 : Matrix (Fin 2) (Fin 2) ℚ).det = 1 := congrArg Units.val hdet
    rwa [Matrix.det_fin_two] at h1
  rw [hb0, hc0, mul_zero, sub_zero, ← had, ← sq] at hdet_eq
  rcases sq_eq_one_iff.mp hdet_eq with ha1 | ham1
  · left
    ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, c, d, ha1, hb0, hc0, ← had]
  · right
    ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, c, d, ham1, hb0, hc0, ← had]

private lemma exists_separating_point_X1Upper0 :
    ∃ (t : ℝ) (ht : 0 < t), (∀ q : ℚ, t ^ 2 ≠ (q : ℝ)) ∧
      (⟨Complex.I * t, by simp [ht]⟩ : ℍ) ∉
        (⋃ γ : SL(2, ℤ), {γ • UpperHalfPlane.I}) ∪
          (⋃ γ : SL(2, ℤ), {γ • UpperHalfPlane.ρ}) := by
  have hSL_count : Countable SL(2, ℤ) :=
    Function.Injective.countable (f := fun A : SL(2, ℤ) ↦ fun i j ↦ (A : Matrix _ _ ℤ) i j)
      fun A B h ↦ Subtype.ext (Matrix.ext fun i j ↦ congrFun (congrFun h i) j)
  let B : Set ℍ := (⋃ γ : SL(2, ℤ), {γ • UpperHalfPlane.I}) ∪
    (⋃ γ : SL(2, ℤ), {γ • UpperHalfPlane.ρ})
  have hB_count : B.Countable := (Set.countable_iUnion fun _ ↦ Set.countable_singleton _).union
    (Set.countable_iUnion fun _ ↦ Set.countable_singleton _)
  let S : Set ℝ := (Set.range fun q : ℚ ↦ Real.sqrt (q : ℝ)) ∪
    ((fun z : ℍ ↦ (z : ℂ).im) '' B)
  have hS_count : S.Countable := (Set.countable_range _).union (hB_count.image _)
  have hIoi_uncount : ¬(Set.Ioi (0 : ℝ)).Countable := by
    intro h
    have hR : (Set.univ : Set ℝ).Countable := by
      have hunion : (Set.univ : Set ℝ) = Set.Ioi 0 ∪ {0} ∪ (Neg.neg '' Set.Ioi 0) := by
        ext r; simp only [Set.mem_univ, Set.mem_union, Set.mem_Ioi, Set.mem_singleton_iff,
          Set.mem_image, true_iff]
        rcases lt_trichotomy r 0 with hlt | rfl | hgt
        · exact Or.inr ⟨-r, neg_pos.mpr hlt, neg_neg r⟩
        · exact Or.inl (Or.inr rfl)
        · exact Or.inl (Or.inl hgt)
      rw [hunion]
      exact (h.union (Set.countable_singleton 0)).union (h.image _)
    exact Set.not_countable_univ hR
  obtain ⟨t, ht_pos, ht_not⟩ : (Set.Ioi (0 : ℝ) \ S).Nonempty :=
    Set.nonempty_iff_ne_empty.2 fun hemp ↦
      hIoi_uncount (hS_count.mono (Set.sdiff_eq_empty.1 hemp))
  refine ⟨t, ht_pos, fun q hq ↦ ht_not (Or.inl ⟨q, ?_⟩), fun hz ↦ ht_not (Or.inr ?_)⟩
  · dsimp only
    rw [← hq, Real.sqrt_sq (Set.mem_Ioi.mp ht_pos).le]
  · refine ⟨⟨Complex.I * t, by simp [Set.mem_Ioi.mp ht_pos]⟩, hz, by simp⟩

/-- **Function field generation on `X1Upper0 L ℓ`**: for $L \ge 5$ and $\ell \ge 1$ coprime to $L$,
the pulled-back $j$-function and Tate normal form coordinates under both Hecke degeneracy maps
generate $\mathcal{M}(X_1(L; \ell))$ over $\mathbb{C}$. -/
theorem adjoin_heckeComap_eq_top {L ℓ : ℕ} (hL : 5 ≤ L) [NeZero L] [NeZero ℓ]
    (hcop : Nat.Coprime ℓ L) :
    IntermediateField.adjoin ℂ
      ({heckeComap₁ L ℓ (jFuncX1 L), heckeComap₁ L ℓ (tateA L), heckeComap₁ L ℓ (tateB L),
        heckeComap₂ hcop (tateA L), heckeComap₂ hcop (tateB L)} :
        Set (RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ))) = ⊤ := by
  let ratHom : RatFunc ℂ →ₐ[ℂ] RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ) :=
    (RiemannSurface.MeromorphicFunction.comapₐ (jGamma1Upper0 L ℓ) (jGamma1Upper0 L ℓ).holomorphic
      (jGamma1Upper0 L ℓ).nonconstant).comp RiemannSurface.MeromorphicFunction.ratFuncEquiv.toAlgHom
  let _ : Algebra (RatFunc ℂ) (RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ)) :=
    ratHom.toRingHom.toAlgebra
  have hrat_eq : algebraMap (RatFunc ℂ) (RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ)) =
      ratHom.toRingHom := rfl
  obtain ⟨t, ht_pos, hirr, hz₀_not⟩ := exists_separating_point_X1Upper0
  let z₀ : ℍ := ⟨Complex.I * t, by simp [ht_pos]⟩
  let y₀ : OnePoint ℂ := (TauCeti.ModularForm.j z₀ : OnePoint ℂ)
  have hy₀ : y₀ ∉ (jGamma1Upper0 L ℓ).branchValues := by
    intro hy
    rcases branchValues_jGamma1Upper0_subset L ℓ hy with hj0 | hj1728 | hjinf
    · obtain ⟨γ, hγ⟩ := j_eq_j_iff.mp
        ((OnePoint.coe_injective hj0).trans TauCeti.ModularForm.j_ρ.symm).symm
      exact hz₀_not (Or.inr (Set.mem_iUnion.mpr ⟨γ, hγ.symm⟩))
    · obtain ⟨γ, hγ⟩ := j_eq_j_iff.mp
        ((OnePoint.coe_injective hj1728).trans TauCeti.ModularForm.j_I.symm).symm
      exact hz₀_not (Or.inl (Set.mem_iUnion.mpr ⟨γ, hγ.symm⟩))
    · exact OnePoint.coe_ne_infty _ hjinf
  let s : Set (X1Upper0 L ℓ) := (jGamma1Upper0 L ℓ) ⁻¹' {y₀}
  have hs_fin : s.Finite := (jGamma1Upper0 L ℓ).finite_fiber y₀
  have hs_int : ∀ x ∈ s, ∃ w : ℍ, x = .ofQuotient (Quotient.mk'' w) ∧
      ∃ σ : SL(2, ℤ), σ • z₀ = w := fun x hx ↦ by
    cases x with
    | ofCusp C =>
      rw [Set.mem_preimage, Set.mem_singleton_iff, jGamma1Upper0_ofCusp] at hx
      exact (OnePoint.coe_ne_infty _ hx.symm).elim
    | ofQuotient p =>
      induction p using Quotient.inductionOn' with
      | h w =>
        rw [Set.mem_preimage, Set.mem_singleton_iff, jGamma1Upper0_ofQuotient_mk,
          OnePoint.coe_eq_coe] at hx
        obtain ⟨σ, hσ⟩ := j_eq_j_iff.mp hx.symm
        exact ⟨w, rfl, σ, hσ⟩
  let A₁ := heckeComap₁ L ℓ (tateA L)
  let B₁ := heckeComap₁ L ℓ (tateB L)
  let A₂ := heckeComap₂ hcop (tateA L)
  let B₂ := heckeComap₂ hcop (tateB L)
  have hfin (g : RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ))
      (hg : g = A₁ ∨ g = B₁ ∨ g = A₂ ∨ g = B₂) : ∀ x ∈ s, g x ≠ (∞ : OnePoint ℂ) := by
    intro x hx
    obtain ⟨w, rfl, -, -⟩ := hs_int x hx
    rcases hg with rfl | rfl | rfl | rfl
    · rw [heckeComap₁_apply_ofQuotient_mk, tateA_ofQuotient_mk (by omega)]
      exact OnePoint.coe_ne_infty _
    · rw [heckeComap₁_apply_ofQuotient_mk, tateB_ofQuotient_mk (by omega)]
      exact OnePoint.coe_ne_infty _
    · rw [heckeComap₂_apply_ofQuotient_mk, tateA_ofQuotient_mk (by omega)]
      exact OnePoint.coe_ne_infty _
    · rw [heckeComap₂_apply_ofQuotient_mk, tateB_ofQuotient_mk (by omega)]
      exact OnePoint.coe_ne_infty _
  have hsep_quad : ∀ x₁ ∈ s, ∀ x₂ ∈ s,
      A₁ x₁ = A₁ x₂ → B₁ x₁ = B₁ x₂ → A₂ x₁ = A₂ x₂ → B₂ x₁ = B₂ x₂ → x₁ = x₂ := by
    intro x₁ hx₁ x₂ hx₂ hA1 hB1 hA2 hB2
    obtain ⟨w₁, rfl, σ, hσ⟩ := hs_int x₁ hx₁
    obtain ⟨w₂, rfl, -, -⟩ := hs_int x₂ hx₂
    simp only [A₁, B₁, A₂, B₂, heckeComap₁_apply_ofQuotient_mk,
      heckeComap₂_apply_ofQuotient_mk] at hA1 hB1 hA2 hB2
    have h1 := (tateA_eq_and_tateB_eq_iff_ofQuotient_eq (by omega) w₁ w₂).mp ⟨hA1, hB1⟩
    have h2 := (tateA_eq_and_tateB_eq_iff_ofQuotient_eq (by omega)
      (heckeDivEll ℓ w₁) (heckeDivEll ℓ w₂)).mp ⟨hA2, hB2⟩
    rw [CompactifiedQuotient.ofQuotient.injEq, Quotient.eq'', orbitRel_apply,
      mem_orbit_iff] at h1 h2
    obtain ⟨⟨_, ⟨γ, hγ, rfl⟩⟩, hγw⟩ := h1
    obtain ⟨⟨_, ⟨δ, hδ, rfl⟩⟩, hδw⟩ := h2
    change sl2zToPSL2R γ • w₂ = w₁ at hγw
    change sl2zToPSL2R δ • heckeDivEll ℓ w₂ = heckeDivEll ℓ w₁ at hδw
    rw [sl2zToPSL2R_smul] at hγw hδw
    have hℓpos : (0 : ℚ) < (ℓ : ℚ) := Nat.cast_pos.mpr (NeZero.pos ℓ)
    let Dmat : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, (ℓ : ℚ)]
    have hDdet : Dmat.det = (ℓ : ℚ) := by simp [Dmat, Matrix.det_fin_two_of]
    let D : GL (Fin 2) ℚ := Matrix.GeneralLinearGroup.mkOfDetNeZero Dmat (hDdet ▸ hℓpos.ne')
    have hDR_det : (0 : ℝ) < (Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) D).det := by
      have h : (((Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) D).det : ℝˣ) : ℝ) =
          ((D.det : ℚ) : ℝ) := by
        change ((D.1 : Matrix (Fin 2) (Fin 2) ℚ).map (algebraMap ℚ ℝ)).det =
          (algebraMap ℚ ℝ) D.1.det
        exact ((algebraMap ℚ ℝ).map_det D.1).symm
      rw [h]; change (0 : ℝ) < (Dmat.det : ℝ); rw [hDdet]; exact_mod_cast hℓpos
    have hD_smul (w : ℍ) : Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) D • w =
        heckeDivEll ℓ w := by
      apply UpperHalfPlane.ext
      rw [UpperHalfPlane.coe_smul_of_det_pos hDR_det, UpperHalfPlane.num, UpperHalfPlane.denom]
      change (((Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) D : Matrix (Fin 2) (Fin 2) ℝ) 0 0 :
          ℂ) * (w : ℂ) +
        ((Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) D : Matrix (Fin 2) (Fin 2) ℝ) 0 1 : ℂ)) /
        (((Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) D : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℂ) *
          (w : ℂ) +
        ((Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) D : Matrix (Fin 2) (Fin 2) ℝ) 1 1 : ℂ)) =
        (w : ℂ) / (ℓ : ℂ)
      simp [D, Dmat, Matrix.GeneralLinearGroup.map_apply]
    have hSL_smul (g : SL(2, ℤ)) (w : ℍ) :
        Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) (Matrix.SpecialLinearGroup.mapGL ℚ g) • w =
          g • w := by
      have heq : Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ)
          (Matrix.SpecialLinearGroup.mapGL ℚ g) = Matrix.SpecialLinearGroup.mapGL ℝ g := by
        apply Units.ext; ext i j; simp
      rw [heq]; rfl
    let gQ : SL(2, ℤ) →* GL (Fin 2) ℚ := Matrix.SpecialLinearGroup.mapGL ℚ
    have hSL_inv (g : SL(2, ℤ)) (w : ℍ) :
        (Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) (gQ g))⁻¹ • w = g⁻¹ • w := by
      rw [← map_inv, ← map_inv]; exact hSL_smul g⁻¹ w
    let M : GL (Fin 2) ℚ := (gQ σ)⁻¹ * (D⁻¹ * gQ δ * D * (gQ γ)⁻¹) * gQ σ
    have hM_det : M.det = 1 := by
      simp [M, gQ, map_mul, map_inv, Matrix.SpecialLinearGroup.det_mapGL]
    have hM_fix : Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) M • z₀ = z₀ := by
      simp only [M, map_mul, map_inv, mul_smul]
      rw [hSL_smul σ z₀, hσ, ← hγw, hSL_inv γ (γ • w₂), inv_smul_smul,
        hD_smul w₂, hSL_smul δ, hδw, ← hD_smul w₁, inv_smul_smul, ← hσ,
        hSL_inv σ, inv_smul_smul]
    have hM_pm := gl2_fix_I_mul_irrational ht_pos hirr hM_det hM_fix
    have hconj_pm : ((D⁻¹ * gQ δ * D * (gQ γ)⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) = 1 ∨
        ((D⁻¹ * gQ δ * D * (gQ γ)⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) = -1 := by
      have hsub : (D⁻¹ * gQ δ * D * (gQ γ)⁻¹ : GL (Fin 2) ℚ) = gQ σ * M * (gQ σ)⁻¹ := by
        simp [M, mul_assoc]
      rw [hsub]
      rcases hM_pm with h1 | hm1
      · left
        have hM1 : M = 1 := Units.ext h1
        rw [hM1, mul_one, mul_inv_cancel]; rfl
      · right
        have hMm1 : M = -1 := Units.ext hm1
        rw [hMm1, mul_neg, mul_one, neg_mul, mul_inv_cancel]; rfl
    have hγ01_dvd : (ℓ : ℤ) ∣ γ 0 1 := by
      have hmul_eq (ε : ℚ) (hε : ((D⁻¹ * gQ δ * D * (gQ γ)⁻¹ : GL (Fin 2) ℚ) :
          Matrix (Fin 2) (Fin 2) ℚ) = ε • (1 : Matrix (Fin 2) (Fin 2) ℚ)) :
          (ℓ : ℚ) * (δ 0 1 : ℚ) = ε * (γ 0 1 : ℚ) := by
        have hunit : ((gQ δ * D : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) =
            ε • ((D * gQ γ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) := by
          have h1 := congrArg (fun X ↦ (D : Matrix (Fin 2) (Fin 2) ℚ) * X *
            (gQ γ : Matrix (Fin 2) (Fin 2) ℚ)) hε
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] at h1
          have hL : (D : Matrix (Fin 2) (Fin 2) ℚ) *
              ((D⁻¹ * gQ δ * D * (gQ γ)⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) *
              (gQ γ : Matrix (Fin 2) (Fin 2) ℚ) =
              ((gQ δ * D : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) := by
            change ((D * (D⁻¹ * gQ δ * D * (gQ γ)⁻¹) * gQ γ : GL (Fin 2) ℚ) :
              Matrix (Fin 2) (Fin 2) ℚ) = _
            congr 1; group
          rw [hL] at h1; exact h1
        have h01 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℚ ↦ X 0 1) hunit
        have hDcoe : (D : Matrix (Fin 2) (Fin 2) ℚ) = Dmat := rfl
        rw [Units.val_mul, Units.val_mul, hDcoe] at h01
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, Dmat, gQ,
          Matrix.SpecialLinearGroup.mapGL_coe_matrix, Matrix.SpecialLinearGroup.map_apply_coe,
          Matrix.map_apply, eq_intCast, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one] at h01
        linarith
      rcases hconj_pm with h1 | hm1
      · have h := hmul_eq 1 (by simpa using h1)
        refine ⟨δ 0 1, ?_⟩
        exact_mod_cast (by push_cast; linarith : ((γ 0 1 : ℤ) : ℚ) = ((ℓ : ℤ) * δ 0 1 : ℤ))
      · have h := hmul_eq (-1) (by simpa using hm1)
        refine ⟨-δ 0 1, ?_⟩
        exact_mod_cast (by push_cast; linarith : ((γ 0 1 : ℤ) : ℚ) = ((ℓ : ℤ) * (-δ 0 1) : ℤ))
    rw [CompactifiedQuotient.ofQuotient.injEq, Quotient.eq'', orbitRel_apply, mem_orbit_iff]
    exact ⟨⟨sl2zToPSL2R γ, Subgroup.mem_map_of_mem _ ⟨hγ, hγ01_dvd⟩⟩, by
      change sl2zToPSL2R γ • w₂ = w₁; rwa [sl2zToPSL2R_smul]⟩
  let V : Submodule ℂ (RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ)) :=
    Submodule.span ℂ ({A₁, B₁, A₂, B₂} : Set _)
  have hV_fin : ∀ f ∈ V, ∀ x ∈ s, f x ≠ (∞ : OnePoint ℂ) := by
    intro f hf x hx
    have hV_le : V ≤ (RegAt x).toSubmodule := by
      rw [Submodule.span_le]
      rintro g (rfl | rfl | rfl | rfl)
      · exact hfin A₁ (Or.inl rfl) x hx
      · exact hfin B₁ (Or.inr (Or.inl rfl)) x hx
      · exact hfin A₂ (Or.inr (Or.inr (Or.inl rfl))) x hx
      · exact hfin B₂ (Or.inr (Or.inr (Or.inr rfl))) x hx
    exact hV_le hf
  let ev (x : X1Upper0 L ℓ) (hx : x ∈ s) : Module.Dual ℂ V :=
    { toFun := fun f ↦ f.1.finitePart x
      map_add' := fun f g ↦ RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe
        (RiemannSurface.MeromorphicFunction.add_apply (hV_fin f.1 f.2 x hx) (hV_fin g.1 g.2 x hx))
      map_smul' := fun c f ↦ by
        refine RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe ?_
        rw [SetLike.val_smul, Algebra.smul_def,
          RiemannSurface.MeromorphicFunction.mul_apply (by simp) (hV_fin f.1 f.2 x hx)]
        simp }
  let ι := {q : X1Upper0 L ℓ × X1Upper0 L ℓ // q.1 ∈ s ∧ q.2 ∈ s ∧ q.1 ≠ q.2}
  have : Finite ↥(s ×ˢ s) := (hs_fin.prod hs_fin).to_subtype
  have : Finite ι := Finite.of_injective (fun q : ι ↦ (⟨q.1, q.2.1, q.2.2.1⟩ : ↥(s ×ˢ s)))
    fun _ _ h ↦ Subtype.ext (congrArg Subtype.val h :)
  let Dform (q : ι) : Module.Dual ℂ V := ev q.1.1 q.2.1 - ev q.1.2 q.2.2.1
  obtain ⟨⟨f, hfV⟩, hfD⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists Dform fun q ↦ by
    by_contra hall
    push Not at hall
    have hmem (g : RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ))
        (hg : g ∈ ({A₁, B₁, A₂, B₂} : Set _)) : g q.1.1 = g q.1.2 := by
      have hgV : g ∈ V := Submodule.subset_span hg
      have h0 := hall ⟨g, hgV⟩
      simp only [Dform, LinearMap.sub_apply, ev, LinearMap.coe_mk, AddHom.coe_mk] at h0
      have hfp : g.finitePart q.1.1 = g.finitePart q.1.2 := sub_eq_zero.mp h0
      rw [← RiemannSurface.MeromorphicFunction.coe_finitePart (hV_fin g hgV q.1.1 q.2.1),
        ← RiemannSurface.MeromorphicFunction.coe_finitePart (hV_fin g hgV q.1.2 q.2.2.1), hfp]
    exact q.2.2.2 (hsep_quad q.1.1 q.2.1 q.1.2 q.2.2.1
      (hmem A₁ (by simp)) (hmem B₁ (by simp)) (hmem A₂ (by simp)) (hmem B₂ (by simp)))
  have hf_inj : s.InjOn f := fun x₁ hx₁ x₂ hx₂ heq ↦ by
    by_contra hne
    have h0 := hfD ⟨(x₁, x₂), hx₁, hx₂, hne⟩
    simp only [Dform, LinearMap.sub_apply, ev, LinearMap.coe_mk, AddHom.coe_mk,
      RiemannSurface.MeromorphicFunction.finitePart_def, heq, sub_self, ne_eq, not_true_eq_false]
      at h0
  have htop := RiemannSurface.MeromorphicFunction.adjoin_simple_eq_top_of_injOn_fiber
    (jGamma1Upper0 L ℓ) hrat_eq f hy₀ (hV_fin f hfV) hf_inj
  let K := IntermediateField.adjoin ℂ
    ({heckeComap₁ L ℓ (jFuncX1 L), A₁, B₁, A₂, B₂} :
      Set (RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ)))
  have hjK : heckeComap₁ L ℓ (jFuncX1 L) ∈ K := IntermediateField.subset_adjoin ℂ _ (by simp)
  have hfK : f ∈ K := by
    have hle : V ≤ K.toSubalgebra.toSubmodule := by
      rw [Submodule.span_le]
      rintro g (rfl | rfl | rfl | rfl) <;> exact IntermediateField.subset_adjoin ℂ _ (by simp)
    exact hle hfV
  have hj_rat : algebraMap (RatFunc ℂ) (RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ))
      RatFunc.X = heckeComap₁ L ℓ (jFuncX1 L) := by
    rw [hrat_eq]
    refine Subgroup.CompactifiedQuotient.meromorphicFunction_ext
      (Γ := (Gamma1Upper0 L ℓ).map sl2zToPSL2R) fun z ↦ ?_
    simp only [ratHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply,
      AlgEquiv.coe_toAlgHom, RiemannSurface.MeromorphicFunction.ratFuncEquiv_X,
      RiemannSurface.MeromorphicFunction.comapₐ_apply,
      RiemannSurface.MeromorphicFunction.comap_apply,
      RiemannSurface.MeromorphicFunction.coordinate_apply, jGamma1Upper0_ofQuotient_mk,
      heckeComap₁_apply_ofQuotient_mk, jFuncX1_apply, jGamma1_ofQuotient_mk]
  have hpK (P : Polynomial ℂ) : algebraMap (RatFunc ℂ)
      (RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ))
        (algebraMap (Polynomial ℂ) _ P) ∈ K := by
    induction P using Polynomial.induction_on' with
    | add P₁ P₂ ih₁ ih₂ => rw [map_add, map_add]; exact K.add_mem ih₁ ih₂
    | monomial m a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow]
      refine K.mul_mem ?_ (pow_mem ?_ m)
      · have hcalg : algebraMap (RatFunc ℂ) (RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ))
            (algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C a)) =
            algebraMap ℂ (RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ)) a := by
          rw [hrat_eq, ← Polynomial.algebraMap_eq,
            ← IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ)]
          exact ratHom.commutes a
        rw [hcalg]; exact K.algebraMap_mem a
      · rw [RatFunc.algebraMap_X, hj_rat]; exact hjK
  have hrK (r : RatFunc ℂ) :
      algebraMap (RatFunc ℂ) (RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ)) r ∈ K := by
    induction r using RatFunc.induction_on with
    | f p q _ =>
      rw [div_eq_mul_inv, map_mul, map_inv₀]; exact K.mul_mem (hpK p) (K.inv_mem (hpK q))
  let K' : IntermediateField (RatFunc ℂ) (RiemannSurface.MeromorphicFunction (X1Upper0 L ℓ)) :=
    { K.toSubfield with algebraMap_mem' := hrK }
  have hle : IntermediateField.adjoin (RatFunc ℂ) {f} ≤ K' :=
    IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hfK)
  rw [eq_top_iff]
  intro g _
  exact hle (htop.symm ▸ IntermediateField.mem_top)

end FiberSeparation

end PaperLib.GaloisRepresentation.ModularNewform.ModularCurveSpan
